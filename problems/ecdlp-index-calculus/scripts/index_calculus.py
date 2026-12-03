"""Toy m = 2 index calculus for ECDLP over F_p (Semaev / Gaudry style).

Factor base F = {(x, y_x) : 0 <= x < B, x an abscissa}; one point per x, the
negative is handled by signs.  Unknowns: l_i = log_P(F_i) and k = log_P(Q).

Relation search ("semaev" decomposition): walk R_t = R_{t-1} + T with
R_t = a_t P + b_t Q (one group op per trial).  For every x1 in F solve the
quadratic S3(x1, X, x_R) = 0 over F_p (Tonelli-Shanks); a root x2 < B in F
gives R = e1 F1 + e2 F2, signs fixed by actual point arithmetic.  ALL
decompositions of R are used (each is a valid relation).
Relation:  e1 l_i + e2 l_j - b k = a  (mod n).

Alternative ("table") decomposition, for comparison: precompute
x(F_i +- F_j) for all i <= j in a hash table (|F|^2 group ops) and look x_R up.

Heuristic yield.  The x-coordinates reachable as x(+-F_i +- F_j) number
|F|(|F|-1) (pairs i<j, two values each) + |F| (doublings) = |F|^2.  A random
non-identity R has one of (n-1)/2 abscissae, so the expected number of
decompositions per trial is   lambda = |F|^2 / ((n-1)/2) = 2|F|^2/(n-1),
P(>=1) ~ 1 - exp(-lambda).  With |F| ~ B/2 this is lambda ~ B^2/(2n).

Linear algebra: online sparse Gaussian elimination mod n.  Every row has at
most two factor-base entries plus the k column, and eliminating a pivot keeps
that shape, so fill-in is bounded and the cost is tiny.  We stop as soon as a
row reduces to (beta k = gamma) with beta != 0 (a consequence of valid
relations, hence correct), and VERIFY k*P == Q.  Hard cap: 3|F| + 50 relations.

Cost model: total quadratic solves = trials * |F| ~ (c|F| / lambda) |F|
= c n / 2: Theta(n), independent of B.  (table: |F|^2 + c n / (2|F|),
optimum |F| ~ n^{1/3} -> Theta(n^{2/3}).)
"""
import argparse
import math
import os
import random
import sys
import time
from concurrent.futures import ProcessPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ec import gen_curve, sqrt_mod  # noqa: E402
from semaev import S3  # noqa: E402
from baselines import rho, fit  # noqa: E402


def factor_base(E, B):
    xs, pts = [], []
    for x in range(min(B, E.p)):
        P = E.lift_x(x)
        if P is not None and P[1] != 0:
            xs.append(x)
            pts.append(P)
    return xs, pts


class Solver:
    """Online sparse elimination mod n for rows {col: coef}, rhs; col K = k."""

    def __init__(self, n, K):
        self.n, self.K = n, K
        self.piv = {}  # col -> (row dict normalized coef 1 at col, rhs)
        self.k = None

    def add(self, row, rhs):
        n, K = self.n, self.K
        row = {c: v % n for c, v in row.items() if v % n}
        rhs %= n
        while True:
            cols = [c for c in row if c != K and c in self.piv]
            if not cols:
                break
            c = cols[0]
            f = row[c]
            prow, prhs = self.piv[c]
            for cc, vv in prow.items():
                nv = (row.get(cc, 0) - f * vv) % n
                if nv:
                    row[cc] = nv
                else:
                    row.pop(cc, None)
            rhs = (rhs - f * prhs) % n
        fb = [c for c in row if c != K]
        if fb:
            c = fb[0]
            inv = pow(row[c], -1, n)
            self.piv[c] = ({cc: vv * inv % n for cc, vv in row.items()}, rhs * inv % n)
        elif K in row:
            self.k = rhs * pow(row[K], -1, n) % n
        return self.k


def decompose_semaev(E, xR, fb_xs, fb_index, B):
    """Return list of (i, j) index pairs with S3(x_i, x_j, x_R) = 0, i <= j."""
    p, a, b = E.p, E.a, E.b
    found = []
    x3 = xR
    for i, x1 in enumerate(fb_xs):
        A = (x1 - x3) * (x1 - x3) % p
        if A == 0:
            continue
        h = ((x1 + x3) * (x1 * x3 + a) + 2 * b) % p
        C = ((x1 * x3 - a) ** 2 - 4 * b * (x1 + x3)) % p
        D = (h * h - A * C) % p  # disc/4 ; roots X = (h +- sqrt D)/A
        s = sqrt_mod(D, p)
        if s is None:
            continue
        Ainv = pow(A, -1, p)
        for x2 in {(h + s) * Ainv % p, (h - s) * Ainv % p}:
            if x2 < B:
                j = fb_index.get(x2)
                if j is not None and j >= i:
                    found.append((i, j))
    return found


def signs_for(E, R, F1, F2):
    """Return (e1, e2) with R == e1 F1 + e2 F2, or None."""
    for e2 in (1, -1):
        S = E.add(F1, F2 if e2 == 1 else E.neg(F2))
        if S is not None and S[0] == R[0]:
            return (1, e2) if S[1] == R[1] else (-1, -e2)
    return None


def index_calculus(E, n, P, Q, B, rng, decomp="semaev", yield_stats=None):
    """Solve Q = kP. Returns dict with k and cost counters."""
    p = E.p
    fb_xs, fb_pts = factor_base(E, B)
    F = len(fb_xs)
    fb_index = {x: i for i, x in enumerate(fb_xs)}
    K = F
    solver = Solver(n, K)
    group_ops = quad = 0
    table = None
    if decomp == "table":
        table = {}
        for i in range(F):
            for j in range(i, F):
                for e2 in ((1,) if i == j else (1, -1)):
                    S = E.add(fb_pts[i], fb_pts[j] if e2 == 1 else E.neg(fb_pts[j]))
                    group_ops += 1
                    if S is not None:
                        table.setdefault(S[0], []).append((i, j))
    tc, td = rng.randrange(n), rng.randrange(n)
    T = E.add(E.mul(tc, P), E.mul(td, Q))
    ca, cb = rng.randrange(n), rng.randrange(n)
    R = E.add(E.mul(ca, P), E.mul(cb, Q))
    trials = rels = 0
    cap = 3 * F + 50
    while solver.k is None and rels < cap:
        R = E.add(R, T)
        ca, cb = (ca + tc) % n, (cb + td) % n
        group_ops += 1
        trials += 1
        if R is None:
            continue
        if decomp == "semaev":
            pairs = decompose_semaev(E, R[0], fb_xs, fb_index, B)
            quad += F
        else:
            pairs = table.get(R[0], [])
        if yield_stats is not None:
            yield_stats["trials"] += 1
            yield_stats["decomps"] += len(pairs)
            yield_stats["hit"] += bool(pairs)
        for i, j in pairs:
            sg = signs_for(E, R, fb_pts[i], fb_pts[j])
            group_ops += 2
            if sg is None:
                continue  # S3 root whose sum has the wrong x (cannot happen)
            e1, e2 = sg
            row = {i: e1}
            row[j] = row.get(j, 0) + e2
            row[K] = -cb
            rels += 1
            if solver.add(row, ca) is not None:
                break
    k = solver.k
    ok = k is not None and E.mul(k, P) == Q
    return dict(k=k, ok=ok, F=F, trials=trials, rels=rels, quad=quad, group_ops=group_ops)


def _task(args):
    bits, ci, ntargets, Bs, seed, decomp, do_rho = args
    rng = random.Random(seed)
    E, n, P = gen_curve(bits, rng)
    out = []
    for t in range(ntargets):
        k = rng.randrange(1, n)
        Q = E.mul(k, P)
        rec = dict(bits=bits, n=n, p=E.p, runs=[])
        for B in Bs:
            ys = dict(trials=0, decomps=0, hit=0)
            t0 = time.perf_counter()
            r = index_calculus(E, n, P, Q, B, rng, decomp, ys)
            r["t"] = time.perf_counter() - t0
            r["B"] = B
            r["ok"] = r["ok"] and r["k"] == k
            r.update({"y_" + kk: v for kk, v in ys.items()})
            rec["runs"].append(r)
        if do_rho:
            t0 = time.perf_counter()
            kr, ops = rho(E, n, P, Q, rng)
            rec["rho_t"] = time.perf_counter() - t0
            rec["rho_ops"] = ops
            rec["rho_ok"] = kr == k
        out.append(rec)
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--bits", type=int, nargs="+", default=[16, 18, 20, 22, 24])
    ap.add_argument("--curves", type=int, default=4)
    ap.add_argument("--targets", type=int, default=2)
    ap.add_argument("--bexp", type=float, nargs="+", default=[0.30, 0.375, 0.45, 0.5, 0.55],
                    help="scan B = 2^round(e*bits)")
    ap.add_argument("--decomp", choices=["semaev", "table"], default="semaev")
    ap.add_argument("--seed", type=int, default=20261203)
    ap.add_argument("--jobs", type=int, default=os.cpu_count())
    a = ap.parse_args()
    tasks = []
    for b in a.bits:
        Bs = sorted({1 << max(3, round(e * b)) for e in a.bexp})
        for c in range(a.curves):
            tasks.append((b, c, a.targets, Bs, a.seed * 1000 + b * 50 + c, a.decomp, True))
    t0 = time.time()
    with ProcessPoolExecutor(a.jobs) as ex:
        res = [r for rs in ex.map(_task, tasks) for r in rs]
    allok = all(run["ok"] for r in res for run in r["runs"]) and all(r["rho_ok"] for r in res)
    print(f"decomposition = {a.decomp}; {a.curves} curves x {a.targets} targets per size; "
          f"seed {a.seed}")
    print(f"{'bits':>4} {'B':>7} {'|F|':>6} {'trials':>9} {'rels':>6} {'rels/|F|':>8} "
          f"{'yield/trial':>11} {'pred 2F^2/n':>11} {'hit frac':>8} {'1-e^-lam':>8} "
          f"{'quad solves':>12} {'grp ops':>10} {'IC s':>8} {'rho s':>7} {'rho ops':>9}")
    best = []
    for b in a.bits:
        rs = [r for r in res if r["bits"] == b]
        Bs = [run["B"] for run in rs[0]["runs"]]
        rho_t = sum(r["rho_t"] for r in rs) / len(rs)
        rho_ops = sum(r["rho_ops"] for r in rs) / len(rs)
        mlogn = sum(math.log2(r["n"]) for r in rs) / len(rs)
        cand = []
        for bi, B in enumerate(Bs):
            runs = [r["runs"][bi] for r in rs]
            m = lambda key: sum(x[key] for x in runs) / len(runs)
            ytr = sum(x["y_trials"] for x in runs)
            yl = sum(x["y_decomps"] for x in runs) / ytr
            hf = sum(x["y_hit"] for x in runs) / ytr
            lam = sum(2 * x["F"] ** 2 / (r["n"] - 1) * x["y_trials"] for x, r in zip(runs, rs)) / ytr
            cost = m("quad") + m("group_ops")
            print(f"{b:4d} {B:7d} {m('F'):6.0f} {m('trials'):9.0f} {m('rels'):6.0f} "
                  f"{m('rels') / m('F'):8.2f} {yl:11.3e} {lam:11.3e} {hf:8.3e} "
                  f"{1 - math.exp(-lam):8.3e} {m('quad'):12.0f} {m('group_ops'):10.0f} "
                  f"{m('t'):8.3f} {rho_t:7.3f} {rho_ops:9.0f}")
            cand.append((m("t"), B, cost, m("quad"), m("group_ops")))
        tb, Bb, cb, qb, gb = min(cand)
        best.append((b, mlogn, Bb, tb, cb, rho_t, rho_ops))
    print("\nbest B per size (by wall time) vs rho on the same curves/targets:")
    print(f"{'bits':>4} {'log2 n':>7} {'best B':>7} {'IC s':>8} {'IC cost':>12} {'IC/n':>7} "
          f"{'rho s':>7} {'rho ops':>9} {'IC s / rho s':>12}")
    for b, ln, Bb, tb, cb, rt, ro in best:
        print(f"{b:4d} {ln:7.2f} {Bb:7d} {tb:8.3f} {cb:12.0f} {cb / 2 ** ln:7.3f} {rt:7.3f} "
              f"{ro:9.0f} {tb / rt:12.1f}")
    xs = [x[1] for x in best]
    e1, _ = fit(xs, [math.log2(x[3]) for x in best])
    e2, _ = fit(xs, [math.log2(x[4]) for x in best])
    e3, _ = fit(xs, [math.log2(x[5]) for x in best])
    e4, _ = fit(xs, [math.log2(x[6]) for x in best])
    print(f"fitted exponents vs n: IC wall {e1:.3f}, IC op-count {e2:.3f}; "
          f"rho wall {e3:.3f}, rho ops {e4:.3f}")
    print(f"all {sum(len(r['runs']) for r in res)} IC solves and {len(res)} rho solves verified "
          f"k*P == Q: {allok}   wall {time.time() - t0:.1f}s")
    sys.exit(0 if allok else 1)


if __name__ == "__main__":
    main()
