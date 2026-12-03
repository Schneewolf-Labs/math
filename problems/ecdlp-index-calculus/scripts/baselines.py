"""Generic ECDLP baselines on toy prime-order curves: BSGS and Pollard rho.

Pollard rho: r-adding walk (Teske) with r = 20 partitions, distinguished points
(serial van Oorschot-Wiener: after each DP the walk restarts at S + T, one group
op), no negation map.  Cost unit = group operations (affine additions),
including table-building / restart ops.

Usage:
  python3 scripts/baselines.py                 # full measurement 2^20..2^44
  python3 scripts/baselines.py --bits 20 24 28 --curves 2 --targets 2
"""
import argparse
import math
import os
import random
import sys
import time
from concurrent.futures import ProcessPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ec import gen_curve  # noqa: E402

R_PARTS = 20


def bsgs(E, n, P, Q):
    """Return (k, group_ops). Full baby table of size m = ceil(sqrt n)."""
    m = math.isqrt(n - 1) + 1
    table = {}
    R = None
    ops = 0
    for j in range(m):
        table.setdefault(R, j)
        R = E.add(R, P)
        ops += 1
    step = E.neg(R)  # -(mP)
    G = Q
    for i in range(m + 1):
        j = table.get(G)
        if j is not None:
            return (i * m + j) % n, ops
        G = E.add(G, step)
        ops += 1
    raise RuntimeError("BSGS failed")


def rho(E, n, P, Q, rng, r=R_PARTS, dp_bits=None):
    """Return (k, group_ops) with k*P == Q (caller verifies)."""
    p, A = E.p, E.a
    if dp_bits is None:
        dp_bits = max(0, n.bit_length() // 4 - 1)
    mask = (1 << dp_bits) - 1
    mults = []
    for _ in range(r):
        c, d = rng.randrange(n), rng.randrange(n)
        mults.append((c, d, E.add(E.mul(c, P), E.mul(d, Q))))
    tc, td = rng.randrange(n), rng.randrange(n)
    T = E.add(E.mul(tc, P), E.mul(td, Q))
    a0, b0 = rng.randrange(n), rng.randrange(n)
    S = E.add(E.mul(a0, P), E.mul(b0, Q))
    ops = 0
    table = {}
    max_walk = 20 << dp_bits
    while True:
        X, ca, cb = S, a0, b0
        walk = 0
        while X is not None:
            x, y = X
            if ((x // r) & mask) == 0:
                break
            c, d, M = mults[x % r]
            mx, my = M
            if x != mx:
                lam = (my - y) * pow(mx - x, -1, p) % p
                nx = (lam * lam - x - mx) % p
                X = (nx, (lam * (x - nx) - y) % p)
            else:
                X = E.add(X, M)
            ca += c
            cb += d
            ops += 1
            walk += 1
            if walk > max_walk:
                X = None  # fruitless cycle, abandon
        if X is not None:
            ca %= n
            cb %= n
            prev = table.get(X)
            if prev is None:
                table[X] = (ca, cb)
            else:
                a2, b2 = prev
                if (b2 - cb) % n:
                    return (ca - a2) * pow(b2 - cb, -1, n) % n, ops
        S = E.add(S, T)
        a0, b0 = (a0 + tc) % n, (b0 + td) % n
        ops += 1


def _task(args):
    bits, ci, ntargets, seed, do_bsgs = args
    rng = random.Random(seed)
    E, n, P = gen_curve(bits, rng)
    out = []
    for t in range(ntargets):
        k = rng.randrange(1, n)
        Q = E.mul(k, P)
        t0 = time.perf_counter()
        kr, ops_r = rho(E, n, P, Q, rng)
        tr = time.perf_counter() - t0
        ok = E.mul(kr, P) == Q and kr == k
        rec = dict(bits=bits, n=n, p=E.p, rho_ops=ops_r, rho_t=tr, ok=ok)
        if do_bsgs:
            t0 = time.perf_counter()
            kb, ops_b = bsgs(E, n, P, Q)
            rec["bsgs_ops"] = ops_b
            rec["bsgs_t"] = time.perf_counter() - t0
            rec["ok"] = ok and kb == k and E.mul(kb, P) == Q
        out.append(rec)
    return out


def fit(xs, ys):
    """Least squares y = c + e x; returns (e, c)."""
    m = len(xs)
    mx, my = sum(xs) / m, sum(ys) / m
    sxx = sum((x - mx) ** 2 for x in xs)
    sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    e = sxy / sxx
    return e, my - e * mx


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--bits", type=int, nargs="+", default=[20, 24, 28, 32, 36, 40, 44])
    ap.add_argument("--curves", type=int, default=6)
    ap.add_argument("--targets", type=int, default=4)
    ap.add_argument("--bsgs-max", type=int, default=36)
    ap.add_argument("--seed", type=int, default=20261203)
    ap.add_argument("--jobs", type=int, default=os.cpu_count())
    a = ap.parse_args()
    tasks = [(b, c, a.targets, a.seed * 1000 + b * 50 + c, b <= a.bsgs_max)
             for b in a.bits for c in range(a.curves)]
    t0 = time.time()
    with ProcessPoolExecutor(a.jobs) as ex:
        res = [r for rs in ex.map(_task, tasks) for r in rs]
    allok = all(r["ok"] for r in res)
    print(f"r={R_PARTS}-adding walk, DP bits = bitlen(n)//4 - 1, seed {a.seed}, "
          f"{a.curves} curves x {a.targets} targets per size")
    print(f"{'bits':>4} {'solves':>6} {'mean log2 n':>11} {'rho ops':>12} {'rho/sqrt(n)':>11} "
          f"{'sd':>6} {'rho s':>7} {'bsgs ops':>12} {'bsgs/sqrt(n)':>12}")
    xs, ys, ratios_all, xb, yb = [], [], [], [], []
    for b in a.bits:
        rs = [r for r in res if r["bits"] == b]
        ratios = [r["rho_ops"] / math.sqrt(r["n"]) for r in rs]
        ratios_all += ratios
        mr = sum(ratios) / len(ratios)
        sd = math.sqrt(sum((x - mr) ** 2 for x in ratios) / (len(ratios) - 1))
        ln = sum(math.log2(r["n"]) for r in rs) / len(rs)
        mo = sum(r["rho_ops"] for r in rs) / len(rs)
        mt = sum(r["rho_t"] for r in rs) / len(rs)
        xs.append(ln)
        ys.append(math.log2(mo))
        bs = ""
        if "bsgs_ops" in rs[0]:
            mb = sum(r["bsgs_ops"] for r in rs) / len(rs)
            rb = sum(r["bsgs_ops"] / math.sqrt(r["n"]) for r in rs) / len(rs)
            xb.append(ln)
            yb.append(math.log2(mb))
            bs = f"{mb:12.0f} {rb:12.3f}"
        print(f"{b:4d} {len(rs):6d} {ln:11.2f} {mo:12.0f} {mr:11.3f} {sd:6.3f} {mt:7.2f} {bs}")
    e, c = fit(xs, ys)
    m = sum(ratios_all) / len(ratios_all)
    se = math.sqrt(sum((x - m) ** 2 for x in ratios_all) / (len(ratios_all) - 1) / len(ratios_all))
    print(f"rho: fitted exponent log2(mean ops) ~ {e:.4f} log2(n) + {c:.3f}  ({len(xs)} sizes, {len(res)} solves)")
    print(f"rho: pooled mean ops/sqrt(n) = {m:.3f} +- {se:.3f} (s.e.);  sqrt(pi/2) = {math.sqrt(math.pi / 2):.3f}")
    if xb:
        eb, cb = fit(xb, yb)
        print(f"bsgs: fitted exponent {eb:.4f} (+{cb:.3f}); expected mean ~1.5 sqrt(n)")
    print(f"all {len(res)} solves verified k*P == Q: {allok}   wall {time.time() - t0:.1f}s")
    sys.exit(0 if allok else 1)


if __name__ == "__main__":
    main()
