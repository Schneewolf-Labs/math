#!/usr/bin/env python3
"""Tabu / plateau local search for counterexamples to WOWII conjectures.

Usage (from problems/wowii-graffiti):
  scripts/wowii_local_search.py --conj c180 --n 13 --seed 1 --steps 2000 --out results/search/

The state is a connected labelled simple graph on n vertices (adjacency
bitmasks). Each step evaluates all connectivity-preserving single-edge flips
plus a sample of rewires (delete one edge, add another) with one persistent
`wowii_check_stream --dump --stream` process, and moves to the best-scoring
non-tabu neighbour (ties broken randomly; equal or worse moves allowed).
Score (minimised, exact Fraction):
  inequality conjectures  L <= R : R - L if H=1, +inf if H=0;  violation iff < 0
  c199 (implication)             : max(0, tree-2-kappa) + hp;  violation iff == 0
  c190 (implication)             : max(0, (Ls+1)/2-d2nd) + hp; violation iff == 0
  test_tree (control, false!)    : "tree <= n-2" -> (n-2) - tree; violation iff < 0
  test_alpha (control, false!)   : "alpha <= n//2" -> n//2 - alpha; violation iff < 0
Standard library only.
"""
import argparse, json, os, random, subprocess, sys, threading, time
from fractions import Fraction

INEQ = ["c84", "c180", "c298", "c384b", "c389a", "c389af", "c389ac", "c392f",
        "c399c", "c402", "c418b", "c434d", "c434e"]
IMPL = ["c190", "c199"]
TESTS = ["test_tree", "test_alpha"]
ALL = INEQ + IMPL + TESTS


def graph6(n, adj):
    bits = []
    for j in range(1, n):
        aj = adj[j]
        for i in range(j):
            bits.append((aj >> i) & 1)
    while len(bits) % 6:
        bits.append(0)
    out = [chr(63 + n)]
    for k in range(0, len(bits), 6):
        v = 0
        for b in bits[k:k + 6]:
            v = (v << 1) | b
        out.append(chr(63 + v))
    return "".join(out)


def connected(n, adj):
    full = (1 << n) - 1
    seen = 1
    frontier = 1
    while frontier:
        nxt = 0
        f = frontier
        while f:
            low = f & -f
            nxt |= adj[low.bit_length() - 1]
            f ^= low
        frontier = nxt & ~seen
        seen |= nxt
    return seen == full


def edges_of(n, adj):
    return [(i, j) for j in range(1, n) for i in range(j) if (adj[j] >> i) & 1]


def flip(adj, i, j):
    a = list(adj)
    a[i] ^= 1 << j
    a[j] ^= 1 << i
    return a


def random_connected(n, rng, dmin, dmax):
    adj = [0] * n
    perm = list(range(n))
    rng.shuffle(perm)
    for k in range(1, n):  # random recursive tree
        u, v = perm[k], perm[rng.randrange(k)]
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    p = rng.uniform(dmin, dmax)
    for j in range(1, n):
        for i in range(j):
            if not (adj[j] >> i) & 1 and rng.random() < p:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    return adj, p


def parse_val(s):
    return Fraction(s)  # handles "3" and "14/3"


def parse_line(line):
    parts = line.split()
    d = {"g6": parts[0]}
    for kv in parts[1:]:
        k, _, v = kv.partition("=")
        d[k] = v
    return d


def score(conj, d):
    """Return (score or None for +inf, is_violation)."""
    if conj in INEQ:
        h, l, r = d[conj].split(":")
        if h != "1":
            return None, False
        s = parse_val(r) - parse_val(l)
        return s, s < 0
    n = int(d["n"])
    if conj == "c199":
        s = Fraction(max(0, int(d["tree"]) - 2 - int(d["kappa"])) + int(d["hp"]))
        return s, s == 0
    if conj == "c190":
        s = max(Fraction(0), Fraction(int(d["Ls"]) + 1, 2) - int(d["d2nd"])) + int(d["hp"])
        return s, s == 0
    if conj == "test_tree":
        s = Fraction(n - 2 - int(d["tree"]))
        return s, s < 0
    if conj == "test_alpha":
        s = Fraction(n // 2 - int(d["alpha"]))
        return s, s < 0
    raise ValueError(conj)


class Checker:
    def __init__(self, path):
        self.p = subprocess.Popen([path, "--dump", "--stream"], stdin=subprocess.PIPE,
                                  stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                                  text=True, bufsize=1)

    def batch(self, g6s):
        data = "".join(g + "\n" for g in g6s)

        def w():
            self.p.stdin.write(data)
            self.p.stdin.flush()
        t = threading.Thread(target=w)  # avoid pipe deadlock on big batches
        t.start()
        out = []
        for g in g6s:
            line = self.p.stdout.readline()
            if not line:
                raise RuntimeError("checker died")
            line = line.rstrip("\n")
            if line.split(" ", 1)[0] != g:
                raise RuntimeError("checker out of sync: %s vs %s" % (g, line[:40]))
            out.append(line)
        t.join()
        return out

    def close(self):
        try:
            self.p.stdin.close()
            self.p.wait(timeout=5)
        except Exception:
            self.p.kill()


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--conj", required=True, choices=ALL)
    ap.add_argument("--n", type=int, required=True)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--steps", type=int, default=2000)
    ap.add_argument("--out", default="results/search/")
    ap.add_argument("--checker", default=os.path.join(here, "wowii_check_stream"))
    ap.add_argument("--patience", type=int, default=60)
    ap.add_argument("--rewires", type=int, default=None, help="rewire samples per step (default 2n)")
    ap.add_argument("--tabu", type=int, default=500, help="tabu list length (labelled edge sets)")
    ap.add_argument("--min-density", type=float, default=0.0, help="lower bound of the per-restart extra-edge probability")
    ap.add_argument("--max-density", type=float, default=1.0)
    ap.add_argument("--stop-on-viol", action="store_true", help="stop after the first violation (for tests)")
    a = ap.parse_args()
    n = a.n
    assert 2 <= n <= 14
    rng = random.Random(a.seed)
    nrew = a.rewires if a.rewires is not None else 2 * n
    os.makedirs(a.out, exist_ok=True)
    vpath = os.path.join(a.out, "viol_%s_n%d.txt" % (a.conj, n))
    lpath = os.path.join(a.out, "log_%s_n%d.jsonl" % (a.conj, n))
    chk = Checker(a.checker)
    t0 = time.time()

    best_s, best_g = None, None          # global
    nviol, seen_viol = 0, set()
    restarts = 0
    step = 0
    first_viol_step = None

    def better(x, y):  # None = +inf
        return x is not None and (y is None or x < y)

    def fresh():
        adj, _ = random_connected(n, rng, a.min_density, a.max_density)
        g = graph6(n, adj)
        line = chk.batch([g])[0]
        s, v = score(a.conj, parse_line(line))
        return adj, s, line, v

    def report_viol(line):
        nonlocal nviol, first_viol_step
        g = line.split(" ", 1)[0]
        if g in seen_viol:
            return
        seen_viol.add(g)
        nviol += 1
        if first_viol_step is None:
            first_viol_step = step
        msg = "VIOL %s %s" % (a.conj, line)
        print(msg, flush=True)
        with open(vpath, "a") as f:
            f.write(msg + "\n")

    def new_restart():
        nonlocal best_s, best_g
        adj, s, line, v = fresh()
        if v:
            report_viol(line)
        if better(s, best_s) or best_g is None:
            best_s, best_g = s, line.split(" ", 1)[0]
        return adj, s

    adj, cur_s = new_restart()
    rbest, since = cur_s, 0
    tabu, tabu_q = set(), []

    def push_tabu(adj):
        k = tuple(adj)
        tabu.add(k)
        tabu_q.append(k)
        if len(tabu_q) > a.tabu:
            tabu.discard(tabu_q.pop(0))

    push_tabu(adj)
    while step < a.steps:
        step += 1
        E = edges_of(n, adj)
        nonE = [(i, j) for j in range(1, n) for i in range(j) if not (adj[j] >> i) & 1]
        cands = []
        for (i, j) in nonE:
            cands.append(flip(adj, i, j))
        for (i, j) in E:
            b = flip(adj, i, j)
            if connected(n, b):
                cands.append(b)
        if E and nonE:
            for _ in range(nrew):
                (i, j), (k, l) = rng.choice(E), rng.choice(nonE)
                b = flip(flip(adj, i, j), k, l)
                if connected(n, b):
                    cands.append(b)
        cands = [c for c in cands if tuple(c) not in tabu]
        uniq = {}
        for c in cands:
            uniq.setdefault(tuple(c), c)
        cands = list(uniq.values())
        if not cands:
            restarts += 1
            adj, cur_s = new_restart()
            rbest, since = cur_s, 0
            push_tabu(adj)
            continue
        g6s = [graph6(n, c) for c in cands]
        lines = chk.batch(g6s)
        scored = []
        for c, line in zip(cands, lines):
            s, v = score(a.conj, parse_line(line))
            if v:
                report_viol(line)
            if better(s, best_s):
                best_s, best_g = s, line.split(" ", 1)[0]
            scored.append((s, c))
        fin = [x for x in scored if x[0] is not None]
        if fin:
            m = min(x[0] for x in fin)
            pool = [c for s, c in fin if s == m]
        else:
            m, pool = None, [c for _, c in scored]
        adj, cur_s = rng.choice(pool), m
        push_tabu(adj)
        if better(cur_s, rbest):
            rbest, since = cur_s, 0
        else:
            since += 1
        if a.stop_on_viol and nviol:
            break
        if since >= a.patience and step < a.steps:
            restarts += 1
            adj, cur_s = new_restart()
            rbest, since = cur_s, 0
            push_tabu(adj)
        if step % 200 == 0:
            el = time.time() - t0
            print("[%s n=%d] step %d restarts %d best %s %s viol %d (%.1f steps/s)" %
                  (a.conj, n, step, restarts, best_s, best_g, nviol, step / el), file=sys.stderr, flush=True)
    chk.close()
    el = time.time() - t0
    rec = {"conj": a.conj, "n": n, "seed": a.seed, "steps": step, "restarts": restarts,
           "best_score": "inf" if best_s is None else str(best_s), "best_graph6": best_g,
           "violations": nviol, "first_viol_step": first_viol_step,
           "seconds": round(el, 2), "steps_per_s": round(step / el, 2) if el > 0 else None}
    with open(lpath, "a") as f:
        f.write(json.dumps(rec) + "\n")
    print("[%s n=%d] done: %s" % (a.conj, n, json.dumps(rec)), file=sys.stderr, flush=True)


if __name__ == "__main__":
    main()
