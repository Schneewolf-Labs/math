#!/usr/bin/env python3
"""Route S: CNF for "permutation of F_2^n with DU <= bound", solved by CaDiCaL with text LRAT.

Encoding (documented in NOTES.md, "SAT encoding"):
  x(i,v)  [i,v in 0..N-1]  <=> F(i) = v                          N*N vars
  d(a,p,b) [a in 1..N-1, p = index of unordered pair {x, x^a}, b in 0..N-1]
          is implied by "pair p has output difference b"          (N-1)*(N/2)*N vars
  Clauses:
   (P1) each i: OR_v x(i,v)          (P2) each i, v<w: -x(i,v) | -x(i,w)
   (P3) each v, i<j: -x(i,v) | -x(j,v)   (injective; with P1 => bijective)
   (D)  each (a,p={x,y},b), v: -x(x,v) | -x(y,v^b) | d(a,p,b)
   (A)  each (a,b): at most bound/2 of the N/2 d(a,.,b) true (naive: all (bound/2+1)-subsets)
  Symmetry-breaking units for --level L1 (F(0)=0), L2b (+F(1)=1,F(2)=2), L2 (+F(3)=4),
  L3 (+F(4)=8), L4 (L3 + F(8) < F(x) for x=9..15, binary clauses).
Soundness of the UNSAT direction: any permutation with DU<=bound gives a model by setting
d(a,p,b) := [pair p has difference b]; (A) holds because DDT[a][b] = 2 * #pairs.
Completeness (SAT models decode to valid functions) is checked by decoding & re-verifying.
"""

from __future__ import annotations

import argparse
import itertools
import json
import os
import subprocess
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import apn_lib  # noqa: E402

DEFAULT_CADICAL = os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.19.0/bin/cadical")
UNITS = {
    "L0": [],
    "L1": [(0, 0)],
    "L2b": [(0, 0), (1, 1), (2, 2)],
    "L2": [(0, 0), (1, 1), (2, 2), (3, 4)],
    "L3": [(0, 0), (1, 1), (2, 2), (3, 4), (4, 8)],
    "L4": [(0, 0), (1, 1), (2, 2), (3, 4), (4, 8)],
}
MIN8 = {"L4"}  # adds F(8) < F(x) for 9 <= x <= 15: clauses -x(8,w) | -x(x,v) for v < w


def build(n: int, bound: int, level: str):
    N = 1 << n
    X = lambda i, v: 1 + i * N + v  # noqa: E731
    pairs = {a: [(x, x ^ a) for x in range(N) if x < x ^ a] for a in range(1, N)}
    nxt = N * N + 1
    D = {}
    for a in range(1, N):
        for p in range(len(pairs[a])):
            for b in range(N):
                D[a, p, b] = nxt
                nxt += 1
    cls = []
    for i in range(N):
        cls.append([X(i, v) for v in range(N)])
        for v, w in itertools.combinations(range(N), 2):
            cls.append([-X(i, v), -X(i, w)])
    for v in range(N):
        for i, j in itertools.combinations(range(N), 2):
            cls.append([-X(i, v), -X(j, v)])
    for a in range(1, N):
        for p, (x, y) in enumerate(pairs[a]):
            for b in range(N):
                for v in range(N):
                    cls.append([-X(x, v), -X(y, v ^ b), D[a, p, b]])
    k = bound // 2 + 1
    for a in range(1, N):
        for b in range(N):
            for S in itertools.combinations(range(len(pairs[a])), k):
                cls.append([-D[a, p, b] for p in S])
    if level in MIN8 and N == 16:
        for x in range(9, N):
            for v in range(N):
                for w in range(v + 1, N):
                    cls.append([-X(8, w), -X(x, v)])
    if bound > 2 and level in ("L2", "L3", "L4"):
        raise SystemExit("L2 uses the APN property; use L2b for bound > 2")
    for i, v in UNITS[level]:
        cls.append([X(i, v)])
    return nxt - 1, cls, X


def lrat_stats(path: str):
    adds = dels = rat = 0
    with open(path) as f:
        for line in f:
            t = line.split()
            if not t:
                continue
            if t[1] == "d":
                dels += 1
                continue
            adds += 1
            z = t.index("0", 1)
            if any(int(h) < 0 for h in t[z + 1:-1]):
                rat += 1
    return adds, dels, rat


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, default=4)
    ap.add_argument("--bound", type=int, default=2)
    ap.add_argument("--level", default="L1", choices=sorted(UNITS))
    ap.add_argument("--out", default="/tmp/apn_sat")
    ap.add_argument("--cadical", default=DEFAULT_CADICAL)
    a = ap.parse_args()
    os.makedirs(a.out, exist_ok=True)
    nv, cls, X = build(a.n, a.bound, a.level)
    stem = os.path.join(a.out, f"apn_n{a.n}_du{a.bound}_{a.level}")
    with open(stem + ".cnf", "w") as f:
        f.write(f"p cnf {nv} {len(cls)}\n")
        for c in cls:
            f.write(" ".join(map(str, c)) + " 0\n")
    t0 = time.time()
    r = subprocess.run([a.cadical, "--lrat", "--no-binary", stem + ".cnf", stem + ".lrat"],
                       capture_output=True, text=True)
    dt = time.time() - t0
    res = {"n": a.n, "bound": a.bound, "level": a.level, "vars": nv, "clauses": len(cls),
           "cnf_bytes": os.path.getsize(stem + ".cnf"), "exit": r.returncode,
           "solve_wall_s": round(dt, 3)}
    if r.returncode == 20:
        adds, dels, rat = lrat_stats(stem + ".lrat")
        res.update(result="UNSAT", lrat_bytes=os.path.getsize(stem + ".lrat"),
                   lrat_additions=adds, lrat_deletions=dels, rat_steps=rat)
    elif r.returncode == 10:
        true = {int(t) for line in r.stdout.splitlines() if line.startswith("v ")
                for t in line.split()[1:] if int(t) > 0}
        N = 1 << a.n
        F = [next(v for v in range(N) if X(i, v) in true) for i in range(N)]
        du = apn_lib.differential_uniformity(F)
        assert apn_lib.is_perm(F) and du <= a.bound, (F, du)
        res.update(result="SAT", model=F, model_du=du)
    else:
        res.update(result="ERROR", stderr=r.stderr[-500:])
    print(json.dumps(res))


if __name__ == "__main__":
    main()
