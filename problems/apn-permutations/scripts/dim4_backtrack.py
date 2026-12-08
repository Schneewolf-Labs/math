#!/usr/bin/env python3
"""Route B: exhaustive backtracking for permutations F of F_2^n with DU(F) <= bound.

Assign F(0), F(1), ..., F(N-1) in order.  Assigning F(k)=v creates, for every j<k,
the unordered input pair {j,k} with input difference a = j^k and output difference
b = F(j)^v.  Each unordered pair contributes exactly 2 to DDT[a][b] (x=j and x=k),
so DDT[a][b] <= bound  <=>  #pairs(a,b) <= bound/2.  Pruning: v already used, or
some pair count would exceed bound/2.  A full assignment passing all prunes is a
permutation with DU <= bound (every DDT entry with a != 0 is a sum of pair counts).

Node count = number of partial assignments accepted (root = the empty assignment
counts as 1; an assignment forced by symmetry breaking counts as a node as well).

Symmetry-breaking levels (justifications in NOTES.md, section "Normalizations"):
  L0  none
  L1  F(0) = 0
  L2  L1 + F(1)=1, F(2)=2, F(3)=4          (DU<=2 only; uses APN for F(3))
  L2b L1 + F(1)=1, F(2)=2                  (valid for any bound)
  L2+ L2 + F(4) in {3,5,6,7,8}             (DU<=2 only)
  L3  L2 + F(4)=8                           (DU<=2 only; input-side linear map, see NOTES N-in)
  L4  L3 + F(8) < F(x) for x = 9..15        (DU<=2 only; input-side choice of 4th basis vector)
"""

from __future__ import annotations

import argparse
import json
import sys
import time

LEVELS = {
    "L0": ({}, None),
    "L1": ({0: 0}, None),
    "L2b": ({0: 0, 1: 1, 2: 2}, None),
    "L2": ({0: 0, 1: 1, 2: 2, 3: 4}, None),
    "L2+": ({0: 0, 1: 1, 2: 2, 3: 4}, (4, {3, 5, 6, 7, 8})),
    "L3": ({0: 0, 1: 1, 2: 2, 3: 4, 4: 8}, None),
    "L4": ({0: 0, 1: 1, 2: 2, 3: 4, 4: 8}, None),
}
MIN8 = {"L4"}  # levels imposing F(8) < F(x) for 9 <= x <= 15


def search(n: int, bound: int, level: str, max_solutions: int | None,
           node_cap: int | None, time_cap: float | None, progress: float = 30.0):
    N = 1 << n
    cap = bound // 2
    fixed, restrict = LEVELS[level]
    min8 = level in MIN8 and N == 16
    if bound > 2 and level in ("L2", "L2+", "L3", "L4"):
        raise SystemExit("L2/L2+ use the APN property; use L2b for bound > 2")
    F = [-1] * N
    cnt = [[0] * N for _ in range(N)]
    used = [False] * N
    nodes = 0
    sols = 0
    first = None
    t0 = time.time()
    last = t0
    aborted = None
    depth_nodes = [0] * (N + 1)
    work = [0, 0]  # candidate tests, DDT-cell lookups (kernel-cost proxy)

    def rec(k: int) -> bool:
        nonlocal nodes, sols, first, last, aborted
        nodes += 1
        depth_nodes[k] += 1
        if node_cap is not None and nodes >= node_cap:
            aborted = "node_cap"
            return True
        if (nodes & 0xFFFF) == 0:
            now = time.time()
            if time_cap is not None and now - t0 > time_cap:
                aborted = "time_cap"
                return True
            if now - last > progress:
                last = now
                print(f"  .. nodes={nodes:,} t={now - t0:.0f}s depth_nodes={depth_nodes[:8]}",
                      file=sys.stderr, flush=True)
        if k == N:
            sols += 1
            if first is None:
                first = F[:]
            return max_solutions is not None and sols >= max_solutions
        if k in fixed:
            cands = (fixed[k],)
        elif min8 and k == 8:
            # F(9..15) are exactly the 7 still-unused values, so F(8) < all of them
            # <=> F(8) = the least unused value.
            cands = (min(v for v in range(N) if not used[v]),)
        elif restrict is not None and k == restrict[0]:
            cands = sorted(restrict[1])
        else:
            cands = range(N)
        for v in cands:
            work[0] += 1
            if used[v]:
                continue
            ok = True
            for j in range(k):
                work[1] += 1
                if cnt[j ^ k][F[j] ^ v] >= cap:
                    ok = False
                    break
            if not ok:
                continue
            for j in range(k):
                cnt[j ^ k][F[j] ^ v] += 1
            used[v] = True
            F[k] = v
            stop = rec(k + 1)
            F[k] = -1
            used[v] = False
            for j in range(k):
                cnt[j ^ k][F[j] ^ v] -= 1
            if stop:
                return True
        return False

    rec(0)
    return {
        "n": n, "bound": bound, "level": level, "nodes": nodes, "solutions": sols,
        "complete": aborted is None and (max_solutions is None or sols < max_solutions),
        "aborted": aborted, "seconds": round(time.time() - t0, 3),
        "nodes_per_depth": depth_nodes, "candidate_tests": work[0], "cell_lookups": work[1],
        "first_solution": None if first is None else "".join(f"{v:x}" for v in first) if N == 16 else first,
    }


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, default=4)
    ap.add_argument("--bound", type=int, default=2)
    ap.add_argument("--level", default="L1", choices=sorted(LEVELS))
    ap.add_argument("--max-solutions", type=int, default=None)
    ap.add_argument("--node-cap", type=int, default=None)
    ap.add_argument("--time-cap", type=float, default=None)
    a = ap.parse_args()
    r = search(a.n, a.bound, a.level, a.max_solutions, a.node_cap, a.time_cap)
    print(json.dumps(r))


if __name__ == "__main__":
    main()
