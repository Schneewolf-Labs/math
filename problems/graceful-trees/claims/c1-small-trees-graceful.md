# C1: every tree on at most N vertices is graceful (exhaustive search)

**Statement.** For every n with 1 ≤ n ≤ N, every tree on n vertices has a graceful labeling. The tree counts per n (one representative per isomorphism class) equal OEIS A000055.

- **Status:** `tested`, for **N = 24** (all 39,299,897 trees on 24 vertices are graceful; 0 fails; counts = A000055). Ours is a re-run of a known result: the published record is ≤ 35 vertices (Fang 2010; see C2 and `NOTES.md`). It is not a new result. The point is a clean, self-contained, reproducible certificate pipeline that a later Lean phase can kernel-check.
- **Dependencies:** none.
- **Evidence:** `scripts/graceful.py` (Python 3.10.12, stdlib only, deterministic), 2026-12-06, 22 worker processes.
  - `python3 scripts/graceful.py --run 1 20 --jobs 22 --cert-max 14 --cert-out certificates_n1-14.json` → `logs/run_n1-20.log`: **ALL TREES GRACEFUL**, 49.6 s wall.
  - `python3 scripts/graceful.py --run 21 24 --jobs 22` → `logs/run_n21-24.log`: **ALL TREES GRACEFUL** for n = 21 (91.5 s), 22 (246.6 s), 23 (790.6 s), 24 (2261.5 s); total 3392.7 s, `rc=0`.
  - For every n, three checks were made:
    - The WROM generator's count equals A000055[n].
    - The AHU canonical forms (BLAKE2b-128 digests) of the generated trees are pairwise distinct. With the count matching, this means every isomorphism class appears exactly once. A digest collision could only produce a false *duplicate* report, so this check fails safe.
    - Every labeling found was re-checked by the independent verifier `is_graceful`: it tests that f is a bijection onto {0..m} and that the sorted edge differences are 1..m.

| n | trees (= A000055) | search nodes | max nodes / tree |
|---|---|---|---|
| 1–20 | matches A000055 (823,065 at n=20) | — | 26,012 (at n=20) |
| 21 | 2,144,505 | 507,381,401 | 31,241 |
| 22 | 5,623,756 | 1,385,462,683 | 91,230 |
| 23 | 14,828,074 | 3,966,416,367 | 119,968 |
| 24 | 39,299,897 | 11,454,133,217 | 87,294 |

(n = 1..20 totalled 49.6 s wall and are itemized in `logs/run_n1-20.log`, each matching A000055 with 0 fails; the per-n node counts there run 0 → 164,871,693. n = 21..23 are from `logs/run_n21-24.log`. Every n: fails = 0, distinct isomorphism classes = A000055, fallback complete-search invocations = 0.)

  - "fallback = 0" at every n: the heuristic phase (seeded connected-only restarts) labelled every tree, so the complete search was never needed at scale. Its correctness is covered by the selftest.
- **Certificates:** `certificates_n1-14.json` holds 5,447 (tree, labeling) pairs, one per isomorphism class for n = 1..14. Trees are stored as parent arrays (root 0) and labels as f[0..n−1]. `python3 scripts/graceful.py --verify-certs certificates_n1-14.json` re-checks them independently: each entry is a tree and is graceful, and the per-n count and number of distinct isomorphism classes equal A000055. Result: ALL OK.
- **What would be needed for `lean-verified`:**
  - (a) A kernel-checkable `isGraceful` on an edge list. Easy: `decide` on a finite list.
  - (b) A proof that the certificate list **covers every tree on n vertices up to isomorphism.** This is the hard part. Options:
    - a verified canonical form plus a counting argument against a formally proved count; or
    - a verified enumerator, e.g. via Prüfer codes. Every labelled tree on [n] is the image of a Prüfer sequence, so one could check gracefulness for all n^(n−2) labelled trees directly. That is infeasible beyond n ≈ 9–10 inside the kernel, so it needs relabeling-invariance plus an isomorphism-class cover.

  (b) is the actual research question for the Lean phase. The certificates alone do not prove C1.
