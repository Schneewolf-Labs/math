# C2 — No APN permutation of F_2^4

- **Status:** `tested` (already a theorem: Hou 2006; Calderini–Sala–Villa 2017. Here we re-check it independently by computer.)
- **Dependencies:** normalizations N-trans, N-lin, N-indep, N-4th (NOTES.md) for the levels above L0.
- **Statement:** no bijection F : F_2^4 → F_2^4 has DU(F) = 2.
- **Evidence:**
  - Route B, exhaustive backtracking, 0 solutions at every level. L0: 54,322,857,393 nodes (16 parallel subtrees). L1: 3,395,178,587 nodes. L2b: 16,167,520. L2: 1,347,297. L2+: 602,777. The L0 run uses no normalization at all.
  - Route S: the CNF at L2 is UNSAT. Its LRAT is 193 MB with 0 RAT steps.
  - Controls: the DU ≤ 4 versions are satisfiable in both routes, and n = 3 has 10,752 APN permutations.
  - Logs are in `logs/`.
- **Lean plan:** Route B at L2+, chunked by prefix (NOTES.md, "Kernel cost estimate").
