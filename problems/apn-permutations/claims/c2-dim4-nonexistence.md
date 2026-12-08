# C2 — No APN permutation of F_2^4

- **Status:** `tested` (already a theorem: Hou 2006; Calderini–Sala–Villa 2017. Here we re-check it independently by computer.)
- **Dependencies:** normalizations N-trans, N-lin, N-indep, N-4th, N-in-lin + counting lemma + argmin (NOTES.md) for the levels above L0.
- **Statement:** no bijection F : F_2^4 → F_2^4 has DU(F) = 2.
- **Evidence:**
  - Route B, exhaustive backtracking, 0 solutions at every level. L0: 54,322,857,393 nodes (16 parallel subtrees). L1: 3,395,178,587 nodes. L2b: 16,167,520. L2: 1,347,297. L2+: 602,777. L3: 106,365. L4: 15,537. The L0 run uses no normalization at all.
  - Route S: UNSAT, with 0 RAT steps at every level. LRAT sizes: L2 193,176,420 bytes; L3 8,957,923; L4 1,976,505.
  - Non-vacuity: the L4 constraints with DU ≤ 4 are satisfiable (`logs/nonvacuity_L4.txt`).
  - Controls: the DU ≤ 4 versions are satisfiable in both routes, and n = 3 has 10,752 APN permutations.
  - Logs are in `logs/`.
- **Lean plan:** SAT at L4 (1.98 MB RUP-only LRAT, ~80–320 chunks, ~2.4× W(3,3)), plus the encoding lemma and the normalization chain. Route B at L4 (15,537 nodes) is the fallback. See NOTES.md, "Revised kernel cost estimate".
