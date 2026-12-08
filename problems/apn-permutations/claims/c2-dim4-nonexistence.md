# C2 — No APN permutation of F_2^4

- **Status:** `lean-verified` (2026-12-08). This is a **known theorem** (Hou 2006; Calderini–Sala–Villa 2017). What is new here is a kernel-checked proof. Headline: `SchneewolfMath.APN.no_apn_perm_dim4 : ¬ ∃ F : Nat → Nat, IsPermOn 4 F ∧ IsAPN 4 F` (`SchneewolfMath/APN/Dim4.lean`), axioms `[propext, Classical.choice, Quot.sound]`. Two parts:
  - **Finite core** `dim4_core`: a fuel-recursive backtracker over L4 normal forms (15,537 nodes) with a generic soundness proof, 71 leaf modules.
  - **WLOG chain:** generic transport lemmas `IsAPN.xor_const`, `IsAPN.hom_comp`, `IsAPN.comp_hom`, and `IsPermOn.surj`, all for every n. Concrete maps are `lin4` column maps, additive for all inputs by a bitwise proof, with finite `decide +kernel` checks.
  - Audited by Vera: trusted defs unchanged; independent `#print axioms` run.
  - An alternative WLOG proof (table maps, 73 modules) is on branch `apn-wlog-codex`. It is verified but not merged.
- **Dependencies:** normalizations N-trans, N-lin, N-indep, N-4th, N-in-lin + counting lemma + argmin (NOTES.md) for the levels above L0.
- **Statement:** no bijection F : F_2^4 → F_2^4 has DU(F) = 2.
- **Evidence:**
  - Route B, exhaustive backtracking, 0 solutions at every level. L0: 54,322,857,393 nodes (16 parallel subtrees). L1: 3,395,178,587 nodes. L2b: 16,167,520. L2: 1,347,297. L2+: 602,777. L3: 106,365. L4: 15,537. The L0 run uses no normalization at all.
  - Route S: UNSAT, with 0 RAT steps at every level. LRAT sizes: L2 193,176,420 bytes; L3 8,957,923; L4 1,976,505.
  - Non-vacuity: the L4 constraints with DU ≤ 4 are satisfiable (`logs/nonvacuity_L4.txt`).
  - Controls: the DU ≤ 4 versions are satisfiable in both routes, and n = 3 has 10,752 APN permutations.
  - Logs are in `logs/`.
- **Lean route taken:** kernel backtracking (Route B), not SAT. The SAT encoding lemma exists on branch `apn-sat`, but its certificate half does not scale; see NOTES.md, Phase 1.
