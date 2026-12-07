# C5: Schur S(4)=44 is out of reach for the current kernel-only RUP pipeline

- **Status:** `informal` (a measured feasibility finding, not a theorem). S(4)=44
  itself is classical and was established formally by others via native
  reflection (LRAT-Catcher); we neither prove nor claim it kernel-only.
- **What is on `main`:** the 4-color Schur encoding with its soundness lemma
  (`encodeSchur_sound`), `schur45_cnf_eq` (encoding = CNF, by `decide +kernel`),
  the kernel-checked n=44 lower-bound coloring, and an explicitly **conditional**
  upper bound `schur4_upper_of_unsat : (encodeSchur 45).Unsat → ∀ coloring, HasMonoSchur`.
  No UNSAT certificate at 45 is checked, so S(4)=44 is NOT proved here.
- **Why not (recon, 2026-12-07):** the n=45 refutation is ~0.75 GB of LRAT across
  a 256-leaf cube split (biggest leaf 44 MB). At the W(3,3) kernel-checking density
  (~6 KB of certificate per ~3 GiB checkpoint module) this is on the order of 10^5
  kernel modules. Cube-and-conquer (proved sound in `CubeAndConquer.lean`, validated
  on W(2,4)) bounds per-leaf memory but not total kernel work, so the module count
  tracks the 0.75 GB total and is infeasible to build/commit.
- **Frontier:** this Mathlib-free kernel-only line is practical for certificates up
  to a few MB (W(3,3) = 0.82 MB, 132 modules). Crossing to S(4) would need a
  substantially more memory-efficient kernel-reducible checker, which is a separate
  research problem, not a bigger build.
