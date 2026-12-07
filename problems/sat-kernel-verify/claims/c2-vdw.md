# C2: W(2,3) = 9 and W(2,4) = 35

- **Status:** `lean-verified` (both mathematical values are known)
- **Dependencies:** C1; proved encoding soundness and kernel-checked witnesses.
- **Statement:** W(2,3) = 9 and W(2,4) = 35, where each number is defined by
  its least forcing-length property, independently of the certificate or bound.
- **Lean:** `SchneewolfMath.Sat.vdw_2_3` and `SchneewolfMath.Sat.vdw2_4`.
  For the four-term case, `encodeVdW2_4_sound` transfers CNF unsatisfiability
  to arbitrary colorings; `vdw35_cnf_eq` checks the exact external formula;
  `vdw2_4_35_unsat` checks the complete RUP refutation in one kernel reduction.
  `vdw2_4_lower` proves the 34-position witness is AP-free;
  `forcesMonoAP4_mono`, `vdw2_4_least`, and `vdw2_4_ge` establish minimality.
- **Witness on {1,...,34}:** `1010001110100100011101101000111011`.
  The kernel enumerates start/step pairs and a proof relates these to the
  four-index AP definition. No SAT solver is trusted for the lower bound.
- **Trust:** Mathlib-free, no native evaluation; headline dependencies are
  restricted to `propext`, `Classical.choice`, and `Quot.sound`.
