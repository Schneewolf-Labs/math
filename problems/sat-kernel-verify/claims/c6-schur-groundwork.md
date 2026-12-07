# C6: Schur four-color encoding and 44-point lower witness

- **Status:** `lean-verified` groundwork, hosted CI. **No S(4)=44 theorem or
  45-point UNSAT proof is claimed.** No Schur cube run was attempted.
- **Encoding:** `encodeSchur_model` and `encodeSchur_sound` connect arbitrary
  four-colorings of 1..n with `encodeSchur n`. Variable `(i-1)*4+c` represents
  position i and color c, both one-based. Occupancy clauses come first, followed
  by four negative clauses per sum a+b=c, with 1 ≤ a ≤ b and c ≤ n. A repeated
  summand gives two literals. There are no symmetry cuts or at-most-one clauses.
- **Input ready:** `schur45_cnf_eq` kernel-checks exact agreement with the
  external 180-variable, 2,069-clause input. `schur4_upper_of_unsat` is only the
  conditional implication from UNSAT at 45 to a monochromatic sum in every
  four-coloring; its UNSAT premise remains unproved.
- **Lower bound:** `schur4_lower` directly proves that `schurColoring44` has no
  monochromatic sum, including equal summands. `schur44_model` supplies a model
  of the 176-variable, 1,980-clause input; `schur44_not_forcing` states that 44
  does not force a monochromatic sum. The coloring is kernel-checked over all
  ordered pairs; its discovery by CaDiCaL is outside the trust boundary.
- **Audit:** all seven headlines are in both lists. No Mathlib, nonstandard
  axioms, or native proof evaluation. See [NOTES](../NOTES.md) for costs and gates.
