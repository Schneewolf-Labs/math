# C4: W(3,3) = 27

- **Status:** `lean-verified`, Mathlib-free and kernel-only. This is a known value.
- **Lean:** `SchneewolfMath.Sat.vdw3_3 : W3_3 = 27`.
- **Upper bound:** `encodeVdW3_3_model` and `encodeVdW3_3_sound` connect proper
  three-colorings with the CNF. `w33_cnf_eq` verifies the exact external input;
  `w33_27_unsat` and `vdw3_3_upper` establish the forcing statement at 27.
  There are 81 variables and 534 clauses, with no symmetry-breaking assumptions.
- **Certificate:** 821,461 bytes, 7,634 pure-RUP additions and 1,646 deletion
  records. The monolithic attempt was stopped at 28 GiB after 644.54 s.
  The proved `checkRupChunk_sound` composes 132 kernel-checked prefixes and
  exact deletion checkpoints into `w33Chunks_unsat`, with 2.29 GiB maximum
  RSS per checking module. No RAT is used.
- **Lower bound:** `vdw3_3_lower` checks the 26-position witness
  `[3,2,3,2,2,3,3,1,2,2,1,2,1,3,3,1,1,3,3,1,2,1,2,2,1,2]`.
  Its type `Fin 26 → Fin 3` certifies proper colors. The proof enumerates
  start/step pairs and relates them to all increasing equally spaced triples.
- **Minimality:** `forcesMonoAP3_mono`, `vdw3_3_least`, `W3_3_spec`, and
  `vdw3_3_ge` establish the independent least-number specification, including
  existence and the lower bound 27. The definition of W3_3 contains no value
  or certificate.
- **Audit:** the upper bound and final assembly are offline-only, with full
  headline coverage. Hosted CI checks the encoding, generic checker soundness,
  witness, monotonicity, and source policy over every file. Standard axioms only:
  `propext`, `Classical.choice`, and `Quot.sound`. See [NOTES](../NOTES.md).
