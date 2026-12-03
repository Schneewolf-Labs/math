# Busy Beaver notebook

## 2026-12-03: initial kernel-only milestone

- Plain infinite-tape semantics count the last write/move/halt instruction.
- All three champion strings from the brief are correct: 6, 21, 107 steps.
- Full representation count is 20,736, without symmetry or halt normalization.
- Exact-time Bool simulator soundness, uniqueness of halting times, a finite
  write-log interpretation, locally checked trace certificates, invariant
  nonhalting and exact-cycle nonhalting have been proved.
- Elaboration initially expanded `HaltsFrom` while unifying theorem types,
  causing timeouts. A local `irreducible` attribute in Champions.lean prevents
  that elaborator expansion; direct kernel simulation then checks even the
  107-step champion in under a second. The semantics are unchanged.
- The gate rejects compiler-generated auxiliary axioms even when no theorem
  depends on them. A named blank-tape function avoids eta-expansion auxiliaries;
  the finite-tape interpretation and optional trace equality checker are
  `noncomputable` to suppress code generation, while remaining kernel-reducible.
- Python six-step enumeration finds 6,912 / 2,304 / 384 / 128 / 16 / 40
  machines halting at steps 1 / 2 / 3 / 4 / 5 / 6 respectively, with 10,952
  still running. This does not classify those survivors as nonhalting.
- The universal two-state upper bound and `bb2` are not yet present.
