# Odd composite = p + 2k² (Goldbach's other conjecture)

**Statement:** every odd composite n is p + 2k² with p prime, k ≥ 1.

**Status:** `refuted` (computational). Counterexamples: 5777 = 53·109, 5993 = 13·461
(the only ones ≤ 10^6). **Lean status: `lean-verified`** — `SchneewolfMath/GoldbachOther.lean`:
`SchneewolfMath.goldbach_other_counterexample_5777` and
`SchneewolfMath.goldbach_other_conjecture_false` (standard axioms only, no `native_decide`).

- Script: `scripts/verify.py [LIMIT]`
- Lean: `SchneewolfMath/GoldbachOther.lean`
- Notebook: `NOTES.md`
