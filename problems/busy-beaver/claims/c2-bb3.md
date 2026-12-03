# C2: BB(3) = 21, kernel-only Lean proof

**Status:** `lean-verified`.
**Dependencies:** unchanged trusted definitions in `BusyBeaver/Defs.lean`, TNF
coverage and completion transfer, sound nonhalting invariant checkers, and
exhaustive kernel reduction of every first-transition branch.

The theorem is `SchneewolfMath.BusyBeaver.bb3 : BB 3 21`, in
`SchneewolfMath/BusyBeaver/BB3.lean`. This is exactly the requested statement:

```lean
(∃ M : Machine 3, HaltsIn M 21) ∧
  ∀ (M : Machine 3) (k : Nat), HaltsIn M k → k ≤ 21
```

The existing `champion3_halts : HaltsIn champion3 21` supplies the witness.
The upper bound covers every `Machine 3`, retaining all four halting write/move
choices. The tree has 106,276 leaves representing all 16,777,216 total tables,
with no symmetry assumptions and no unresolved leaves. Every exhaustive
computation and supplied certificate is checked using `decide +kernel`.

```text
bb3 : BB 3 21
'SchneewolfMath.BusyBeaver.bb3' depends on axioms: [propext, Quot.sound]
checked 4564 constants from SchneewolfMath modules
OK: lake build passed with zero sorry/admit and no custom or non-standard axioms.
```

Python independently checks the leaf counts and exact halting times, including
16 leaves halting at step 21, and reproduces the certificate data byte-for-byte.
See [NOTES](../NOTES.md) for the proof design, counts by verdict, and timings.
