# C1: BB(2) = 6

**Status:** `lean-verified`.
**Dependencies:** trusted definitions in `BusyBeaver/Defs.lean`, simulation
soundness, abstract invariant soundness, and complete enumeration of all
12^4 two-state transition tables.

The theorem is `SchneewolfMath.BusyBeaver.bb2` in
`SchneewolfMath/BusyBeaver/BB2.lean`:

```lean
theorem bb2 : (∃ M : Machine 2, HaltsIn M 6) ∧
  ∀ (M : Machine 2) (k : Nat), HaltsIn M k → k ≤ 6
```

Evidence (Lean 4.19.0, no Mathlib):

```text
SchneewolfMath.BusyBeaver.bb2 : (∃ M, HaltsIn M 6) ∧ ∀ (M : Machine 2) (k : Nat), HaltsIn M k → k ≤ 6
'SchneewolfMath.BusyBeaver.bb2' depends on axioms: [propext, Quot.sound]
checked 2446 constants from SchneewolfMath modules
OK: lake build passed with zero sorry/admit and no custom or non-standard axioms.
```

The kernel computation covers 20,736 tables without pruning. Python independently
counts 9,784 halters and 10,952 abstract-invariant nonhalters, with zero unknowns.
See NOTES for timings and the proof dependency chain.
