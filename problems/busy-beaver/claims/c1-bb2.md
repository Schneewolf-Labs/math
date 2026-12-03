# C1: BB(2) = 6

**Status:** `conjectured` (full Lean upper-bound proof still pending).
**Dependencies:** trusted definitions in `BusyBeaver/Defs.lean`.

Target:
```lean
theorem bb2 : (∃ M : Machine 2, HaltsIn M 6) ∧
  ∀ (M : Machine 2) (k : Nat), HaltsIn M k → k ≤ 6
```

The lower bound is `lean-verified` by
`SchneewolfMath.BusyBeaver.champion2_halts`. The universal upper bound is not
yet claimed, and the theorem `bb2` is deliberately absent until complete.
The Python exhaustive six-step simulation is evidence only, not a proof that
machines surviving six steps never halt.
