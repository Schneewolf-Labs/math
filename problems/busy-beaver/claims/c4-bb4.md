# C4: BB(4) = 107, kernel-only Lean proof

**Status:** `lean-verified`.
**CI caveat:** the full exhaustive proof is verified offline on a large machine,
not by GitHub-hosted CI. Hosted CI checks the BB(4) infrastructure and scans all
sources, but excludes the exhaustive leaf build and the `bb4` axiom audit.
**Prior work:** this value is classical (Brady 1983), and a Lean `BB(4)`
formalization was shared by Marcelo Fornet in June 2026; Coq-BB5 covers it in
Rocq. This is an **independent, kernel-only replication**, not a first. See the
problem [README](../README.md#prior-work-and-attribution).

**Dependencies:** unchanged trusted definitions in `BusyBeaver/Defs.lean`;
generic reduction lemmas (`Reductions.lean`, `TNFReductions.lean`: canonical
halting action, all-live-never-halts, reflection, evolving-renaming) and slim
TNF coverage (`SlimTNF.lean`, `tnf4_coverage`); sound kernel-checked deciders
(halting simulation, abstract closed-set invariant, history n-gram); and the
two REPWL holdouts proved nonhalting individually (`BB4Hard.m1_nonhalting`,
`BB4Hard.m2_nonhalting`).

The theorem is `SchneewolfMath.BusyBeaver.bb4 : BB 4 107`, in
`SchneewolfMath/BusyBeaver/BB4.lean`:

```lean
(∃ M : Machine 4, HaltsIn M 107) ∧
  ∀ (M : Machine 4) (k : Nat), HaltsIn M k → k ≤ 107
```

`champion4_halts : HaltsIn champion4 107` supplies the witness. The upper
bound covers every `Machine 4` via `tnf4_coverage`: the slim TNF tree has
**858,909 leaves, matching the Coq-BB5 release leaf-for-leaf**, and every leaf
is discharged by a kernel-checked decider (no unresolved leaves). Leaf
certificates are packed (flat `Nat` lists + a proved-correct decoder) and the
per-leaf checks are split into memory-bounded modules (601 BB4 modules including
assembly, ≤ ~1.2 GB peak RSS each). The roughly 20-hour cold build exceeds the
hosted runner's 6-hour time limit. Every exhaustive
computation and certificate is checked with `decide +kernel`; no `native_decide`.

Offline full-gate receipt (Dec. 4, 2026), using `./scripts/verify_lean.sh`:

```text
bb4 : BB 4 107
'SchneewolfMath.BusyBeaver.bb4' depends on axioms: [propext, Classical.choice, Quot.sound]
OK: lake build passed with zero sorry/admit and no custom or non-standard axioms.
```

`Classical.choice` enters through the reduction lemmas (e.g. the renaming and
reflection bijections); it is one of Lean's three standard axioms. Python
independently reproduces the 858,909-leaf enumeration and the max halting time
107. See [NOTES](../NOTES.md) for the TNF design, the memory-bounding strategy,
and timings.
