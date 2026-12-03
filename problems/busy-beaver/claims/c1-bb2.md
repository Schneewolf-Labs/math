# C1: BB(2) = 6

- **Status:** `lean-verified`
- **Statement.** Some 2-state, 2-symbol machine halts at step 6 (counting the halting step), and no 2-state machine halts at a later step.
- **Lean:** `SchneewolfMath/BusyBeaver/BB2.lean`
  ```lean
  theorem SchneewolfMath.BusyBeaver.bb2 :
      (∃ M : Machine 2, HaltsIn M 6) ∧ ∀ (M : Machine 2) (k : Nat), HaltsIn M k → k ≤ 6
  ```
  Here `Machine`, `HaltsIn`, `step`, `run` and `init` are the trusted definitions in `SchneewolfMath/BusyBeaver/Defs.lean`.
- **Proof outline.**
  1. Witness: `champ2` = `1RB1LB_1LA1RZ`, simulated by `simHalt` (`decide`) and `simHalt_sound`.
  2. Normalization: `step` ignores the write and move of a halting transition, so `HaltsIn (normM M) k ↔ HaltsIn M k`. Every normalized machine is `mk2 a0 a1 b0 b1` with each entry in a 9-element list (`normT_mem`, `normM_eq`). That gives 9⁴ = 6561 machines. No symmetry or TNF pruning is used.
  3. `checkAll2_true : checkAll2 = true := by decide +kernel`. For each of the 6561 machines, `decideBounded` either finds a halt at some k ≤ 6 (`simHalt`, sound by `simHalt_sound`, and halting times are unique by `HaltsIn.unique`) or checks a non-halting certificate (`certNonHalt`, sound by `certNonHalt_sound`).
- **Evidence (2026-12-03):**
  - `./scripts/verify_lean.sh` → `OK: lake build passed with zero sorry/admit and no custom or non-standard axioms.` (about 1.5 min end to end; nearly all of it is `checkAll2_true`).
  - `#print axioms bb2` → `[propext, Quot.sound]`.
  - Decider tally (Lean `#eval`, matches `scripts/simulate.py` exactly): halting at k = 1/2/3/4/5/6: 729/324/72/26/4/10 (1165 total); closed-set non-halting certificates: 5396; undecided: 0.
