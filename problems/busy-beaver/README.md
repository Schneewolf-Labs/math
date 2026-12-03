# Busy Beaver

**Problem.** BB(n) is the largest number of steps a halting 2-symbol, n-state Turing machine can take when started on the all-blank tape. Known values: BB(1) = 1, BB(2) = 6, BB(3) = 21, BB(4) = 107, BB(5) = 47,176,870 (bbchallenge, 2024; arXiv:2509.12337, proved in Coq: Coq-BB5).

**Phase 1 goal:** a kernel-only Lean proof of BB(2) = 6, plus a Turing-machine library that can be reused for BB(3).

## Conventions (as formalized in `SchneewolfMath/BusyBeaver/Defs.lean`)

- Symbols are `Bool` (0 = `false` = blank). Tape is `Int → Bool` and the head position is an `Int`.
- A machine with n states is `Machine n := Fin n → Bool → Trans n`. A transition `⟨write, dir, next⟩` has `next : Option (Fin n)`, and `none` is the halt state Z. So `1RZ` = `⟨true, .R, none⟩`.
- Start in state 0 (A) at position 0 on the blank tape.
- **The halting transition counts as a step.** `HaltsIn M k` means that after k − 1 ordinary steps, the k-th step takes a halting transition. This is bbchallenge's convention: `1RB1LB_1LA1RZ` halts in 6 steps, `1RB1RZ_1LB0RC_1LC1LA` in 21, and `1RB1LB_1LA0LC_1RZ1LD_1RD0RA` in 107. All three are checked in Lean (`champ2_halts`, `champ3_halts`, `champ4_halts`) and by `scripts/simulate.py`. The BB(3) champion string in the brief is correct.
- bbchallenge's undefined transition `---` cannot be represented. That is harmless for BB: reaching `---` halts exactly like reaching `1RZ`, after the same number of steps.

## Main theorem

```lean
theorem SchneewolfMath.BusyBeaver.bb2 :
    (∃ M : Machine 2, HaltsIn M 6) ∧ ∀ (M : Machine 2) (k : Nat), HaltsIn M k → k ≤ 6
```

See [claims/c1-bb2.md](claims/c1-bb2.md) and [NOTES.md](NOTES.md).

## References

- bbchallenge.org: conventions, champions, deciders.
- The bbchallenge Collaboration, "Determination of the fifth Busy Beaver value", arXiv:2509.12337.
- Coq-BB5: https://github.com/ccz181078/Coq-BB5
