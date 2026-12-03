# Busy Beaver runtimes

The target is `BB(2) = 6`: some two-state, two-symbol machine halts after
exactly six steps, and every such halting machine stops within six steps.
The next target is a kernel-only Lean proof of `BB(3) = 21`.

The trusted definitions are in `SchneewolfMath/BusyBeaver/Defs.lean`.
The tape is `Int → Bool`; initially it is all zero, with state 0 and head 0.
Each instruction writes a bit, moves left or right, and enters an optional
target state. Target `none` means halt **after that write and move**. This final
instruction counts as one step. There are no subsequent steps from a halted
configuration, so `HaltsIn M k` specifies an exact time, not a time bound.

This representation retains all four possible write/move combinations on
halting instructions: each two-state table entry has 12 possibilities and
there are **12^4 = 20,736 machines**. The often quoted 9^4 = 6,561 count
identifies those four halt instructions; we do not assume that normalization.

The library currently provides exact-time simulation soundness and uniqueness,
a finite write-log simulator with a proved interpretation in the trusted tape,
a locally checked trace-certificate format, general invariant and exact-cycle
nonhalting lemmas, and these kernel-checked witnesses:

| bbchallenge string | Steps | Lean theorem |
|---|---:|---|
| `1RB1LB_1LA1RZ` | 6 | `SchneewolfMath.BusyBeaver.champion2_halts` |
| `1RB1RZ_1LB0RC_1LC1LA` | 21 | `SchneewolfMath.BusyBeaver.champion3_halts` |
| `1RB1LB_1LA0LC_1RZ1LD_1RD0RA` | 107 | `SchneewolfMath.BusyBeaver.champion4_halts` |

The supplied three-state string is correct; no correction was needed.
Witnesses alone do not prove the upper bounds. See the claims and NOTES for
precise completion status.

Run `./scripts/verify_lean.sh` for the kernel/axiom gate and
`python3 problems/busy-beaver/scripts/verify.py` for the independent Python
cross-check. The champion proofs use direct kernel reduction of the plain-tape simulator.
The library additionally supports explicit finite-tape traces through
`checkTrace_sound`. Python and compiled evaluation are not proof dependencies.

References:
- [bbchallenge](https://bbchallenge.org/): machine notation and runtime convention.
- [Determination of the fifth Busy Beaver value](https://arxiv.org/abs/2509.12337),
  the bbchallenge Collaboration et al., 2025 (revised 2026).
- [Coq-BB5](https://github.com/ccz181078/Coq-BB5): independent formal proofs,
  including the previously known two-, three-, and four-state values.
