# Busy Beaver runtimes

**`BB(2) = 6`, `BB(3) = 21` and `BB(4) = 107` are kernel-verified.** In each case
a machine achieves the stated runtime, and every halting machine with that many
states stops within the bound. All three claims are `lean-verified` in Lean
4.19.0 without Mathlib, by the Lean kernel alone (no `native_decide`). See
[Prior work and attribution](#prior-work-and-attribution): these are classical
values and a Lean `BB(4)` already existed, so this is an independent replication,
not a first.

**Hosted CI coverage:** BB(2), BB(3), all other Lean results, and the BB(4)
infrastructure are verified by GitHub-hosted CI. C4, BB(4) = 107, remains
**`lean-verified` offline**: its exhaustive leaf build and `bb4` axiom audit do
**not** run on hosted CI. The 601-module exhaustive build (including assembly)
takes about 20 hours cold, beyond the hosted 4-core / 16 GB runner's 6-hour
limit; the attempted hosted build timed out after only about 150 modules.
The full proof is verified offline on a large machine.

## Prior work and attribution

These Busy Beaver values are classical: `BB(2) = 6`, `BB(3) = 21` (Lin–Radó
1965) and `BB(4) = 107` (Brady 1983). The modern machine-checked reference is
**Coq-BB5** (bbchallenge collaboration, *Determination of the fifth Busy Beaver
value*, arXiv:2509.12337), which proves `BB(5)` and, along the way, `BB(2..4)`
in Rocq/Coq. A **Lean** formalization of `BB(4)` was shared by **Marcelo Fornet
in June 2026** (bbchallenge wiki, TMBR June 2026).

This project is therefore an **independent re-derivation, not a first**. What it
contributes is a second, separate Lean 4 development that (a) uses only the
kernel — no `native_decide` or other trusted compiled code — and (b) reproduces
Coq-BB5's four-state enumeration leaf-for-leaf (858,909 leaves). We have not
audited whether earlier Lean proofs are kernel-only, so we make no "first
kernel-only" claim. Independent replication is the point.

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
The full two-state theorem is `SchneewolfMath.BusyBeaver.bb2`:

```lean
(∃ M : Machine 2, HaltsIn M 6) ∧
  ∀ (M : Machine 2) (k : Nat), HaltsIn M k → k ≤ 6
```

Its proof enumerates all 20,736 transition tables. A six-step simulator handles
9,784 halters. A proved-sound abstract interpreter handles the other 10,952:
it tracks the state, the scanned cell, its two neighbors, and allowed symbols
in each infinite tail. A finite closed set of these abstract configurations is
a nonhalting certificate. The search uses 64 units of fuel; the checker
independently verifies inclusion of the blank start and closure under every
possible scanned symbol. Insufficient search fuel cannot create a false proof.
There are no unknown cases. The counts are reproduced independently by Python.

`Enumeration.lean` proves coverage of every `Machine 2`, with no symmetry
assumptions. `BB2.lean` closes the exhaustive Bool computation with
`decide +kernel`. The theorem uses only `propext` and `Quot.sound`.
The three-state upper bound is proved by `SchneewolfMath.BusyBeaver.bb3 : BB 3 21`,
which also depends only on `propext` and `Quot.sound`. The four-state upper
bound is proved by `SchneewolfMath.BusyBeaver.bb4 : BB 4 107` (axioms
`propext`, `Classical.choice`, `Quot.sound`): the slim TNF tree of 858,909
leaves (matching the Coq-BB5 release leaf-for-leaf) is covered by generic
reduction lemmas and `tnf4_coverage`, every leaf is discharged by the
kernel-checked halting / abstract / n-gram deciders, and the two REPWL
holdouts are proved nonhalting individually (`BB4Hard.m1_nonhalting`,
`BB4Hard.m2_nonhalting`). The build is split into memory-bounded modules
(≤ ~1.2 GB peak RSS each). This addresses memory use, but the full exhaustive
build exceeds GitHub-hosted CI's time limit.

The Python phase-3 survey now covers 56,927,744 unreduced four-state TNF leaves.
The reduced tree has 858,909 leaves, exactly matching the Coq-BB5 release.
Tuned Python deciders leave two unresolved REPWL cases; the maximum observed
halting time is 107. The survey itself remains computational evidence
(`tested`); the separate kernel proof of the complete upper bound is recorded
in [C4](claims/c4-bb4.md). See [C3](claims/c3-bb4-survey.md) and [NOTES](NOTES.md).
The two REPWL machines are individually proved nonhalting in Lean
(`BB4Hard.m1_nonhalting`, `BB4Hard.m2_nonhalting`, kernel-only) via explicit
bouncer invariants, both included in hosted CI.

The three-state representation has 16 actions per entry and **16^6 = 16,777,216**
total tables. `TNF.lean` proves complete coverage by branching at the first
undefined instruction, with no symmetry assumptions. Halting through defined
instructions transfers to every completion. Nonhalting of the completion that
fills missing entries with halts also transfers to every completion.

The final TNF pipeline has 106,276 leaves:

| Verdict | Leaves |
|---|---:|
| Complete table with no halting targets | 63,360 |
| Defined halt within 21 steps | 28,340 |
| Phase-1 abstract invariant | 12,944 |
| History-augmented 3-gram invariant | 1,632 |
| Unknown | 0 |

`NGram.lean` checks finite local tape languages carrying two visits of ghost
state/read-symbol history per cell and proves their projection to the trusted
bit tape. `BB3Certificates.lean` supplies untrusted certificate data, validated
inside the kernel computation. The Python generator is not a proof dependency.
Eight substantial first-transition branches are checked with `decide +kernel`
in `BB3/First*.lean`; `BB3.lean` assembles all sixteen first-transition cases
and combines the upper bound with the existing champion witness. See NOTES
for cold-build timings, the assembly fix, and complete verification evidence.

Run `./scripts/verify_lean.sh` for the **full offline kernel/axiom gate** and
`python3 problems/busy-beaver/scripts/verify.py` for the independent Python
cross-check. Add `--generate-certificates` to reproduce the BB3 data byte-for-byte.
The champion proofs use direct kernel reduction of the plain-tape simulator.
The library additionally supports explicit finite-tape traces through
`checkTrace_sound`. Python and compiled evaluation are not proof dependencies.

GitHub-hosted CI runs `./scripts/verify_lean.sh --ci`. The default library/root,
`SchneewolfMath` (`lake build`), includes BB(2), BB(3), `Reductions`,
`TNFReductions`, `SlimTNF` (`tnf4_coverage`), `BB4Check`, `BB4Hard` (both REPWL
proofs), `Champions`, and the remaining infrastructure. It excludes only the
exhaustive `BusyBeaver.BB4` assembly and its generated leaf modules.
`SchneewolfMathBB4` imports that CI root plus the exhaustive assembly;
`lake build SchneewolfMathBB4` builds the full target. The default verification
gate builds every source module and checks every headline, including `bb4`.

Both gate modes scan **all** Lean sources, including the unbuilt BB(4) leaves,
for forbidden proof shortcuts. The CI kernel audit uses
`scripts/axiom_headlines_ci.txt`, required to be exactly the full
`scripts/axiom_headlines.txt` minus `bb4`. This CI exclusion changes neither the
theorem nor its trusted definitions in `Defs.lean`.

Local full-gate receipt from the completed offline verification (Dec. 4, 2026):

```text
./scripts/verify_lean.sh
bb4 : BB 4 107
'SchneewolfMath.BusyBeaver.bb4' depends on axioms: [propext, Classical.choice, Quot.sound]
OK: lake build passed with zero sorry/admit and no custom or non-standard axioms.
```

After the full build, a scratch Lean file with `import SchneewolfMathBB4` and
`#print axioms SchneewolfMath.BusyBeaver.bb4`, run using `lake env lean`,
reproduces the theorem's axiom receipt. A suitably sized self-hosted runner can
run the full gate; the hosted push/PR workflow runs only `--ci`.

References:
- [bbchallenge](https://bbchallenge.org/): machine notation and runtime convention.
- [Determination of the fifth Busy Beaver value](https://arxiv.org/abs/2509.12337),
  the bbchallenge Collaboration et al., 2025 (revised 2026).
- [Coq-BB5](https://github.com/ccz181078/Coq-BB5): independent formal proofs,
  including the previously known two-, three-, and four-state values.
