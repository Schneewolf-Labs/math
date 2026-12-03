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
- This initial milestone was committed as `daf92d3` before extending the proof.

## 2026-12-03: complete two-state proof

`SchneewolfMath.BusyBeaver.bb2` proves the exact requested statement with no
additional hypotheses. All 20,736 tables are covered, with no symmetry
reduction and no normalization of halting writes or directions.

### Proof chain

1. `abstractStep_sound` relates one abstract step to the plain infinite-tape
   `step`. A mask is a pair of booleans indicating allowed 0 and 1 symbols.
   The abstract configuration records the control state and five masks: head,
   immediate left, immediate right, all farther left, and all farther right.
   A move shifts the local window and unions the discarded neighbor into its
   tail mask. The tail masks constrain every cell of their infinite half-lines.
2. `checkClosed_successor` checks every allowed scanned bit, requires a live
   target, and requires its abstract successor in the supplied finite set.
3. `checkClosed_neverHalts` lifts this closed set to a concrete invariant and
   uses `invariant_neverHalts` to exclude every exact halting time.
4. `checkNonhalting_sound` checks both the start's membership and closure of
   the certificate returned by a structurally recursive 64-fuel search.
   Search itself needs no correctness theorem: any output must pass those
   checks. An empty or incomplete certificate cannot establish nonhalting.
5. `haltsWithin_sound` produces an exact halting witness at most the fuel.
   `checkBound_sound` combines this with uniqueness of halting time or the
   nonhalting certificate to bound every possible halting time.
6. `actions2_complete` and `table2_complete` prove the nested enumeration
   includes every function `Fin 2 → Bool → Bool × Dir × Option (Fin 2)`.
7. `all2_checked : checkAll2 = true` is proved with `decide +kernel`.
   `checkAll2_sound` supplies the upper bound; `champion2_halts` the witness.

No standalone translated-cycler checker was needed. The abstract invariant
checker covers all nonhalters, including drifting and repeating behavior. The
reusable exact-cycle lemma remains in the library but is not needed by `bb2`.

### Reproduction and timings

Commands, from the repository root:

```sh
./scripts/verify_lean.sh
python3 problems/busy-beaver/scripts/verify.py
lake env lean problems/busy-beaver/scripts/inspect.lean
```

Measured wall times on this worktree (not performance guarantees):

- Initial build of the existing repository, before additions: 30.17 s.
- First build of Enumeration + BB2, including the exhaustive kernel check:
  **37.54 s** (34.50 s user, 2.90 s system).
- Direct recheck of all three champion proofs: **0.25 s**.
- Full gate with proof artifacts cached: **2.17 s**.
- Printed theorem/axiom inspection: **0.18 s**.

Gate output:

```text
==> Running lake build (23 modules)...
Build completed successfully.
==> Checking for sorry / admit...
==> Checking for custom axiom declarations (source scan)...
==> Checking axioms in the kernel environment...
checked 2446 constants from SchneewolfMath modules
OK: lake build passed with zero sorry/admit and no custom or non-standard axioms.
```

Actual Lean inspection:

```text
SchneewolfMath.BusyBeaver.bb2 : (∃ M, HaltsIn M 6) ∧ ∀ (M : Machine 2) (k : Nat), HaltsIn M k → k ≤ 6
'SchneewolfMath.BusyBeaver.bb2' depends on axioms: [propext, Quot.sound]
'SchneewolfMath.BusyBeaver.all2_checked' depends on axioms: [propext]
'SchneewolfMath.BusyBeaver.abstractStep_sound' depends on axioms: [propext, Quot.sound]
'SchneewolfMath.BusyBeaver.checkNonhalting_sound' depends on axioms: [propext, Quot.sound]
'SchneewolfMath.BusyBeaver.champion2_halts' depends on axioms: [propext]
'SchneewolfMath.BusyBeaver.champion3_halts' depends on axioms: [propext]
'SchneewolfMath.BusyBeaver.champion4_halts' depends on axioms: [propext]
```

Python independently reproduces complete coverage and rejects both an actual
halter offered to the invariant checker and an incomplete invariant set:

| Outcome | Machines |
|---|---:|
| Halts at 1 | 6,912 |
| Halts at 2 | 2,304 |
| Halts at 3 | 384 |
| Halts at 4 | 128 |
| Halts at 5 | 16 |
| Halts at 6 | 40 |
| Abstract invariant nonhalting | 10,952 |
| Unknown | 0 |
| Total | 20,736 |

The largest nonhalting certificate contains 18 abstract configurations. Sizes
and frequencies: 1:3456, 2:1152, 3:4176, 4:1432, 5:342, 6:66, 7:138, 8:90,
9:44, 10:8, 11:6, 12:6, 13:6, 14:18, 16:4, 17:6, 18:2.

### Remaining work

Phase 1 is complete. The next target C2, the universal three-state upper bound,
is not formalized. The four-state universal upper bound is also not claimed.
The exact-runtime witnesses for both are kernel-checked.

## 2026-12-03: phase-2 first milestone

`TNF.lean` proves `checkTree_complete_coverage`: a successful finite branching
check with sound partial-machine leaves covers every total machine. Each total
machine follows the branch labelled by its actual instruction. Missing entries
and defined halting instructions are distinct; no symmetry is assumed. This is
a generic completeness milestone, not yet the three-state upper bound.

The first milestone gate passed in 2.17 s, checking 2483 constants (24 modules).
The three-state representation has **16^6 = 16,777,216** total machines:
2 writes × 2 directions × 4 optional targets per entry. The phase-2 brief's
12^6 count used the two-state action count.
