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

### Remaining work at the end of phase 1 (superseded below)

Phase 1 is complete. The next target C2, the universal three-state upper bound,
is not formalized. The four-state universal upper bound is also not claimed.
The exact-runtime witnesses for both are kernel-checked.

## 2026-12-03: phase-2 first milestone

`TNF.lean` proves `checkTree_complete_coverage`: a successful finite branching
check with sound partial-machine leaves covers every total machine. Each total
machine follows the branch labelled by its actual instruction. Missing entries
and defined halting instructions are distinct; no symmetry is assumed. This is
a generic completeness milestone, not yet the three-state upper bound.

The first milestone was committed as `2d8b57b`. Its gate passed in 2.17 s, checking 2483 constants (24 modules).
The three-state representation has **16^6 = 16,777,216** total machines:
2 writes × 2 directions × 4 optional targets per entry. The phase-2 brief's
12^6 count used the two-state action count.

### Phase-2 method and independent cross-check

The TNF tree uses no symmetry reduction. It simulates a partial machine to its
first missing instruction and branches over all 16 actions, retaining all four
halting write/move combinations. There are at most six assignments on a path.
`checkTree_complete_coverage` handles arbitrary query selection: each total
machine follows its own action at every branch. A computed successful tree,
with sound leaves, therefore covers every total machine.

`partialHaltsWithin_sound` transfers a halt using only defined instructions to
all completions. `haltCompletion_neverHalts` proves the complementary transfer:
if filling missing entries with halts produces a nonhalting machine, every
completion is nonhalting. This implication is deliberately only for nonhalting.
A halt caused by a missing entry is a branch point, never a halting verdict.

The phase-1 abstraction leaves 1,632 partial tables unresolved; additional
search fuel does not help. Increasing its neighborhood to radius 2 resolves
1,256 of these, radius 3 a further 212, radius 4 a further 12, and radius 5 a
further 4, still leaving 148. These were exploratory Python computations, not
additional Lean proof dependencies.

`NGram.lean` instead checks finite closed sets of local configurations with
three symbols on each side of the head, plus two finite sets of farther-left
and farther-right 3-grams. Overlap checks describe every possible successor.
Each tape symbol carries its actual bit and two ghost state/read-symbol pairs.
Only the bit drives the original transition; a proved invariant projects the
annotated tape to `Defs.lean`'s unchanged `Int → Bool` tape. Every certificate
must include the blank configuration and blank 3-grams. This checker resolves
all 1,632 leaves. Certificates contain 9–84 local configurations.

The 1,632 certificate records in `BB3Certificates.lean` are untrusted data.
Balanced lookup only supplies a candidate; the leaf checker validates that
candidate against the actual partial machine's halt completion. Neither a
lookup-key collision nor an incorrect generator can establish a false verdict.
The Python script reproduces the data byte-for-byte with
`python3 problems/busy-beaver/scripts/verify.py --generate-certificates`.

Independent Python counts for the final pipeline (106,276 leaves, 7,085 internal branch nodes):

| Verdict | TNF leaves | Total machines represented |
|---|---:|---:|
| Complete table with no halting targets | 63,360 | 63,360 |
| Defined halt within 21 steps | 28,340 | 7,571,840 |
| Phase-1 abstract invariant | 12,944 | 9,109,184 |
| History-augmented 3-gram invariant | 1,632 | 32,832 |
| Unknown | 0 | 0 |
| Total | 106,276 | 16,777,216 |

Each leaf represents `16^(number of missing entries)` completions; the tree's
branches partition all total tables. There are 16 leaves halting at step 21.
The script prints the full distribution of exact halting times and checks
negative controls (an actual halter, incomplete closure, and missing initial
membership). The checker proof and TNF transfer lemmas passed an intermediate
gate in 3.02 s (2,718 constants); full exhaustive reduction is recorded below
in the completion record below.

Reference: [Determination of the fifth Busy Beaver value, §§3–4](https://arxiv.org/html/2509.12337v2#S3).
The enumeration and history-augmented n-gram technique follow the principles
there; the implementation and proof here are independent Lean developments.

### Completed proof, build behavior, and timings

`SchneewolfMath.BusyBeaver.bb3 : BB 3 21` is now proved, and C2 is
`lean-verified`. `Defs.lean` is unchanged against main. The theorem depends
only on `propext` and `Quot.sound`; `all3_checked` depends only on `propext`.
No phase-2 proof obligation or undecided leaf remains.

The final pipeline first checks `allLive3`: a complete table with no halting
targets cannot halt on any tape. This avoids expensive abstract exploration
for 63,360 leaves. Without this shortcut, those leaves were included in the
original 76,304 abstract-invariant verdicts; the final abstract count is
12,944. The tree, represented total tables, and halting-time distribution are
unchanged. `completion3_eq` proves that materializing the six completed table
entries before invariant checking preserves the machine. Generated certificate
definitions are noncomputable to avoid unused C code generation, while
remaining fully reducible by the kernel.

Eight substantial first-transition branches are checked separately in
`BB3/First*.lean`. The other eight first transitions halt immediately or drift
in the start state and are checked directly in `BB3.lean`. This split permits
parallel kernel checks and individual caching; it introduces no new trust.

Vera's cold run built all eight branch modules in **3:40.40 wall time**, with
**approximately 31 GB peak RSS** (GNU time reported 31,212,324 kB), under heavy
shared-machine load. That run then failed only in final theorem assembly:
in Lean 4.19, `Bool.and_eq_true` is an equality of propositions, so
`Bool.and_eq_true.mpr` is not a constant. Vera replaced those applications
with the small proved helper `and_true_of` and a nested application. The
branch proofs themselves had succeeded and were reused. The subsequent full
gate passed in **9.45 s**, checking **4,564 constants**. These cold timings
are for the branch-build run, not a successful end-to-end gate before the fix.

Interrupted session-owned checks returned exit **143**. This is process
termination, not a rejected mathematical proof. Long kernel checks must not
run inside an agent session that can end and terminate them: use an external
supervisor whose lifetime covers the entire build, retain durable logs, and
wait for its completion before judging the proof. The first milestone had
already been committed before these long computations.

The independent Python cross-check runs in under a second on the warm host,
rejects its negative controls, and reproduces all 1,632 certificate records
byte-for-byte. It counts 16 leaves halting at exactly step 21, with every
other halting leaf stopping earlier. The final finishing gate and actual
Lean inspection are recorded below.

Final cached gate (6.50 s wall time):

```text
==> Running lake build (36 modules)...
Build completed successfully.
==> Checking for sorry / admit...
==> Checking for custom axiom declarations (source scan)...
==> Checking axioms in the kernel environment...
checked 4564 constants from SchneewolfMath modules
OK: lake build passed with zero sorry/admit and no custom or non-standard axioms.
real 6.50
user 6.24
sys 0.15
```

Actual output for `#check @bb3` and the axiom inspections:

```text
bb3 : BB 3 21
'SchneewolfMath.BusyBeaver.bb3' depends on axioms: [propext, Quot.sound]
'SchneewolfMath.BusyBeaver.all3_checked' depends on axioms: [propext]
'SchneewolfMath.BusyBeaver.checkTree_complete_coverage' depends on axioms: [propext, Quot.sound]
'SchneewolfMath.BusyBeaver.haltCompletion_neverHalts' depends on axioms: [propext, Quot.sound]
'SchneewolfMath.BusyBeaver.checkNGram_neverHalts' depends on axioms: [propext, Quot.sound]
```
