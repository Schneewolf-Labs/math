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


## 2026-12-03: CI memory bound

The BB3 proof now has 128 generated `(first action, second action)` modules.
Twenty-four larger second-action branches use 16 separate third-action
**theorem declarations within the same module**. Each declaration gets a
fresh kernel reduction cache; this bounds module RSS without adding hundreds
of tiny files. The eight `FirstNN` modules only assemble the results.

`checkTree3_of_children` proves that the conjunction of all 16 child checks
implies the parent check. If there is no next query, a child must pass the
original leaf check. `checkFirst3_of_second` and `checkSecond3_of_third` apply
this lemma at the two split depths. `checkAll3`, `checkAll3_sound`, certificate
checking, and the final `theorem bb3 : BB 3 21` are unchanged. `Defs.lean` and
all certificate data are byte-for-byte unchanged from `12ff467`.

### Diagnosis and scope

A second-action split alone was insufficient: the largest direct cold check,
`First15Second10`, used **7,991,752 KiB**. An experiment naming every subtree
in the balanced certificate database still used **7,997,792 KiB**, so that
change was discarded. With third-action proofs in separate declarations,
the same module used **2,292,920 KiB** in the diagnostic run. These results
point to the size of each kernel reduction, rather than duplication of the
certificate lookup tree, as the useful optimization target. Every computational
leaf still uses `decide +kernel`; theorem assembly does not re-run those leaves.

Profiling the whole repository also found two pre-existing checks above the
stricter budget: `BusyBeaver.BB2` at **6,426,476 KiB** and
`MatMulSchemes.Scheme4x4x4R47F2` at **4,984,284 KiB**. BB2 now checks each first
action in a separate declaration, and the large matrix scheme checks each
outer Brent-equation index separately. Their data, checker definitions,
soundness theorems, and final theorem statements are unchanged. The matrix
scheme's existing generator reproduces its new proof layout.

`scripts/build_lean.py` schedules at most four module builds, waiting for
imports to finish before starting an importer. Each invocation builds the
explicit `+Module` target with one Lean worker. `verify_lean.sh` uses this
scheduler before its final library build and existing source/axiom gates.
This bounds compiler-process concurrency independently of the host's CPU count.
Scheduler tests check the four-worker cap, import ordering, and failure handling.

### Reproduction

```sh
python3 problems/busy-beaver/scripts/generate_bb3_checks.py --check
python3 problems/busy-beaver/scripts/verify.py --generate-certificates
python3 problems/matmul-small-rank/scripts/to_lean.py \
  problems/matmul-small-rank/runs/4x4x4_r47_f2.json --no-import
python3 scripts/test_build_lean.py
```

For a full cold profile, create a shell script containing the following,
then launch it with `setsid nohup bash SCRIPT > LOG 2>&1 < /dev/null &` and
poll the log in short calls. The output directory must not already exist.

```sh
export PATH="$HOME/.elan/bin:$PATH"
run() {
  lake clean &&
  python3 problems/busy-beaver/scripts/measure_lean.py /tmp/bb3-profile &&
  ./scripts/verify_lean.sh &&
  lake env lean problems/busy-beaver/scripts/inspect.lean
}
run
echo rc=$?
```

The profiler runs `/usr/bin/time -v lake build +MODULE` once per module,
after its imports have been built. It records each command's RSS, wall time,
and exit status, including all generated leaves and assembly modules, in
`results.json` and individual `.time`/`.log` files. Its default RSS ceiling is
3300 MiB (3.4603 decimal GB). This is a cold Lean-artifact build; the operating
system's file/page cache is not flushed. Measurements use four concurrent
workers on the shared AMD Ryzen 9 7900 host with Lean 4.19.0.

### Final cold measurements

All **164 modules** passed. Total cold build wall time with four
workers: **335.81 s** (5 min 35.81 s).

Maximum: **3,306,248 KiB = 3228.76 MiB =
3.3856 decimal GB**, in `SchneewolfMath.BusyBeaver.BB3.First06Second11`.
Every module is below 3.5 GB, including BB2, certificate data, matrix schemes,
and final theorem assembly. Four times the maximum is
13.54 GB, leaving room for the Lake processes and runner services.

Peak RSS below is GNU time's KiB value (1024 bytes). In the first table,
row `SS` and column `FF` identify the complete module
`SchneewolfMath.BusyBeaver.BB3.FirstFFSecondSS`. All 128 modules are listed.

| Second | First02 | First03 | First06 | First07 | First10 | First11 | First14 | First15 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 00 | 270,304 | 273,336 | 273,772 | 274,628 | 273,880 | 273,916 | 274,048 | 273,304 |
| 01 | 275,064 | 280,732 | 277,808 | 277,924 | 281,752 | 281,896 | 2,523,864 | 2,511,180 |
| 02 | 274,780 | 847,436 | 279,964 | 1,210,908 | 280,880 | 2,470,660 | 1,915,764 | 1,849,832 |
| 03 | 843,036 | 279,836 | 1,214,460 | 280,204 | 2,481,132 | 281,220 | 1,839,776 | 1,906,384 |
| 04 | 265,844 | 274,516 | 273,668 | 273,824 | 274,024 | 274,364 | 274,100 | 273,632 |
| 05 | 277,040 | 277,528 | 280,748 | 279,736 | 2,521,232 | 2,508,584 | 281,964 | 281,840 |
| 06 | 271,680 | 1,207,408 | 280,240 | 852,844 | 1,927,916 | 1,724,092 | 280,368 | 2,480,396 |
| 07 | 1,204,640 | 279,924 | 855,324 | 280,208 | 1,731,220 | 1,918,476 | 2,490,840 | 280,612 |
| 08 | 266,832 | 274,396 | 274,312 | 274,276 | 273,848 | 273,924 | 273,996 | 273,876 |
| 09 | 282,208 | 282,372 | 2,579,212 | 2,552,552 | 281,196 | 281,412 | 1,932,220 | 1,816,808 |
| 10 | 281,608 | 1,829,264 | 281,636 | 3,302,604 | 280,784 | 1,637,284 | 1,548,796 | 2,341,212 |
| 11 | 1,810,996 | 281,948 | 3,306,248 | 281,620 | 1,616,428 | 280,996 | 2,362,296 | 1,534,652 |
| 12 | 274,372 | 274,172 | 274,088 | 274,188 | 274,196 | 273,980 | 273,552 | 273,620 |
| 13 | 2,560,440 | 2,533,848 | 282,740 | 282,652 | 1,979,988 | 1,906,716 | 281,580 | 281,812 |
| 14 | 282,080 | 3,281,396 | 281,796 | 1,871,932 | 1,627,848 | 2,476,380 | 281,768 | 1,748,580 |
| 15 | 3,285,248 | 281,884 | 1,961,560 | 281,156 | 2,417,312 | 1,610,360 | 1,696,948 | 281,356 |

Every remaining module follows. Names are relative to `SchneewolfMath`
except the root module itself; these include all eight first-action assemblies.

| Module | Peak RSS (KiB) | Wall time (s) |
|---|---:|---:|
| `SchneewolfMath` | 269,868 | 0.23 |
| `Basic` | 259,536 | 0.13 |
| `BusyBeaver.Abstract` | 300,800 | 0.43 |
| `BusyBeaver.BB2` | 1,983,100 | 33.15 |
| `BusyBeaver.BB3` | 309,152 | 0.44 |
| `BusyBeaver.BB3.First02` | 273,428 | 0.23 |
| `BusyBeaver.BB3.First03` | 272,472 | 0.23 |
| `BusyBeaver.BB3.First06` | 273,296 | 0.23 |
| `BusyBeaver.BB3.First07` | 273,480 | 0.23 |
| `BusyBeaver.BB3.First10` | 273,076 | 0.23 |
| `BusyBeaver.BB3.First11` | 272,652 | 0.23 |
| `BusyBeaver.BB3.First14` | 273,124 | 0.23 |
| `BusyBeaver.BB3.First15` | 272,328 | 0.23 |
| `BusyBeaver.BB3Certificates` | 2,336,604 | 75.48 |
| `BusyBeaver.BB3Check` | 310,596 | 0.63 |
| `BusyBeaver.Champions` | 286,960 | 0.33 |
| `BusyBeaver.Decider` | 281,188 | 0.23 |
| `BusyBeaver.Defs` | 273,632 | 0.23 |
| `BusyBeaver.Enumeration` | 286,116 | 0.43 |
| `BusyBeaver.FiniteTape` | 278,268 | 0.22 |
| `BusyBeaver.NGram` | 312,152 | 0.73 |
| `BusyBeaver.Nonhalting` | 278,160 | 0.23 |
| `BusyBeaver.Simulation` | 276,992 | 0.23 |
| `BusyBeaver.TNF` | 289,860 | 0.23 |
| `GoldbachOther` | 373,060 | 1.03 |
| `MatMul` | 386,316 | 0.73 |
| `MatMulSchemes.Scheme2x2x2R7Int` | 289,432 | 0.33 |
| `MatMulSchemes.Scheme2x2x3R11Int` | 325,852 | 0.43 |
| `MatMulSchemes.Scheme2x3x3R15Int` | 416,252 | 0.93 |
| `MatMulSchemes.Scheme2x3x4R20Int` | 585,448 | 1.93 |
| `MatMulSchemes.Scheme3x3x3R23F2` | 725,392 | 2.63 |
| `MatMulSchemes.Scheme3x3x3R23Int` | 711,168 | 2.53 |
| `MatMulSchemes.Scheme3x3x4R29Int` | 1,216,940 | 5.53 |
| `MatMulSchemes.Scheme4x4x4R47F2` | 1,840,440 | 25.94 |
| `Sqrt2` | 289,144 | 0.33 |
| `SumOdds` | 275,880 | 0.23 |

### Final verification

`./scripts/verify_lean.sh` passed in **43.65 s** after the cold build, with
**915,340 KiB** peak RSS for the complete gate. It checked **5,611 constants**
and found no placeholders, custom axioms, or non-standard axiom dependencies.
Cold build plus the subsequent gate took **379.46 s** (6 min 19.46 s), excluding
the final print-only inspection. The detached wrapper ended with `rc=0`.

Actual Lean output:

```text
bb3 : BB 3 21
'SchneewolfMath.BusyBeaver.bb3' depends on axioms: [propext, Quot.sound]
'SchneewolfMath.BusyBeaver.all3_checked' depends on axioms: [propext, Quot.sound]
```

The split assembly now also uses `Quot.sound` (through the proved assembly
lemmas); the final `bb3` axiom set is unchanged. No native computation axiom
is used. The Python cross-check again reproduced the certificate file
byte-for-byte, covered all 16,777,216 tables, and rejected its negative controls.
The generated BB3 modules passed `--check`, and both scheduler tests passed.

## 2026-12-03: phase 3a, unreduced four-state Python survey

The detached run `/tmp/bb4-survey.log` completed with `rc=0`. This is a
computational survey, not a Lean upper-bound proof. `bb4_survey.json` records
all counters and the full halting-time histogram; `bb4_undecided.txt` contains
all 8,472 baseline undecided partial tables (237,216 bytes).

The tree instantiates the exact `BB3Check.partialBound3` pruning order at four
states, bound 107 and depth 8: all-live complete table, defined halt, first
undefined instruction, radius-1 abstract invariant with exactly 64 queue pops,
then history-2 3-gram invariant with a 10,000-local search limit. All 20 actions
are retained; no state-renaming or reflection quotient is used. The checker
accepts only independently checked closed sets. Missing entries are filled
with halts only for nonhalting checks, never to assert a defined halt.

| Baseline verdict | Leaves | Total tables represented |
|---|---:|---:|
| All-live complete table | 37,633,152 | 37,633,152 |
| Defined halt | 11,984,788 | 11,140,566,368 |
| Abstract invariant | 5,216,872 | 14,233,780,160 |
| History-2 3-gram invariant | 2,084,460 | 187,759,680 |
| Unknown | 8,472 | 260,640 |
| Total | 56,927,744 | 25,600,000,000 = 20^8 |

There are 2,996,197 branch nodes; `leaves = 1 + 19 * branches`. The maximum
observed halting time is 107, with 48 leaves at that time. The supplied champion
`1RB1LB_1LA0LC_1RZ1LD_1RD0RA` runs for exactly 107 counted transitions.
The unresolved machines prevent this survey from establishing the universal
upper bound; no timeout is treated as a nonhalting proof.

Four workers took **419.727 s wall time**. Summed worker times were 341.829 s
for enumeration/simulation/overhead, 106.744 s for abstract search/check,
79.063 s for n-gram search, 37.710 s for n-gram checking, and 1,081.947 s for
the comparison cycler. The recorded comparison used exact/full-tape translated
recurrence, resolving 108 + 168 of the 8,472 unknown leaves. During that run,
the script was extended with guarded one-sided translated recurrence, separate
simulation timing, and optional extension experiments; these additions are
**not** measurements in the saved phase-3a JSON. Its source signature identifies
the initial running version. The baseline tree and invariant rules did not
change. Phase 3b will measure the updated comparison and tuning separately.

`python3 problems/busy-beaver/scripts/bb4_survey.py --selftest` reproduces the
BB2 exhaustive verdicts and BB3's 106,276 leaves, checks certificate negative
controls, compares the indexed n-gram producer with `verify.py`, and checks
the 107-step champion (about 1.4 s on this host). No Lean files were changed.

The counts are deliberately different from standard reduced TNF enumerations.
[Brady (1983)](https://doi.org/10.2307/2007539) established the
historical four-state result using additional analysis of growing tape patterns.
The [Coq-BB5 BB4 proof](https://github.com/ccz181078/Coq-BB5/tree/main/CoqBB5/BB4)
and its [released enumeration](https://docs.bbchallenge.org/CoqBB5_release_v1.0.0/BB4_verified_enumeration.csv)
provide a modern independently formalized comparison, including loop, n-gram,
LRU-history, and repeated-word-list deciders. Neither source is used as a
Python nonhalting verdict here. C3 records only the measured survey result.

## 2026-12-03: phase 3b, reduced TNF and n-gram tuning (Python only)

Phase 3a was committed first as `3eba303`. The new `scripts/bb4_tnf2.py`
implements the reductions below, retaining the unreduced survey and its data.
The final detached run `/tmp/bb4-tnf2.log` ended with `rc=0` and used four
workers. The report is `bb4_tnf2.json`; the baseline and final unresolved lists
are `bb4_tnf2_undecided.txt` and `bb4_tnf2_remaining.txt`.

### Tree and future Lean obligations

The reduced tree has **858,909 leaves**, **249,693 internal branch nodes**,
and **1,108,601 edges**. Exactly 196,006 queries have only one undefined entry
remaining. The maximum halting time is still **107**, attained by exactly one
canonical leaf, the supplied champion. The full histogram is in the JSON.

The reductions are implemented in Python and tested; none is asserted here as
a newly proved Lean theorem. A Lean port needs these precise facts:

1. **Canonical halting action.** If two machines have halting targets in
   exactly the same entries and agree on every live instruction, their
   `HaltsIn` propositions agree for every exact runtime `k`. Replace any
   `(w, d, none)` with `(true, R, none)` (`1RZ`). The last instruction still
   counts as one step. This preserves halting times, not the final tape or head.
2. **Last undefined must halt.** A total machine whose every instruction has
   a live target cannot halt, from any live configuration. Every defined
   instruction on an expanding path is live: assigning a halt at the queried
   instruction immediately terminates that path. Consequently, when only one
   entry remains undefined, its 16 live alternatives are all-live total tables
   and can be discharged together; only the canonical halt child is enumerated.
   The existing `allLive3_neverHalts` gives the three-state instance; the port
   needs a generic version and its use in the tree coverage proof.
3. **State introduction order.** Bijective state renaming fixing state A
   preserves exact blank-start runtime. A visited-state renaming can be
   extended whenever a new target is first reached, and eventually extended
   to a permutation of all states. Thus, with `k` introduced states, live
   targets need only be `0 .. k-1`, plus the next new state `k` if available.
   A coverage proof must justify this evolving renaming, not merely the
   fixed-permutation simulation lemma.
4. **Reflection.** Reversing every move direction, negating the head, and
   mapping tape position `p` to `-p` preserves exact runtime and the blank
   initial tape. Therefore only rightward first moves are needed. Both initial
   write bits are retained: there is no additional `1RB`-only reduction.

Halting leaves contain an explicit `1RZ` in this implementation. For comparison
with Coq-BB5, that entry is mapped back to `---`, which Coq uses for an attempted
halting instruction. The two files have **exactly the same 858,909 machine
identities**, with no duplicate local identities, no missing/extra rows, and
no disagreement about which rows halt. The previously quoted 858,908 was one
short: 249,693 halters + 609,216 nonhalters = 858,909. The original/slim leaf
ratio is about 66.28. Unlike phase 3a, these are symmetry representatives; no
claim that their naive completion weights sum to `20^8` is made.

The comparison CSV's SHA-256 is
`c517de277a3f0c8c95ffefa510caf834d8f53763e59623813f98c2b64c6df621`.
It is the [Coq-BB5 v1.0.0 release data](https://docs.bbchallenge.org/CoqBB5_release_v1.0.0/BB4_verified_enumeration.csv).
CSV statuses never enter a local decider or turn an unknown into a verdict.

### Baseline and tuning results

The old Lean-only order, independently measured on the slim tree, gives
249,693 halts, 434,805 abstract invariants, 173,705 history-2 3-gram invariants,
and **706 unknowns**. Adding the Python cycle checker first gives the baseline
below. The cycle checker compares exact full configurations and guarded
one-sided translations: any tape omitted from the comparison lies behind a
boundary the candidate period never crosses. It never assumes recurrence
from a finite tape window. It is a Python extension, not an existing Lean
translated-cycle checker.

| Verdict, with cycles first | Before tuning | After tuning |
|---|---:|---:|
| Defined halt | 249,693 | 249,693 |
| Exact/translated cycles | 588,510 | 588,520 |
| Abstract invariant | 11,851 | 11,851 |
| N-gram invariant, including tuned histories | 8,623 | 8,843 |
| Unknown | 232 | 2 |
| Total | 858,909 | 858,909 |

The 107-step cycle count splits as 87,754 exact cycles and 500,756 translated
cycles. Coq's `LOOP1` classifies 588,373 nonhalters at its 107-step parameter;
the loop algorithms and pipeline order differ, so decider subtotals need not
match despite the identical tree and halting partition.

Every tuning stage is applied only to survivors of preceding stages. These
are **incremental**, not independent, closure counts. The first number in an
`h` label is visits stored per cell; `w` is the n-gram width on each side.
The cap is the number of local configurations, not a simulation step limit.

| Tuning stage | Additional leaves closed | Remaining |
|---|---:|---:|
| Baseline | — | 232 |
| Exact/translated cycle bound 10,000 | 10 | 222 |
| Abstract fuel 4,096, radii 1, 2, 4, 8 | 0 | 222 |
| h2/w3, cap 50,000 | 0 | 222 |
| h2/w4, cap 50,000 | 56 | 166 |
| h4/w2, cap 20,000 | 127 | 39 |
| h4/w3, cap 20,000 | 9 | 30 |
| h6/w2, cap 20,000 | 9 | 21 |
| h6/w3, cap 20,000 | 4 | 17 |
| h8/w2, cap 20,000 | 7 | 10 |
| h8/w3, cap 20,000 | 0 | 10 |
| LRU/w2, cap 10,000 | 8 | 2 |
| h10/w4, h2/w6, LRU/w3, cap 50,000 each | 0 | 2 |

All 232 baseline survivors were also simulated through 100,000 steps without
a halt or a new undefined-transition query. A late query would produce a real
halter by filling that entry with a halt and is treated as a fatal error.
Long simulation itself closes zero leaves. Both residual machines fail every
attempted n-gram setting by reaching an *abstract* halting configuration,
not by exhausting the search cap. Raising only that cap cannot fix those
particular settings; this does not rule out all possible n-gram parameters.

Fixed histories and LRU follow [the BB5 paper, §4.4.2 and Appendix D.1](https://arxiv.org/html/2509.12337v2#S4.SS4.SSS2)
(the decider section is §4 in this revision). LRU stores distinct state/read
pairs ordered by their most recent visit. Its alphabet remains finite, with
at most eight pairs per cell. Only the current bit drives the underlying
machine. Every produced n-gram closed set is independently checked, including
initial membership and all required overlaps. Longer histories, arbitrary
widths, and LRU still require corresponding generalizations and soundness
proofs on the Lean side.

### The two remaining machines

```text
1RB0RB_1LC1RB_---0LD_1RA1LD
1RB1LA_1LA0RC_1LD1RC_---0LA
```

These are **exactly** the two `REPWL_params_4_3_320_10000` rows in the released
Coq-BB5 CSV. [Figure 11 of the BB5 paper](https://arxiv.org/html/2509.12337v2#S4.F11)
identifies the same pair and gives RepWL graph sizes 3,076 and 3,130,
respectively, with block length 4 and repeat threshold 3. Thus the remaining
method to investigate is repeated-word-list invariants (or a specialized
proof of these two machines), rather than further increasing the existing
abstract search fuel. This task does not implement or claim a local RepWL proof.

Finite traces suggest nested growing sweeps/bouncers, with long runs of ones
and moving zero separators. This is observational characterization, not an
inductive nonhalting argument. For the first machine, at steps 1,000 / 10,000 /
100,000 the visited intervals are `[-11,11]` / `[-24,24]` / `[-53,53]` and
contain respectively `1^3 0 1^15 0 1^3`, `1^10 0 1^26 0 1^11`, and
`1^4 0 1^97 0 1^4`. For the second, the corresponding intervals are `[-10,11]` /
`[-24,25]` / `[-52,53]`, containing `1^9 0 1^3 0 1^8`,
`1^2 0 1^44 0 1^2`, and `1^21 0 1^62 0 1^21`.
The JSON also records states, head positions, turn counts and initial extremum
records. Both make thousands of reversals by step 100,000; they are not simple
drifters. No binary-counter classification is claimed from these samples.

### Verification, timing, and reproduction

`python3 problems/busy-beaver/scripts/bb4_tnf2.py --selftest` passes in a few
seconds. In addition to all survey self-tests, it compares the reduced BB2
and BB3 trees *as sets* with an independently computed quotient of the
unreduced trees: 61 and 5,417 leaves, respectively. It tests canonical halts
on all 20,736 two-state total machines, verifies ghost-history encodings
against explicit lists, and rejects the champion under every tested n-gram
augmentation. The final full run also checked the exact leaf set and halting
partition against all 858,909 CSV rows. No Lean file was modified.

Final measured times: **15.833 s** enumeration and baseline, **1.851 s** tuning,
**19.068 s** total including CSV comparison and output. Summed worker baseline
times were 8.333 s abstract, 8.566 s cycles, 5.609 s n-gram search, 3.190 s n-gram
checking, and 18.776 s tree/simulation/overhead. Per-stage tuning timings and
attempt counts are in the JSON. These timings include independently computing
the old Lean-only verdict table even when the cycle checker succeeds.

```sh
python3 problems/busy-beaver/scripts/bb4_tnf2.py --selftest
setsid nohup sh -c 'python3 -u problems/busy-beaver/scripts/bb4_tnf2.py; echo rc=$?' > /tmp/bb4-tnf2.log 2>&1 < /dev/null &
```

`--resume` reuses per-subtree and per-machine checkpoints only when the combined
source hash agrees. `--workers` accepts only 1 through 4. The optional
`--coq-csv` comparison is skipped explicitly in the report if the file is absent;
it is not required to perform any enumeration or local certificate check.


## 2026-12-03: generic Lean reductions and evolving state introduction

`Reductions.lean` proves canonical halting-action equivalence, all-live
nonhalting from any live configuration, tape/head reflection, and state
permutation invariance, all generic in the state count. It imports only the
unchanged trusted `Defs.lean`. `StatePerm` explicitly stores a map, its inverse,
and both inverse laws; a blank-start renaming must fix state 0.

`TNFReductions.lean` proves the evolving step (`tnf_introduce`): whenever a
partial table uses only labels below `introduced`, a completion's queried live
target can be moved into `0..introduced` by a permutation fixing every prior
label. The renamed completion still extends the old table and the selected
child, with identical `HaltsIn` for every time. The new state count is exactly
`max introduced (renamedTarget.val + 1)`, so an old target does not introduce a
state. Each witness is already a full permutation; `renameMachine_then`
allows their composition, with no deferred finite-extension assumption.
`firstQuery_usesStates` proves the selected source is introduced and undefined.

The exact `#check` statements and `#print axioms` output for every new theorem
are in `reductions-checks.txt`, reproduced by
`lake env lean problems/busy-beaver/scripts/inspect_reductions.lean`.
The detached gate `/tmp/bb4-sym-generic-gate3.log` passed with `rc=0`, checking
5,737 constants. All dependencies are among `propext`, `Classical.choice`, and
`Quot.sound`; several core lemmas have no axioms. No native computation axiom
is used. Definitions that generated compiler-only auxiliary axioms were made
`noncomputable`; their bodies still reduce in the kernel.

Trusted `Defs.lean` SHA-256 remains
`092da37fa180d60e30369d2e92c083e8915ff4f4070b6615f63e425eff993627`.
These are reduction lemmas, not a claim of `BB 4 107`. The slim-tree coverage
and leaf checking/assembly are separate obligations. The two REPWL machines'
nonhalting proofs are being supplied on another branch and are not duplicated.


## 2026-12-03: slim TNF coverage in Lean

`SlimTNF.lean` proves `slimTree_coverage` for every nonzero state count and every
simulation budget. The four-state specialization is exactly:

```lean
theorem tnf4_coverage (M : Machine 4) :
    (∀ k, ¬ HaltsIn M k) ∨
      ∃ (N : Machine 4) (Q : PartialMachine 4),
        SlimLeaf 107 8 1 true emptyPartial Q ∧ Extends N Q ∧
          ∀ k, HaltsIn N k ↔ HaltsIn M k
```

The left alternative discharges the omitted all-live completions. Every other
machine has a representative completion of a slim leaf with the same exact
runtime propositions. The proof normalizes halting entries and first direction
at the root, and applies `tnf_introduce` at each live query. The proof-only
`Pending` list tracks undefined entries; no completion is lost when the last
entry's live alternatives are omitted. `DefinedLive` records why those omitted
completions are all-live. No claim of nonhalting follows from simulation timeout.

`SlimLeaf` and `checkSlimTree` have the same branch layout as `bb4_tnf2.py`:
canonical halt first; live actions in write/direction/target order; first move
rightward; targets below `min n (introduced+1)`; halt-only at the final missing
entry. The query is `firstQuery P 107 initial`, which replays the prefix instead
of storing Python's current configuration and elapsed time. A halting child is
terminal immediately. A query-free leaf can be a halt or timeout; its verdict
still needs proof.

`checkSlim4_sound` says that a successful `checkSlim4 leaf`, together with the
leaf checker's soundness for all completions, bounds every four-state halting
time by 107. It makes no assumption that a particular leaf checker succeeds.
The exact statements/axiom reports are appended to `reductions-checks.txt`.

### Splitting and measured memory

`checkSlimTree_of_children` assembles independently proved child checks at any
action prefix. Its proof uses only child theorem statements and does not
re-evaluate the child checkers. A future generator can split at two or three
live actions, and split larger subtrees further into separate declarations in
the same module, exactly as the BB3 memory fix did. Give each expensive
`decide +kernel` its own declaration to reset the kernel reduction cache.
Materialize tables/certificate data within those subtrees as needed. Do not
prove the entire `checkSlim4` equality in one kernel reduction.

Fresh elaboration and kernel checking, using `/usr/bin/time -v lake env lean
-o /tmp/NAME.olean SOURCE` with cached imports, measured:

| Module | Peak RSS (KiB) | Wall time (s) |
|---|---:|---:|
| `Reductions` | 296,996 | 0.27 |
| `TNFReductions` | 288,320 | 0.19 |
| `SlimTNF` | 313,144 | 0.36 |

These measurements cover the new proofs, not future certificate modules.
Run future generated modules with `scripts/build_lean.py --jobs 4 --profile
/tmp/NEW-PROFILE --max-rss-mib 3240`; 3240 MiB is below 3.4 decimal GB. Split any
module that exceeds that threshold before final assembly. Long jobs must be
launched detached and polled. The runtime's per-command PID namespace kills
background children when the launching shell exits; either use an approved
outside-sandbox detached launch, or retain the launching shell with `wait` in
an asynchronous exec session while the work itself runs under `setsid nohup`.

### Remaining BB4 assembly

The reductions, evolving renaming, and slim coverage are proved. Still needed:

- Instantiate a sound leaf checker with the required halting, exact/translated
  cycle, abstract-invariant, and generalized-history/LRU n-gram certificates
  (or alternative sound deciders covering the same leaves).
- Integrate the other branch's two REPWL nonhalting theorems with the actual
  partial-table completions, using runtime normalization/transfer as needed.
- Generate and kernel-check the split subtree/certificate modules, prove
  `checkSlim4 leaf = true`, and combine its upper bound with the already proved
  `champion4_halts` to obtain `BB 4 107`.

`slimLeafCount` records the numerical enumeration target. The executable
counter in `scripts/count_slim_tnf.lean` is kernel-proved equal to it by
`count_eq`; running `lake env lean --run` supplies a native diagnostic count,
not a kernel proof of the four-state numeral equality. Such an equality is
optional bookkeeping and is not a premise of `tnf4_coverage` or checker soundness.


The detached native count `/tmp/bb4-sym-count.log` completed with `rc=0`:

```text
BB2, budget=6: 61 leaves
BB3, budget=21: 5417 leaves
BB4, budget=107: 858909 leaves
```

This matches the Python slim tree, including the BB2/BB3 cross-checks. Wall
time was 245.97 seconds and peak RSS 273,532 KiB. Library counter definitions
are explicitly `noncomputable` to prevent compiler specialization auxiliaries
from entering the gate's environment; their computational bodies are unchanged.
The native counter equality proof (`count_eq`, axioms `[Quot.sound]`) is checked
separately and never promotes the printed counts to kernel theorems.


Final detached gate `/tmp/bb4-sym-final-gate2.log`: **rc=0**, **5,814 constants**
checked, with no custom or non-standard axioms and zero proof placeholders.
`inspect_reductions.lean` now reports all 40 new library theorems. The final gate
also rechecked the executable counter's equality proofs. `Defs.lean` retains
the SHA-256 recorded above. No full BB4 theorem or kernel proof of the numeral
858,909 is asserted by this milestone.

## 2026-12-03: phase 3c, the two REPWL holdouts proved nonhalting in Lean

`SchneewolfMath/BusyBeaver/BB4Hard.lean` proves, kernel-only (axioms:
`propext`, `Classical.choice`, `Quot.sound`),

```lean
theorem m1_nonhalting : ∀ k, ¬ HaltsIn M1 k   -- 1RB0RB_1LC1RB_---0LD_1RA1LD
theorem m2_nonhalting : ∀ k, ¬ HaltsIn M2 k   -- 1RB1LA_1LA0RC_1LD1RC_---0LA
```

against the trusted `Defs.lean` semantics. The undefined entry (`C0` for M1,
`D0` for M2) is encoded as `(true, .R, none)`; the write/move of a halting
entry are irrelevant to `HaltsIn` (only the step into `none` is counted), and
the proofs show the entry is never reached anyway.

Despite needing RepWL in Coq-BB5, both machines are plain bouncers with an
explicit three-parameter invariant. Notation `1^k [X] 1^m 0 1^j`: blank
outside the displayed cells, head on the bracketed `0` cell in state `X`.

* **M1**: family `1^k [D] 1^m 0 1^j`, `m` even, `k + j` odd.
  Sweep (`m ≥ 2`): to `(k+1, m-2, j+1)` in `2m+1` steps, head +1.
  Turnaround (`m = 0`): to `(0, k+j+1, 1)` in `k+2j+5` steps, head to `p-k-1`.
  Start: blank `[A]` reaches `(0, 0, 1)` in 3 steps.
* **M2**: family `1^k [A] 1^m 0 1^k`, `m` even.
  Sweep (`m ≥ 2`): to `(k+1, m-2)` in `2m+1` steps; turnaround (`m = 0`): to
  `(0, 2k+2)` in `k+3` steps. Start is `(0, 0)`.

Odd `m = 1` would reach the halting entry in both machines (parity is what
the invariant protects). In the Lean proof, each macro rule is a chain of
single-step lemmas plus two block lemmas (`run_right`/`run_left`: a state
that rewrites `1` as `1` and keeps moving crosses `1^n`, by induction on `n`);
`progress_neverHalts` turns "every member reaches a member in `> 0` steps"
into nonhalting via strong induction on the claimed halting time.

`problems/busy-beaver/scripts/hard_machines.py` checks every predicted macro
transition against direct simulation, comparing the full tape, for 100 million
steps per machine, and confirms that `m = 1` halts.


## 2026-12-03: BB4 final assembly, checker/certificate milestone

The merged `BB4Hard.M1` and `M2` proofs transfer to every completion of their
actual slim leaves. `livePartial` removes a known nonhalter's halting entries;
`livePartial_neverHalts` applies `neverHalts_transfer`. `m1_leaf_missing` and
`m2_leaf_missing` prove that exactly C0 and D0, respectively, are missing.
`liveAgreement4_neverHalts` checks all live table entries and transfers the
known nonhalting theorem without assumptions about replacement instructions.

`GhostNGram.lean` checks arbitrary-width n-gram languages and arbitrary ghost
alphabets. A certificate supplies the ghost symbol written by each local
configuration; its parity must equal the trusted instruction's write bit.
All overlapping successors must belong to the closed local set. The invariant
covers both entire infinite half-tapes. Ghost-history and LRU algorithms are
therefore untrusted certificate producers, with no additional semantic axiom.
Balanced lookup checks the full local configuration; hash collisions/order errors
can only cause rejection. Each certificate's closure can be split into separate
kernel declarations with `ghost_closed_node` and `ghost_check_of_parts`.

`BB4Check.lean` supplies the leaf checker and a proof-carrying database of known
nonhalting machines. Each expensive ghost certificate is checked once in its
own declaration. Tree reductions only check live-entry agreement with the
proved machine. Absent database entries use the established abstract decider.
`firstQuery_haltWithin` and `query_halt_leafBound` discharge all canonical halt
children symbolically from the 107-step query budget. `checkLiveTree4_sound`,
`subtree4_of_children`, and `subtree4_upper` assemble the unchanged slim coverage.

The detached Python generation in `/tmp/bb4-final-generate.log` finished rc=0,
with exactly 858,909 leaves: 249,693 halts, 434,805 abstract, 174,409 ghost n-gram,
and two REPWL leaves. There are zero unknowns. History-free width-2/3 certificates
close most cycle cases, so a separate translated-cycle proof is unnecessary.
The 174,409 certificates contain 3,887,219 local configurations in total.
The largest has 5,419 locals. `bb4-certificate-report.json` records stage counts.
Compressed untrusted data are in `/tmp/bb4-final-certificates` (9.3 MiB).

Reproduce certificate generation with:

```sh
python3 problems/busy-beaver/scripts/generate_bb4_certificates.py \
  --output /tmp/bb4-final-certificates --workers 4
python3 problems/busy-beaver/scripts/generate_bb4_checks.py \
  --certificates /tmp/bb4-final-certificates
```

Run these and all long Lean builds detached under `setsid nohup`, preserving an
exit-status log. The generated checker modules split at three live actions,
with separate fifth-action tree declarations. Certificate closures split at
64 locals. Every generated verdict is independently kernel checked; Python
classifications are never used as axioms.

The checker milestone gate `/tmp/bb4-final-milestone2.log` passed with rc=0,
checking 6,417 constants and no forbidden axioms. All new statements and axiom
reports are in `bb4-checks.txt`. The first fourth-action subtree profile exceeded
the 3.4 GB limit and was stopped; tree reductions are being split further before
the generated proof modules are accepted. This milestone does not assert `bb4`.


### Build layout and first verified generated module

The generator emits 201 prefix modules plus the BB4 assembly module. All 201
sources and the assembly are present in `SchneewolfMath/BusyBeaver/BB4*`; their
full cold verification is a separate pending step. The generator's assembly
was also kernel checked under explicit hypotheses for all child bounds (no
hypotheses are added to the production theorem).

Profiling identified expensive 107-step query replay at closed leaves.
`checkLiveTree4` now tests the sound leaf certificate first. `slimLeaf_extends`
proves this short-circuit covers every descendant leaf and every completion.
The updated checker compiles and its axiom inspection is in `bb4-checks.txt`.
`Part028` with 78 ghost certificates and fifth-action tree splits passed a fresh
standalone compilation at **2,628,444 KiB RSS** (`/tmp/bb4-final-sample28-rss.log`).
The earlier unsplit diagnostic exceeded the limit and was terminated; it is
not counted as a successful module measurement.

`scripts/build_lean.py --enforce-rss` now monitors compiler descendants through
Linux `/proc` and terminates an oversized process, preserving GNU time's report.
The existing scheduler tests plus successful/oversized guard tests pass.
`lakefile.toml` explicitly supplies `-j1` to Lean; the outer scheduler permits
at most four compiler processes. Address-space limits are not used: they can
prevent Lean from creating a thread well below the desired physical RSS limit.


### Detached full cold verification in progress

The cold supervisor was launched as PID **28314**, outside the per-command PID
namespace, using `/tmp/bb4-final-cold.sh`. Its log is
`/tmp/bb4-final-cold.log`; per-module logs, GNU time measurements, and JSON
results are under `/tmp/bb4-final-cold/attempt-NNN/`. It first builds the BB4
import closure, then the rest of the repository, then runs the kernel gate and
`inspect_bb4_final.lean`. The final axiom output, if successful, will be
`/tmp/bb4-final-cold/bb4-axioms.txt`. The launcher's final `rc=` line records
success or failure. No `bb4` theorem is claimed verified until these steps pass.

`build_bb4.py` invokes `scripts/build_lean.py --jobs 4 --max-rss-mib 3240
--enforce-rss`. An RSS-limited `BB4.PartNNN` is regenerated at tree depth 6, then
7 if needed, preserving its public seed/bound interface. Other errors stop the
supervisor with diagnostics. `splits.json` records adaptive changes. Every new
module is cold on its first attempt; successful modules are reused on retries.
For a complete measurement report, retain each module's successful cold result
from all attempt directories, rather than reporting later cached invocations.

The scheduler's optional `--target` builds only the requested import closure;
its dependency-closure test and all prior scheduler/RSS tests pass. This lets
BB4 checks proceed before unrelated BB3 and matrix checks. At launch there are
201 generated prefix modules and one BB4 assembly module. Generated sources
not yet verified remain uncommitted; the staged theorem source is not itself
an assertion that the final kernel build has passed.


The first cold attempt completed 26 modules (13 BB4 prefix modules), with maximum
successful RSS **2,783,136 KiB** in `Part010`. `Part006` exceeded the RSS limit;
`Part011` and other active modules also exposed Lean's default thread-stack
limit. No failed module is counted as verified. The build configuration now
uses a 64 MiB thread stack (`-s65536`) and the supervisor treats stack exhaustion
as a reason to deepen the tree split, subject to the same physical RSS guard.
The follow-up supervisor waits for the first attempt to exit, then starts a new
cold profile under `/tmp/bb4-final-cold-retry`; its log is
`/tmp/bb4-final-cold-retry.log`. This preserves the four-process cap. The
remaining generated modules and final assembly are still unverified/uncommitted.

### BB4 build profiling and cost partitions (2026-12-03)

The failed depth-7 `Part011` had 1,016 certificates, 25,376 local configurations,
1,741,135 characters of certificate declarations and 5,843,991 characters total.
Deeper declarations inside one file did not bound the file's accumulated memory.
All measurements below are fresh Lean invocations, Lean 4.19 `-j1 -s65536`,
GNU time peak RSS, with a 3,100 MiB guard (below 3.3 decimal GB). Imported core
modules are already built; the measured source itself is checked from scratch.
Logs and scratch sources: `/tmp/bb4-profile-v2/`. The elaboration-only source
omits proof declarations and dependent proof payloads; it introduces no axioms.

| Part011 experiment | Peak RSS (KiB) | Wall seconds | Result |
|---|---:|---:|---|
| All data/seed definitions, no certificate or tree proofs | 3,172,216 | 86.78 | Guard killed |
| Original encoding, 1 certificate | 274,116 | 0.31 | Pass |
| Original encoding, 16 certificates | 389,304 | 2.83 | Pass |
| Original encoding, 64 certificates | 501,604 | 10.10 | Pass |
| Original encoding, 256 certificates | 783,076 | 44.44 | Pass |
| Original encoding, all 1,016 certificates | 2,116,112 | 188.54 | Pass |
| Packed encoding, 64 certificates | 495,812 | 10.75 | Pass |
| Packed encoding, 256 certificates | 577,744 | 46.58 | Pass |
| Packed encoding, all 1,016 certificates | 850,728 | 184.69 | Pass |
| Largest certificate (5,419 locals), packed, closure chunks ≤64 | 3,179,440 | 74.01 | Guard killed |
| Largest certificate, all closure chunks ≤16 in one file | 3,178,924 | 42.52 | Guard killed |
| Largest certificate, all closure chunks ≤4 in one file | 3,185,876 | 68.42 | Guard killed |
| Largest certificate, packed data module only (chunks ≤16) | 338,992 | 1.21 | Pass |
| Import that data, first closure check | 436,084 | 0.91 | Pass |
| Import that data, first 16 closure checks | 971,904 | 8.36 | Pass |

These distinguish two costs: large source/elaboration environments already
exceed the budget without reductions; closure checks also accumulate substantial
memory in one compilation unit. Packing reduced the 1,016-certificate slice's
RSS by 60%, with essentially unchanged time. Smaller declarations alone failed
on the largest certificate; separate compilation units are needed.

`PackedCertificates.lean` decodes bit-packed naturals into ordinary ghost trees
and windows, and compact machine/partial-table codes into the original semantic
types. All functions are total. The existing sound checker still checks every
transition; no encoder correctness, ordering, hash injectivity, or completeness
assumption is trusted. `unpackSymbols_length` and the decoded-certificate
nonhalting theorem are proved. The new `BB4Partition.lean` independently checks
all table entries and tree parameters before accepting a previously proved
subtree. `checkPartition4_sound` proves assembly for arbitrary partitions that
pass this checker. Exact statements and standard axiom reports are in
`bb4-partition-checks.txt`; new soundness results use only `propext`/`Quot.sound`.

The generator now packs ordinary certificate modules by estimated closure work;
large certificates get shared data modules and separate closure-proof batches.
Tree reductions cover at most 32 nodes each, packed into files of at most 128
nodes. Assembly is separately batched, at most 24 parent nodes per file. Every
frontier piece is checked, and the partition checker independently verifies the
pieces cover the original slim tree. `bb4 : BB 4 107` remains the final statement.

The detached build driver now halves the relevant work budget after resource
failures, rather than adding declarations to the same oversized file. It stops
on logical errors. Both before and after verification it checks the original
SHA-256 of trusted `Defs.lean`. Every accepted profile must be ≤3,100 MiB;
failed or guard-killed attempts are never reported as successful measurements.

The complete replacement for previously failing **Part011 passed**: 83 generated
modules, maximum **1,033,928 KiB** (`Part011Join000`), **144.40 s** elapsed with
three workers. All 83 generated sources were cold; core imports were cached.
The module-level report is `bb4-part011-profile.json`. This establishes the
whole subtree bound, not only certificate samples. Logs:
`/tmp/bb4-profile-v2/part011.log` and `/tmp/bb4-profile-v2/part011/`.

The isolated largest-certificate profile supports larger proof batches than the
initial conservative estimate. The next full generation uses certificate work
60,000, closure-check work 40,000, 32 nodes per tree reduction, and 256 tree
nodes per file (assembly remains 24 parents per file). Closure-proof modules
import only actual dependencies, allowing independent branches to compile in
parallel. These calibrated budgets remain subject to cold measurement and the
3,100 MiB guard; successful Part011 measurements above refer to the earlier
20,000/3,000/128 budgets recorded by commit `3c36500`.

### Calibrated full cold run

The final initial layout has **7,583 generated modules including assembly**:
1,726 ordinary certificate batches, 78 large-certificate data modules, 1,161
closure-proof batches, 78 large-certificate completion modules, 3,567 tree
batches, 570 join batches, and 201 database/201 interface modules. The compact
per-prefix inventory is `bb4-build-layout.json`; generated sources awaiting
verification remain in the worktree. A resource-driven repartition can increase
these counts. The calibrated Part011 now has 39 modules; the largest certificate
has 131 independently scheduled data/check/completion modules.

The complete cold run starts with Part011 and the 5,419-local certificate, then
continues to all BB4 modules, the remaining library, the kernel gate, and final
`#check @bb4` / `#print axioms bb4`. It runs outside the command sandbox, PID
**511638**, launcher `/tmp/bb4-cold-v3.sh`, log `/tmp/bb4-cold-v3.log`, measurements
`/tmp/bb4-cold-v3/attempt-NNN/`. Four Lean processes maximum; guard 3,100 MiB.
The source SHA-256 and whether Lean actually compiled each module are included
in every measurement row, distinguishing cold results from later cached calls.
Only successful compiled rows matching the final source hash count as cold
verification of that source. The launcher's final `rc=` records completion.
The previous generated sources are retained in
`/tmp/bb4-profile-v2/previous-bb4-sources` for comparison.

The calibrated preflight **passed completely**, cold after `lake clean`:
39 Part011 modules (peak **1,498,836 KiB**) and all 131 modules for the largest
5,419-local certificate (peak **871,576 KiB**). Combined elapsed time, including
core imports, was **201.14 s with four workers**. The exact source hashes and
all measurements are committed in `bb4-calibrated-preflight.json`.
Part011's total measured module work was 392.92 s; the large certificate's was
372.57 s (these sums overlap under parallel scheduling and are not elapsed time).
The complete BB4 build has advanced to `/tmp/bb4-cold-v3/attempt-001/` and is
still running; neither the full cold maximum nor `bb4` verification is yet claimed.

At the 22:06 UTC checkpoint, **all five previously failing prefixes** (006, 011,
014, 016, 018) pass in the calibrated layout. Thirty complete prefix interfaces
and every generated module they import are cold-verified against current source
hashes. Across the continuing run there are **420 successful cold module
compilations, zero failures**, and a maximum of **1,633,940 KiB**
(`Part016Tree006`). The two measured stages total 575.98 s so far; this is a
progress snapshot, not the total time of a completed build. The source-hashed
snapshot is `bb4-cold-progress.json`. The full run remains detached as PID
511638, with no budget-triggered repartitions so far. Remaining work is to finish
all modules and the unconditional `bb4` assembly, pass `verify_lean.sh`, obtain
the final axiom report, and commit the remaining verified generated sources.

### Build scaling: explicit headline axiom audit (2026-12-04)

The baseline proof was completed and committed as `0c8eccb`. Its BB4 cold stages
finished in **15,021.37 s (4 h 10 m 21 s)**, with **7,583 BB4 modules including
assembly** (**7,755 library modules**). Maximum BB4 RSS was **2,754,292 KiB** in
the assembly. The old full gate's recursive whole-environment axiom census was
subsequently stopped after more than an hour; that was not a proof failure.

The gate now imports every module once, rejects local axiom declarations with a
linear environment scan, and runs `collectAxioms` on an explicit list of **47
headline theorems** in `scripts/axiom_headlines.txt`. The list covers every locally
named Lean theorem in `problems/*/claims/*.md`, all eight matrix multiplication
schemes (correctness, certificate checks, ranks), Strassen and negative controls,
Goldbach, the basic examples, BB2/BB3/BB4, all three champions, and both REPWL
nonhalting results. A source-based claims cross-check rejects missing named
roots; Lean additionally verifies every registered name denotes a theorem.

The whole-library textual policy remains in place: `sorry`/`admit` (including
comments, as before), and comment-aware rejection of `axiom`, `native_decide`,
`ofReduceBool`, `ofReduceNat`, `sorryAx`, `implemented_by`, and `extern`. Nested
comments and strings are handled explicitly. Four Python regression tests include
negative controls for declarations, compiled shortcuts, direct axiom references,
and comment boundaries. Under these repository proof mechanisms, a forbidden
axiom dependency must originate in a declared axiom, admission, or compiled/foreign
shortcut, all rejected at source. The linear census also catches generated local
axiom declarations; the explicit roots independently check the transitive axioms
of the actual results. This retains that coverage without traversing shared proof
DAGs once per generated constant. It is a repository source policy, not a sandbox
for adversarial metaprograms or dependencies.

The revised single Lean audit passed in **57.23 s**, peak **3,390,956 KiB** (run
alone as the fourth process beside three bounded benchmark workers). Log:
`/tmp/bb4-audit-A.log`; GNU time: `/tmp/bb4-audit-A.time`. It reports:

```text
SchneewolfMath.BusyBeaver.bb4 : SchneewolfMath.BusyBeaver.BB 4 107
'SchneewolfMath.BusyBeaver.bb4' depends on axioms: [propext, Classical.choice, Quot.sound]
checked 47 explicit headline theorems
```

This is the axiom phase measurement, not a new end-to-end gate time. The complete
updated gate follows the merged cold build below. `Defs.lean` SHA-256 remains
`092da37fa180d60e30369d2e92c083e8915ff4f4070b6615f63e425eff993627`.

### Lossless BB4 module merging and cold validation (2026-12-04)

The candidate layout reduces **7,583 → 601 BB4 modules** (including assembly),
and **7,755 → 773 whole-library modules**. This is a 92.1% reduction in BB4 module
count. `merge_bb4_modules.py` uses the original source-hashed cold timings to pack
at most approximately 180 seconds of old work or 1.5 MB of source per group.
Dependencies are grouped within TNF prefixes; small independent prefixes can
share a module. The resulting import graph is checked for cycles. The manifest
`SchneewolfMath/BusyBeaver/BB4/merged-manifest.json` records every original module,
its hash, owner group, and the concatenated body hash. The original generation
`manifest.json` remains provenance for the underlying split certificates.

Every one of the **7,582 original generated bodies is preserved byte-for-byte,
exactly once**; only imports, file boundaries, and the new frontend option
`set_option Elab.async false` change. The assembly's body, including `bb4 : BB 4
107`, is identical. Synchronous elaboration checks declarations immediately with
the same kernel, avoiding retained asynchronous task state; it does not skip
kernel checking or rewrite any supplied proof. The merger's round-trip and stale-profile
regression tests pass, as does a real resource split of Part011 in a scratch
copy. The old certificate generator now refuses to overwrite a merged layout;
regenerate split sources into a separate `--output` before merging.

Detached cold pilots (fresh output artifacts, existing core imports; at most
three pilot workers, plus the separate axiom audit):

| Sample | Original files | Elaboration | Peak RSS (KiB) | Wall seconds | Result |
| --- | ---: | --- | ---: | ---: | --- |
| Part011 certificate batch | 8 | async | 1,271,788 | 149.38 | pass |
| Same certificate batch | 8 | synchronous | 958,036 | 152.22 | pass |
| Part011 tree batch | 8 | async | 2,877,128 | 24.10 | RSS guard |
| Same tree batch | 8 | synchronous | 548,628 | 64.94 | pass |
| Part014 tree batch | 16 | synchronous | 623,716 | 119.97 | pass |
| Largest certificate, 5,419 locals | 131 | synchronous | 701,644 | 300.51 | pass |

`bb4-merge-pilots.json` records these measurements and source membership/body
hashes. The old separate-file wall sums for the same four samples were 156.60,
69.94, 121.50, and 372.57 seconds, respectively. This supports the memory
optimization and lower module overhead, but **does not establish the requested
two-hour total cold time**. That remains an empirical target for the full run.

The full cold build is detached as launcher **PID 3145879**, script
`/tmp/bb4-merged-cold.sh`, log **`/tmp/bb4-merged-cold.log`**, profiles
**`/tmp/bb4-merged-cold/attempt-NNN/`**. It began after all pilots passed and runs
`lake clean`, then `build_lean.py --jobs 4 --profile ...` with a **2,800 MiB
(2.936 GB decimal)** guard. Resource failures split the affected group and retry;
other failures stop. Successful cold measurements must match current source
hashes. The wrapper then profiles the remaining library (including pre-existing
BB3, without applying BB4's tighter guard), runs the **full** `verify_lean.sh`
with output in **`/tmp/bb4-gate2.log`**, and records a separate final BB4 axiom
report. No more than four heavy Lean processes run. Nothing is pushed.

At this milestone the full cold build is **running**, not yet verified complete.
The final module count, cold maximum RSS, cold elapsed time, and end-to-end gate
time must be taken from `summary.json` after completion, not extrapolated from
the pilots. `modules.csv` gives the per-module measurements; individual `.time`
and `.log` files and continuously updated `results.json` are also retained.
BB4-only and complete-library cold times are recorded separately. The gate must
end with `OK: lake build passed ...` and return zero before this layout is called
fully verified. The already verified baseline axiom report is recorded above.

To reproduce the layout, extract the BB4 sources from commit `0c8eccb` to a
separate directory, then run (paths below are examples):

```sh
python3 problems/busy-beaver/scripts/merge_bb4_modules.py \
  --input /tmp/bb4-original/BB4 --assembly /tmp/bb4-original/BB4.lean \
  --profile problems/busy-beaver/bb4-cold-before-merge.json \
  --output SchneewolfMath/BusyBeaver/BB4
setsid nohup python3 problems/busy-beaver/scripts/build_bb4_merged.py \
  --original /tmp/bb4-original --profile /tmp/bb4-new-cold --cold \
  --gate-log /tmp/bb4-new-gate.log > /tmp/bb4-new-cold.log 2>&1 < /dev/null &
echo "pid=$!"
```

The original source-hashed cold table is committed as
`bb4-cold-before-merge.json`, so packing is reproducible without the old `/tmp`
profiles. When a guarded build splits groups, preserve its updated manifest and
modules as well as the final measurement table in the verification commit.
