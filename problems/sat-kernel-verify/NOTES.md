# SAT kernel experiment log

## PHP milestone — 2026-12-07

Built `Cnf.lean`, the structurally recursive RUP checker, and its soundness
theorem before generating PHP(4,3). CaDiCaL 2.1.3 (`--lrat --no-binary`) returned
20 (UNSAT) and emitted 15 RUP additions, 0 deletions, 347 bytes. No RAT steps.
The input has 12 variables and 22 clauses. The final addition is empty.

The decisive experiment succeeded with `decide +kernel`, using default Lean
heartbeat and recursion-depth settings. Direct re-elaboration, with imports
already built, was timed by GNU time; this includes Lean startup and import
loading, not just the checker reduction. See `receipts/php43.time` for raw data.
The final recorded result is **0.18 s wall, 0.13 s user, 278,960 KiB peak RSS**
(about 272 MiB), exit 0, on an AMD Ryzen 9 7900. An initial version using
library list helpers also reduced (0.23 s, 280,352 KiB). An initial progress
update used the command tool's shorter elapsed figure; GNU time is the
authoritative receipt.
No certificate splitting or special proof-computation mechanism was needed.

The checker is deliberately simple: linear clause lookup, linear membership in
the false-literal list, and a retained database. It does not implement RAT,
deletion/compaction, normalization of duplicate literals, or completeness for
all valid LRAT variants. Early conflict can ignore unused remaining hints;
this is sound because a contradiction has already been reached. Exhaustion
without conflict rejects. No scaling beyond the recorded instances is claimed.

Setup observations: a detached process launched inside the command sandbox
was terminated before Lean started; an outside-sandbox retry survived. Lean
4.19's `-M4096` option failed with unknown configuration option `max_memory`,
before elaboration; the successful measurement omits that option. Neither was
a checker reduction failure. The first theorem draft needed an explicit
`phpProof` argument because Lean cannot infer a certificate from its conclusion.

The first CI gate exposed compiler-generated local axioms in specializations
of `List.filterTR.loop` and `List.elem`, despite the theorem dependencies being
standard-only. The repository's stricter declaration census correctly rejected
those helpers. Replacing them with explicit structural `hasLit` and `residual`
functions removed the declarations; the proof and PHP reduction were rerun.

The emitter has five Python regression tests (including malformed/RAT/deleted
references and exact regeneration of the committed Lean data). Seven kernel
examples cover acceptance and rejection independently of the emitter.

W(2,3) work starts only after the PHP milestone passes both gates and is committed.

PHP milestone gates both passed (warm cache), with complete logs in `receipts/`:

```text
CI: checked 49 explicit headline theorems
OK: CI build and headline axiom check passed; ALL sources passed policy scan.
Full: source policy (ALL 779 modules); checked 50 explicit headline theorems
OK: lake build passed with zero sorry/admit and no custom or non-standard axioms.
```

Both new headlines print `[propext, Classical.choice, Quot.sound]`. No
checker timeout or memory limit was reached. The full gate includes the existing
exhaustive BB(4) headline; its runtime is not a measure of the SAT checker.

## W(2,3) milestone — 2026-12-07

Phase 1 subsequently established `vdw_2_3 : W2_3 = 9` in commit `fe095ac`.
The 32-clause input is proved equal to `encodeVdW2_3 9`; its 16 RUP additions
are kernel-checked. The coloring 00110011 supplies the lower bound. The AP
definition, encoding soundness, monotonicity, and least-number argument are in
`VdWDefs.lean`, `VdWEncoding.lean`, and `VdW.lean`. See `receipts/vdw9.time` and
`receipts/final-axioms.log` for the phase-1 receipts.

## W(2,4) monolithic milestone — 2026-12-07

**Success: W(2,4) = 35, Mathlib-free and kernel-only. No splitting was needed.**
The phase-1 `RupChecker.lean` is unchanged: no RAT, checkpointing, compaction,
native evaluation, or new trusted declaration was introduced.

`encodeVdW2_4` uses one-based DIMACS variables for zero-based `Fin n` indices.
It emits two clauses for every positive-step four-term AP, with starts and
steps ascending and negative clauses first. The Python generator mirrors this
order, but the trust bridge is `vdw35_cnf_eq`, proved by `decide +kernel`.
`encodeVdW2_4_model` and `encodeVdW2_4_sound` connect arbitrary AP-free colorings
to satisfying assignments and transfer UNSAT to the mathematical statement.
There are no symmetry cuts.

The regenerated n=35 CNF has **35 variables and 374 clauses**. CaDiCaL 2.1.3,
using `--lrat --no-binary`, returns 20 (UNSAT). Its regenerated LRAT is
byte-for-byte identical to the recon file: **34,363 bytes, 637 records**.
Counting records as proof additions would be inaccurate: there are **477 RUP
additions and 160 deletion records** (those records delete 335 clauses).
The emitter rejects negative/RAT hints; the unchanged checker retains deleted
clauses as previously proved consequences. `vdw2_4_35_unsat` checks all 477
additions in a single invocation of `checkRup_sound ... (by decide +kernel)`.

Measurements on the same AMD Ryzen 9 7900 / Lean 4.19.0 setup as phase 1:

| Run | Wall | User | Peak RSS (KiB) | Result |
|---|---:|---:|---:|---|
| First attempt, default heartbeats | 35.35 s | 33.85 s | 3,628,760 | Default 200,000-heartbeat limit |
| First successful upper module build, warm imports | 35.14 s | 33.60 s | 3,628,280 | Exit 0 |
| Direct upper module re-elaboration, warm imports | **35.30 s** | **33.84 s** | **3,628,804 (3.46 GiB)** | **Exit 0** |

Raw measurements are in `receipts/vdw35-default-heartbeats.time`,
`receipts/vdw35-upper-build.time`, and `receipts/vdw35-monolithic.time`.
The direct run uses `/usr/bin/time -v lake env lean -j1 -s65536
SchneewolfMath/Sat/VdW4Upper.lean`: it includes Lean startup/import loading,
CNF equality, and the UNSAT/upper proofs, not only checker reduction.
Imports (including literal certificate data) were already compiled. Initial
certificate-data compilation was 8.65 s / 527,860 KiB in the build scheduler;
that is separate from the quoted warm-import theorem measurement.

The heartbeat limit is lifted locally with `set_option maxHeartbeats 0 in` on
the upper UNSAT theorem; recursion depth stays at the default. The successful
module build ran with the existing build script's 28 GiB per-process RSS guard.
It never approached the guard. All potentially long runs used `setsid nohup`
and separate log polling. As in phase 1, sandbox-launched background jobs were
terminated before starting; the detached job was relaunched outside the sandbox.
The monolithic milestone was committed immediately as **`e68e4f3`**, before
adding the lower-bound assembly. Splitting remains future work for larger
instances, not part of this result.

## W(2,4) lower bound and assembly

`coloring34` encodes the supplied witness
`1010001110100100011101101000111011`. A kernel `decide` checks start/step pairs;
an elementary arithmetic proof relates this check to every increasing,
equally spaced quadruple. `vdw2_4_lower` therefore proves AP-freeness directly,
without trusting the n=34 SAT run or a CNF decoder. The regenerated n=34 CNF is
also retained and independently checked against the witness in Python.

`forcesMonoAP4_mono` restricts any larger coloring to its first m positions.
Together the upper and lower bounds give `vdw2_4_least : IsVdW24 35`,
`vdw2_4_ge : 35 ≤ W2_4`, and **`vdw2_4 : W2_4 = 35`**. The fallback in the
choice-based definition of W2_4 is proved unused by `W2_4_spec`.

Both headline lists include the new encoding/model, exact-CNF, upper/lower,
monotonicity, least-number, and final-value theorems. Ten Python tests cover
emitter boundaries, independent enumeration of APs, exact regeneration of the
embedded data, and the 34-position witness. See the final gate and axiom
receipts in `receipts/vdw24-ci.log` and `receipts/vdw24-axioms.log`.

Final verification, warm cache (16.67 s wall; this is not a fresh certificate
measurement):

```text
OK: source policy (ALL 788 modules); claims covered by 70 full headlines.
Emitted CI axiom check: 186 modules, 69 headlines.
checked 69 explicit headline theorems
OK: CI build and headline axiom check passed; ALL sources passed policy scan.
CI_EXIT=0
'SchneewolfMath.Sat.vdw2_4' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The full offline BB(4) gate was not rerun for phase 2; the requested `--ci`
gate passed and both full/CI headline lists were updated.

The measurement is a successful larger instance for this checker, not a
controlled comparison with LRAT-Catcher: formula, certificate, implementation,
and Lean-version differences matter. No claim about general large-certificate
scalability or the unimplemented chunk-composition technique follows.

## W(3,3) phase 3 — encoding and monolithic experiment

`VdW3Defs.lean` uses `Fin n → Fin 3`, with increasing equally spaced triples.
`encodeVdW3_3` maps zero-based position i and color c to DIMACS variable
`3*i+c+1`. Occupancy clauses come first, followed by negative AP clauses in
ascending start, positive step, and color order. There are no symmetry cuts or
at-most-one clauses. Each proper coloring induces a Boolean assignment;
`encodeVdW3_3_model` proves AP-free colorings satisfy the formula, and
`encodeVdW3_3_sound` transfers UNSAT to the mathematical statement.

Clean regeneration gives the recon CNF and LRAT byte-for-byte: 81 variables,
534 input clauses, **821,461 bytes**, **9,280 LRAT records**, **7,634 RUP
additions**, and **1,646 deletion records** deleting 7,086 clauses. No RAT.
The existing checker retains deleted clauses, while the emitter validates
references against the LRAT active set. Thus the original monolithic attempt
uses the same soundness theorem and retention policy as W(2,4).

The initial single literal proof declaration was interrupted after 319.43 s
at 510,048 KiB RSS, before reaching any proof check. To bound list elaboration,
the emitter now places certificates over 1,024 additions into 128-addition data
definitions and appends them into one `RupProof`. This is data factoring, not
splitting the kernel check. The revised data module compiled in **143.63 s,
4,387,628 KiB (4.18 GiB)**. Earlier certificate output is unchanged. See
`receipts/w33-data-interrupted.time` and `receipts/w33-data.time`.

The monolithic kernel check **did not finish within the memory budget**.
GNU time records **644.54 s wall, 630.13 s user, 29,361,628 KiB peak RSS**,
exit 1 after the 28 GiB guard stopped Lean. The guard sampled 29,363,008 KiB
against its 29,360,128 KiB limit. This is a failed run, not a proof or a total
runtime estimate. See `receipts/w33-monolithic.{time,log}`; the exact attempted
source is retained in `experiments/W33Monolithic.lean`. The command was a
single-module `lake build`, with certificate data and other imports already
compiled; `/usr/bin/time -v` wrapped the invocation. All long runs were detached.

The fallback adds a proved RUP-prefix model-preservation theorem and a structural
Boolean deletion mask. `checkRupChunk_sound` transfers UNSAT backwards from a
literal checkpoint to its preceding database. The original `checkRup` and its
soundness theorem are unchanged. Each transition checks both the prefix and
exact equality of its masked result with the next literal database. No RAT or
native evaluation is introduced. The untrusted generator retains only active
clauses referenced again, plus the final empty clause; deleting additional
unused clauses is sound because it only weakens the database.

`chunk_w33.py` emits 132 checking modules and 133 literal databases, followed by
an assembly theorem. The estimated lookup budget is 400,000 cells per chunk;
this is a scheduling heuristic, not a formal resource bound. All 7,634 additions
are included. The largest checkpoint has 1,032 clauses, and the final checkpoint
is exactly `[[]]`. See `receipts/w33-chunks-manifest.json`.

`VdW3Lower.lean` checks the supplied witness directly, shifting its colors
from {1,2,3} to `Fin 3`. The codomain certifies proper colors. Kernel reduction
checks every start/positive-step pair, and an arithmetic proof covers all triples
in `HasMonoAP3`. `forcesMonoAP3_mono` restricts larger colorings to their first
m positions. `VdW3.lean` combines these with the upper bound to establish the
least-number property, existence, the lower bound 27, and the final value.

The final split proof imports `Certificates.W33Input` and the checked chunks.
The complete monolithic data in `Certificates.W33` is retained only for the
experiment; its input literal was extracted after the timing run so final
assembly need not import that large data module. The original data layout can
still be emitted by omitting the emitter's new `--cnf-module`/`--cnf-output`
options. `w33-monolithic-build.json` records source hashes from the measured run.

Hosted CI excludes the monolithic proof data, all 132 checking modules and their
checkpoints/assembly, `VdW3Upper`, and `VdW3`. Their eight headlines stay in the
full list, along with BB(4)'s existing offline headline. CI includes the generic
prefix/deletion soundness proofs, the three-color encoding and its soundness,
the small input literal, the witness, and monotonicity. The full-source scan
and claim coverage still include every library file and every full headline;
regression tests enforce the exact offline exception list and reject CI imports
of excluded modules. The existing BB(4) full gate was not rerun in this phase.

### Successful chunk build

All **132 checking chunks passed**, with **2,405,384 KiB (2.29 GiB)** maximum
RSS, attained by `Chunk012`. Every checking chunk, literal-database module,
and assembly module remained below the 3 GiB guard. The 268-module import-order
build used four compiler slots and completed in **624.00 s wall**; this includes
cold compilation of 133 checkpoint literals, all 132 checking chunks, and their
assembly, with the generic checker/CNF imports warm. All 132 chunk receipts
report `compiled=true`; the timing is not a cache-only build. The generator's
400,000-cell estimate is only a partition heuristic, not the measured memory.
See `receipts/w33-chunks-profile.json` for per-module RSS/time/source hashes and
`receipts/w33-chunks-times.txt` for every raw GNU-time report.

With those imports compiled, `VdW3Upper` built in **2.03 s / 1,051,704 KiB**,
and the final `VdW3` assembly built in **0.83 s / 807,360 KiB**. These are
assembly costs, not fresh certificate-checking times. The separate input literal
keeps the final proof independent of the large monolithic proof-data module.
The offline audit checked all eight W(3,3) headlines and scanned imported local
declarations for generated custom axioms. It passed:

```text
SchneewolfMath.Sat.vdw3_3 : SchneewolfMath.Sat.W3_3 = 27
'SchneewolfMath.Sat.vdw3_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'SchneewolfMath.Sat.w33_27_unsat' depends on axioms: [propext, Classical.choice, Quot.sound]
'SchneewolfMath.Sat.encodeVdW3_3_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
checked 8 offline W(3,3) headlines and declaration census
```

The audit source and complete output are retained as
`receipts/w33-axiom-audit.lean` and `receipts/w33-axioms.log`.

### Final gates

`verify_lean.sh --ci` passed in **55.68 s**, including recompilation of the
existing W(2,4) certificate after the generic checker module was extended.
A second, cached gate passed in **17.30 s / 927,580 KiB RSS**. Neither CI run
compiled or imported the W(3,3) upper bound, checkpoints, or final assembly.
The build/policy suite passed all 16 tests; the SAT generator/emitter/witness/
checkpoint suite passed all 15 tests. Thirteen small Lean examples cover the
original checker and prefix/deletion behavior. All 268 source hashes in the
chunk profile were rechecked against the final files.

```text
OK: source policy (ALL 1061 modules); claims covered by 85 full headlines.
Emitted CI axiom check: 190 modules, 76 headlines.
checked 76 explicit headline theorems
OK: CI build and headline axiom check passed; ALL sources passed policy scan.
FINAL_GATES_EXIT=0
```

Complete gate/test output and GNU-time receipts are in `receipts/w33-ci.*`,
`receipts/w33-ci-warm.*`, and `receipts/w33-final-gates.log`. There is no
successful monolithic upper-bound milestone: splitting was necessary within
the measured budget. The split result is verified offline, with only standard
axiom dependencies and no Mathlib or native proof evaluation.
