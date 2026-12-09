# Dimension 7 phase 0

See **Dim 7 phase 0** in [../NOTES.md](../NOTES.md). This is a measurement and
validation experiment, with a separate finite orbit-capacity certificate.
No Lean changes, push, or merge.

From the repository root:

```sh
cc -D_DEFAULT_SOURCE -O3 -std=gnu11 -Wall -Wextra -Werror \
  problems/apn-permutations/dim8/scripts/apn8_search.c -lm -o /tmp/apn7_search
python3 problems/apn-permutations/dim7/scripts/reductions.py
```

Long scripts must use the detached wrapper below. The retained shell is needed
on execution hosts that reap children when the tool's namespace exits; poll
the returned tool session separately.

```sh
setsid nohup python3 problems/apn-permutations/dim7/scripts/validate.py \
  /tmp/apn7_search > problems/apn-permutations/dim7/results/validation.log 2>&1 < /dev/null &
apn7_job_pid=$!
wait "$apn7_job_pid"
```

Then run `validate_complete.py`, `check_engine.py`, `construct_t2.py`,
`construct_t3.py`, and `finalize_validation.py`, each with the same binary
argument. The initial capped attempts are retained, even where unsuccessful.
`validate_extra.py` and `relaxed_t2.py` reproduce optional bounded attempts;
these are not required for the final gate. Only `validation_gate.json` reports
whether every requirement has passed. Do not infer that from `validation.json`,
which records the original attempts and can legitimately say false.

The required non-vacuity witnesses are DU=4 and use the same APN fixed presets
as the measured trees. Hints prioritize these known constructions; they are
never used in APN measurements. The T1 orbit-capacity obstruction (DU≥4) has
been checked independently of the search. It is not a novelty claim.

After the gate passes, run the following with the same detached wrapper:

```sh
python3 problems/apn-permutations/dim7/scripts/measure.py /tmp/apn7_search
python3 problems/apn-permutations/dim7/scripts/measure_span.py /tmp/apn7_search
```

The first driver uses eight workers; the optional span-order comparison uses
three. Do not exceed 16 total workers including any validation still running.
Each process has an 1,100-second engine cap, and timings use three-second caps.
Probes are gzip JSONL; the driver resumes completed probe files, checks source
and binary hashes, and recomputes summaries. A recompiled binary must match the
validation gate (rerun `finalize_validation.py` after validating any change).

After both drivers finish:

```sh
python3 problems/apn-permutations/dim7/scripts/audit_measurements.py
```

The independent audit recomputes every raw arithmetic mean, depth range,
calibration ratio, and time projection. `results/measurement/manifest.json`
and `span_manifest.json` contain exact commands and CPU pins. `summary.json`
and `span_summary.json` contain seed means and timings. `pilot_decision.json`
records whether the approximately 50-core-hour pilot threshold was met.

## Class 23 two-sided engine (2026-12-08)

The soundness proof and measured decision are in the **Class 23 two-sided
engine** section of NOTES. `--two-sided`, together with the T3 span/grouped
order and output kernel, uses 2,520 linear/semilinear plane restrictions.
It preserves at least one representative per solution orbit; duplicates under
the full group can remain. No inverse-map pruning is claimed.

Build and reproduce the validation and measurements from this worktree root:

```sh
cc -D_DEFAULT_SOURCE -O3 -std=gnu11 -Wall -Wextra -Werror \
  problems/apn-permutations/dim8/scripts/apn8_search.c -lm -o /tmp/apn7_c23
setsid nohup bash -c \
  'python3 problems/apn-permutations/dim7/scripts/c23_validate.py /tmp/apn7_c23 && python3 problems/apn-permutations/dim7/scripts/c23_measure.py /tmp/apn7_c23 && python3 problems/apn-permutations/dim7/scripts/c23_audit.py /tmp/apn7_c23' \
  > problems/apn-permutations/dim7/results/c23/pipeline.log 2>&1 < /dev/null &
c23_job_pid=$!
wait "$c23_job_pid"
```

Validation uses one process; measurements use six pinned single-thread engine
processes, three seeds × 20,000 target probes plus five calibration trees.
`results/c23/measurement_manifest.json` records jobs, statuses, commands,
CPU pins and hashes. Repeating `c23_measure.py` skips complete probe logs.
Each engine process is capped at 1,100 seconds; timings use three seconds.
The raw arithmetic estimates are independently audited by `c23_audit.py`.
NumPy is needed for the independent algebra checks and optional solution
invariants. It is not used by the C search.

`results/c23/decision.json` records **249.97 projected core-hours**, below the
1,500-hour threshold. The full-run driver verifies this gate and matching
validation/source/binary hashes before allowing a search. Start or resume:

```sh
setsid nohup python3 problems/apn-permutations/dim7/scripts/c23_run.py \
  resume /tmp/apn7_c23 --workers 12 \
  >> problems/apn-permutations/dim7/results/c23/full.log 2>&1 < /dev/null &
c23_job_pid=$!
wait "$c23_job_pid"
```

The manifest is `results/c23/full/manifest.json`; it records each output-value
prefix, status, cumulative attempted nodes, solutions, seconds, commands,
logs, and any child prefixes. Prefixes with `complete` status are skipped.
A capped unfinished prefix is partitioned one level deeper, and every child
is searched anew; repeated work affects timing only. Internal entries become
`complete` after all children complete. The initial frontier has at least
2,000 prefixes. An advisory lock prevents overlapping resume processes.
Completed-prefix transitions are appended to `full/journal.jsonl` with fsync.
Compact manifest snapshots use atomic replacement every 60 seconds and on
clean stop; resume replays the journal before skipping completed prefixes.
Binary/source changes require fresh
validation and measurements; this run must resume with its original binary.

To stop these workers cleanly, without touching other experiments:

```sh
touch problems/apn-permutations/dim7/results/c23/full/STOP
```

The scheduler checks within ten seconds. The resume command consumes the stop
file, retries interrupted entries, and skips completed entries. Process IDs in
manifests may be local to the execution namespace; prefer the stop file. The
retained shell above keeps that namespace alive on hosts that reap orphaned
processes. The ongoing manifest, journal and per-prefix gzip logs are intentionally
ignored by Git; the launch snapshot and reproduction instructions are tracked.

A DU=2 discovery immediately stops this run's other workers, saves the table,
and independently checks permutation, full DDT and commutation. Its aggregate
DDT and extended absolute Walsh spectra are compared with all APN power maps
in GF(128) using polynomial 131. Matching invariants are **not** a CCZ
equivalence certificate. A saved solution blocks automatic resume. A zero
result is reported only when every manifest prefix is `complete`.
