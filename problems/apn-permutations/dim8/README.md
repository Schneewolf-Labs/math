# Dimension 8, phase 0: measurements only

See the dated **Dim 8 phase 0** section in [../NOTES.md](../NOTES.md) for the
results, symmetry arguments, estimator limitations, and recommendation.
Nothing here proves nonexistence in class 22 or class 30.

## Build and reproduce

From the repository root, using GCC or Clang and Python's standard library:

```sh
cc -D_DEFAULT_SOURCE -O3 -std=gnu11 -Wall -Wextra -Werror \
  problems/apn-permutations/dim8/scripts/apn8_search.c -lm -o /tmp/apn8_search
setsid nohup python3 problems/apn-permutations/dim8/scripts/run_phase0.py \
  /tmp/apn8_search > problems/apn-permutations/dim8/logs/batch.log 2>&1 < /dev/null &
```

In an execution environment that destroys background processes when its shell
exits, retain the shell with `batch_pid=$!; wait "$batch_pid"` and poll that
command's session separately. The worker still runs under `setsid nohup`.
The batch uses at most eight single-threaded workers; each search has an explicit
time cap, at most 900 seconds. The class-22 random search is capped at 600 seconds.
The base batch records its exact command lines and source/binary hashes in
`logs/manifest.json`. It overwrites matching measurement logs when rerun.

After the base batch, run `run_phase0.py /tmp/apn8_search --extra` under the same
detached wrapper to reproduce the two additional probe seeds and complete
six-bit class-5 counts at levels 0 and 1. `benchmark.py /tmp/apn8_search` runs the
six sequential CPU-pinned speed measurements; use the same detached wrapper.
Then:

```sh
python3 problems/apn-permutations/dim8/scripts/verify_phase0.py /tmp/apn8_search \
  > problems/apn-permutations/dim8/logs/verification.json
python3 problems/apn-permutations/dim8/scripts/summarize.py
```

Raw probe logs may be gzip-compressed after completion. The verifier and summary
reader accept the checked-in `.jsonl.gz` logs and prefer fresh uncompressed logs
when reruns coexist with archives.
`summary.json` contains all unrounded statistics. The manifests identify the
commands actually run; some manual validation runs are also recorded in
`verification.json`.

## Search interface

```sh
/tmp/apn8_search --help
/tmp/apn8_search --n 6 --class 5 --sym 2 --max-nodes 100000
/tmp/apn8_search --n 8 --class 22 --sym 2 --prefix 1 --max-nodes 100000
/tmp/apn8_search --n 8 --class 30 --sym 2 --probes 10000 --seed 42
/tmp/apn8_search --n 8 --class 4 --a-blocks 0x175 --b-blocks 0x1fd --all
```

Built-in classes: n=6 numbers 1, 2, 3, 5, 15; n=8 numbers 2, 22, 30.
For any dimension 2 through 8, specify arbitrary invertible linear maps with
`--a-cols c0,...,c(n-1)` and optionally `--b-cols ...`, or specify direct sums
of companion blocks using polynomial bitmasks, including the leading bit.
The first block occupies the lowest coordinates. `3` is the one-dimensional
identity; `5` is the two-dimensional companion of X²+1. Omitting B sets B=A.
`--class` is a descriptive label when explicit matrices are supplied.

Every run begins with a JSON configuration containing the actual matrices,
orbit ordering, group size, seed, prefix, and optional hint. Representatives
are minimum orbit elements, ordered by cycle length and then numeric value.
The origin is fixed separately. A prefix lists the images of these successive
representatives. An invalid prefix exits with code 2; it is never silently
interpreted as an empty exhaustive search. Prefixes partition this normalized
tree, not the unnormalized space of all permutations.

`--sym 0` fixes only F(0)=0. Level 1 uses scalar F16 multiplication in class 22
and powers of B elsewhere. Level 2 uses all GL(2,16) in class 22, a commuting
288-element block group in class 30, and the invertible polynomials in B
elsewhere. Only output transformations are applied. The level-2 class-30 group
is not the full centralizer. See NOTES for exact descriptions and soundness.

The search stops at the first solution unless `--all` is set. `--max-nodes 0`
means unlimited nodes; a time limit still applies. The node cap applies to DFS;
probe runs use `--probes` and the time cap. `--seed` determines SplitMix64 random
choices. DFS is lexicographic unless `--random` is set. `--hint table,...`
canonicalizes a supplied table under the chosen output group and prioritizes
those values; it does not constrain the tree or bypass any checks. The DU=4
non-vacuity control explicitly uses this facility with a known construction.

DFS nodes count successfully accepted complete-orbit assignments, including
the root; rejected candidates count as attempts. Prefix runs count their
subtree root, excluding ancestors. Probe samples estimate that same node count
by `1 + b0 + b0*b1 + ...`, with uniform choice among all valid children.
Probe summaries' `nodes` and `max_depth` are DFS counters; use the individual
probe records for their depths. `complete: true` means exhaustive DFS completion.
No time-limited or first-solution run has that flag.

## Checks

The independent verifier reconstructs BBL companions, recomputes every partial
pair table from scratch for small reference trees, checks prefix partitioning,
and checks all saved six-bit class-5 tables plus the 256-entry DU=4 table using
the existing `apn_lib` full DDT. It independently counts GL(2,16) using
determinants. The C program also checks that each enumerated symmetry is
invertible and commutes with B.

AddressSanitizer and UndefinedBehaviorSanitizer smoke runs used:

```sh
cc -D_DEFAULT_SOURCE -O1 -g -std=gnu11 -Wall -Wextra -Werror \
  -fsanitize=address,undefined -fno-omit-frame-pointer \
  problems/apn-permutations/dim8/scripts/apn8_search.c -lm -o /tmp/apn8_search_san
ASAN_OPTIONS=detect_leaks=0 /tmp/apn8_search_san --n 6 --class 5 --max-nodes 50000
ASAN_OPTIONS=detect_leaks=0 /tmp/apn8_search_san --n 8 --class 22 --probes 100
ASAN_OPTIONS=detect_leaks=0 /tmp/apn8_search_san --n 8 --class 30 --max-nodes 10000
```

LeakSanitizer is disabled because the execution environment uses ptrace, which
it does not support. The address/undefined-behavior checks passed.

## Class 30 phase 1

See **Class 30 phase 1** in NOTES for coverage arguments, the completed five-bit
classification, and the discrepancy in the requested eight-bit DU≤4 control.
The supplied involution forces DU≥6 by an orbit-pair capacity check. The saved
successful eight-bit preset control has DU=6, independently verified.

```sh
cc -O3 -std=c11 -Wall -Wextra -Werror \
  problems/apn-permutations/dim8/scripts/apn5_classify.c -o /tmp/apn5_classify
setsid nohup python3 problems/apn-permutations/dim8/scripts/run_classification.py \
  /tmp/apn5_classify > /tmp/apn5-classify.log 2>&1 < /dev/null &
# Retain/poll the shell as described above if the execution host requires it.
# After its eight bounded workers finish:
python3 problems/apn-permutations/dim8/scripts/verify_classification.py /tmp/apn5_classify
python3 problems/apn-permutations/dim8/scripts/build_phase1_cases.py
cc -D_DEFAULT_SOURCE -O3 -std=gnu11 -Wall -Wextra -Werror \
  problems/apn-permutations/dim8/scripts/apn8_search.c -lm -o /tmp/apn8_search
python3 problems/apn-permutations/dim8/scripts/verify_phase1.py /tmp/apn8_search
python3 problems/apn-permutations/dim8/scripts/check_orbit_capacity.py
/tmp/apn8_search --n 6 --class 14 --sym 3 --quotient-order \
  --fixed-values 0,3,12,48,15,60,63,51 --all
setsid nohup python3 problems/apn-permutations/dim8/scripts/measure_phase1.py \
  /tmp/apn8_search > /tmp/apn8-phase1-measure.log 2>&1 < /dev/null &
```

The classifier's arguments are `n seconds [prefix_csv [frontier_depth]]`.
`n equiv normalized_target_csv candidate_csv` performs an exact affine test
against a greedily output-normalized target. Classification representatives
are exact canonical tables. Every completed prefix is required before the
case builder accepts the classification. Re-running scripts replaces their
own matching files in `phase1/`.

`--fixed-values` gives one output per fixed input in increasing numeric order,
including F(0)=0. The preset must be APN even when the full-map DU bound is
relaxed. It validates all pairs and preserves the full preset during
rollback. `--prefix` then addresses remaining orbit representatives.
`--sym 3` enables the full output restriction kernel for n=6 class 14 and n=8
class 30. `--quotient-order` groups involution orbits by x+Ax; its ordering is
included in the configuration. No input-kernel reduction is implemented.

The [dimension-7 phase](../dim7/README.md) extends `--sym 3` to n=7 by exact
binary elimination and enumeration of the restriction kernel (algebra nullity
at most 18). `--grouped-order` supports arbitrary invertible A, sorting by the
minimum of x+Ax over each orbit; `--span-order` additionally sorts equal-length
orbits by their binary span dimension. Both flags change visitation only.
The n=7 full kernel can have 181,440 elements. Existing n=6/n=8 groups and the
involution-only contract of `--quotient-order` are unchanged.

The measurement driver chooses 100 indexed triples uniformly without
replacement, uses 20,000 probes per case, and records raw compressed probes,
commands, hashes, arithmetic means, depth ranges, and CPU-pinned DFS timings.
The combined mode additionally calibrates throughput on its largest sampled
case, alongside the 10th/50th/90th-percentile cases.
Pass a final `3` to measure output-kernel symmetry into `phase1/kernel/`.
Pass `0 --quotient-order` or `3 --quotient-order` for grouped orbit order,
writing into `phase1/quotient/` or `phase1/kernel_quotient/`. After all four
modes finish, `summarize_phase1.py` independently audits every raw probe and
recomputes the projections in `phase1/summary.json`.
`run_relaxed_control.py /tmp/apn8_search` reproduces the separate DU=6/8
positive controls; run it under the same detached wrapper.
Each engine run is capped at 1,100 seconds; there are eight worker processes.
The relaxed positive-control runner is separate from the APN measurements.
