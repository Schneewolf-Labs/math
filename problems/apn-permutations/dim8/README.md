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
