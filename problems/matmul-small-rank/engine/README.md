# Native F₂ flip-graph engine

Build and check from the repository root:

```sh
make -C problems/matmul-small-rank/engine
problems/matmul-small-rank/engine/fg --selftest
```

GCC, C11 and libc are sufficient. The default build uses `-O3 -march=native`;
override `CFLAGS` for a portable binary. The existing Python search, lifting,
JSON-to-Lean exporter and Lean sources are unchanged.

## CLI

```sh
cd problems/matmul-small-rank/engine
./fg --format 3 3 3 --target 23 --seed 1 --time-limit 30 \
  --max-flips 1000000000 --plus-after 5000 --out scheme.json --quiet
python3 check_output.py scheme.json
```

`--format`, `--target` and `--seed` are required. Dimensions are integers in
1..8, target is in 0..512, and seed/budgets are unsigned 64-bit decimal integers.
Defaults: one billion flips, plus after 5,000 flips without a rank decrease,
no wall-time limit. `--plus-after 0` disables plus transitions. A zero flip or
time budget returns the standard scheme. The initial rank is N·M·P.

The engine keeps the lowest-rank scheme seen. It always writes that scheme
when `--out` is supplied, including on timeout; `meta.reached` (also
`meta.success`) says whether the target was met. Exit status is 0 for a reached
target, 2 for an exhausted budget or a state without a legal move, and 1 for an
error. `--quiet` suppresses rank progress. The last stdout line is always:

```text
RESULT format=NxMxP rank=<r> target=<R> reached=<0|1> flips=<n> seconds=<t>
```

`flips` counts completed flips, excluding reductions, plus transitions and
path resets. Seconds measure the search, including invariant checks, excluding
JSON writing. Limits use a monotonic wall clock checked at each move; the last
move and final validation can cause a small overrun. An already-reached target
stops immediately. A fixed seed and flip budget reproduce the same terms and
move counts: the PRNG is SplitMix64, all traversal orders are deterministic,
and bounded sampling uses rejection to avoid modulo bias. Wall-time-limited
runs necessarily may stop at different positions under different machine loads;
elapsed-time metadata is never bit-for-bit reproducible.

## Representation and search

Each term holds three `uint64_t` masks. Bits are row-major: U[i·m+k], V[k·p+j],
W[i·p+j]. **W has shape n×p and is indexed like C**, with no transpose.
The output uses precisely the existing `format/rank/ring/terms/meta` schema.

Separate hash maps for U, V and W map factor values to intrusive lists of
stable term slots. A dense list of groups containing at least two terms makes
candidate selection immediate. A flip samples a group uniformly and then an
ordered pair uniformly within that group. This is a different sampling policy
from Python's term/position rejection sampler and is not uniform over all flips.
Membership updates are incremental. Dirty groups trigger dependency checks
only where a change could permit a reduction. Gaussian elimination tracks
combinations of up to 64 independent vectors; a 65th is necessarily dependent.
Zero factors are removed.

The following identities, and their cyclic permutations, preserve the tensor
over F₂ (`⊗` denotes the tensor product; `+` is XOR):

* Flip: `a⊗b⊗c + a⊗b'⊗c' → a⊗(b+b')⊗c + a⊗b'⊗(c'+c)`.
* Reduction: among terms with common `a`, if `b_t = Σ_{j∈J} b_j`,
  replace `c_j` by `c_j+c_t` for each `j∈J` and delete term t.
* Plus: `a⊗b⊗c + a'⊗b'⊗c' → a⊗(b+b')⊗c + a⊗b'⊗(c+c') + (a+a')⊗b'⊗c'`.
  The two input terms must differ in all three factors.

Flips and reductions follow [Kauers–Moosbauer, Definitions 2/4 and Proposition 3](https://arxiv.org/abs/2212.01175).
Plus transitions follow [Arai–Ichikawa–Hukushima, Definition 4.1](https://arxiv.org/abs/2312.16960).
As in the Python implementation, a plus is not immediately reduced away.

The walk can rise to one level above the best rank. After one million flips
without a new best it reloads the best certificate and continues with the same
PRNG stream. There is one saved scheme, not a large population. No lookahead,
edge constraints, integer lifting, parallelism or optimality proof is built
into this executable. F₂ correctness does not imply the same coefficients
work over integers or that a scheme has an integer lift.

## Correctness checks

The internal checker computes the complete tensor into one W mask per (U,V)
coefficient and compares every entry with an independently constructed Brent
right-hand side. It runs every 10,000 flips, at every new best rank and at exit
(both on the saved result and current walk). The identities above preserve the
invariant on every move; periodic checks detect implementation errors.

`--selftest` rejects all 96 possible single-bit corruptions of the standard
2×2×2 scheme, performs one million 3×3×3 flips with reductions and 2,000 plus
transitions, and checks the complete invariant and bucket structure every
10,000 flips. Its first 3,000 flips are additionally checked individually,
before and after reductions. It finds rank 7 from the standard 2×2×2 scheme
and exercises rectangular formats, the singleton format and bit 63.
`check_output.py` independently uses `scheme_io.brent_failures(..., modulus=2)`
on list-valued JSON, also checking shapes, rank, ring and binary coefficients.

Observed selftest output on 2026-12-01 (release build):

```text
[1] standard <2,2,2> accepted; all 96 single-bit corruptions rejected
[2] <3,3,3>: 1000000 flips, 1974 reductions, 2000 plus; full invariant and buckets every 10000 flips: OK
[3] <2,2,2>: rank 7 after 106 flips; full Brent invariant: OK
[4] rectangular formats, singleton and 64-bit boundary: OK
selftest PASSED in 0.092s
```

Additional verification performed in this session:

* `python3 test_cli.py`: deterministic fixed-budget output, strict budget
  handling, already-reached targets, invalid arguments, independent rejection
  of corrupted JSON, rectangular formats and a 64-bit factor all passed.
  CI runs this alongside the native selftest.
* AddressSanitizer + UndefinedBehaviorSanitizer: the complete selftest passed
  in 0.359 s, and an 8×8×8 run with 100,000 flips and frequent plus transitions
  passed. Build: `gcc -O1 -g -std=c11 -Wall -Wextra -Wpedantic
  -fsanitize=address,undefined fg.c -o fg-sanitize`. Runs used
  `ASAN_OPTIONS=detect_leaks=0`: LeakSanitizer cannot operate under this
  environment's tracing; address and undefined-behavior checks remained enabled.
* `./scripts/verify_lean.sh` passed from the initially empty `.lake`: 13
  modules built; the gate checked 1,489 constants, with no sorry/admit, custom
  axioms or nonstandard axiom dependencies.
* The unchanged `lift.py` lifted the native rank-7 certificate to integers.
  The unchanged `to_lean.py`, directed into `engine/scratch/` with `--root`
  and `--no-import`, exported that F₂ certificate, its integer lift, and the
  native 3×3×4 rank-29 seed-4 certificate. All three generated files passed
  `lake env lean`. This checks exporter compatibility and rectangular W
  indexing; the other benchmark certificates were checked by the independent
  Python oracle, not individually certified in Lean.

## Measurements

Measured on 2026-12-01, AMD Ryzen 9 7900 (12 cores / 24 hardware threads),
Linux x86-64, GCC 11.4.0, Python 3.10.12. The engine was committed first as
`82ddadd` and its source and release binary were unchanged during measurement.
Build flags were the Makefile defaults. The host was shared and processes
were not pinned. Raw runs were sequential; seed surveys used at most four
search processes (three for 4×4×4). All searches used `--plus-after 5000`,
the one-million-flip path limit and the 10,000-flip invariant-check interval.

| Engine / measurement | Format → target | Seeds | Time limit per seed | Successes | Median time among successes | Flips/s | Best rank |
|---|---|---|---|---|---|---|---|
| C raw speed | 3×3×3 → 0 | 1 | 20 s | — | — | 13,999,668 | 23 |
| C raw speed | 4×4×4 → 0 | 1 | 20 s | — | — | 14,163,811 | 52 |
| C search | 3×3×3 → 23 | 1–20 | 30 s | 20/20 | 0.006421 s | 10,744,292 | 23 |
| C search | 3×3×4 → 29 | 1–10 | 60 s | 8/10 | 1.172778 s | 12,539,133 | 29 |
| C search | 4×4×4 → 47 | 1–3 | 120 s | 0/3 | — | 16,604,059 | 49 |
| Python reference | 3×3×3 → 23 | 1–20 | 30 s | 20/20 | 0.475 s | 192,125 | 23 |

The flips/s entries for seed surveys are medians of each run's
`flips / seconds`; raw entries are the single run's rate. Target 0 forces
the raw runs to use the full time limit. Rates include invariant checks,
reductions, plus transitions and path resets, while the numerator counts
only flips. C's median throughput on the same 20 3×3×3 seeds was about
**56× Python's**. The PRNG and flip-sampling policies differ, so matching seed
numbers do not produce identical walks. Python's own elapsed metadata is
rounded to milliseconds; C records nanosecond-scale decimal precision.

The 3×3×4 misses were seeds 2 and 5, both rank 30 at 60 seconds. In the full
120-second 4×4×4 trials, seeds 1, 2 and 3 finished at ranks **49, 52 and 51**,
respectively. Rank 47 was not reached. These are short trials of a single
saved-scheme search, with no claim of optimality or a new record.

All **55 benchmark outputs**, including misses and raw-run certificates, plus
the rank-7 selftest certificate, passed `check_output.py` with **0 failures**.
The JSON certificates, stdout logs and checker logs are in `measurements/`.
[summary.json](measurements/summary.json) records every seed, command, elapsed
time, flip count, output SHA-256 and the tested engine commit/binary SHA-256.
It also records process wall time separately from the engine's own timing.

Reproduce the bounded suite (at most four search processes):

```sh
python3 benchmark.py --workers 4 --out scratch/bench
```

`--only raw|native333|native334|native444|python333` reruns one group in an
existing output directory. The script runs `check_output.py` on every output
and treats unexpected exits, failed checks or overruns of its outer timeout
as errors. Native long runs explicitly use `--max-flips 10000000000`, so
their time limits bind. The original 3×3×3 survey used one billion flips,
which was far above all successful counts; exact arguments are in the
receipts. An initial billion-flip cap bound too early on the longer trials;
the committed 60/120-second results replace those trials with full-budget
runs. Both committed raw-speed measurements were then repeated sequentially.
