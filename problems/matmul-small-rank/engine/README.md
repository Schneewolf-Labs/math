# Hybrid native F₂ flip-graph engine

> **Engine portfolio: which engine to use.** No single engine is best on
> every format, so two are kept:
>
> | Use for | Engine | Where |
> |---|---|---|
> | ⟨4,4,4⟩ (rank 47 over F₂) | old "Claude" engine | main@`2260d72`, `engine/fg.c` before this branch |
> | dimension-5 formats (⟨2,5,5⟩, ⟨3,5,5⟩, …) and `--init` starts | this hybrid engine | `engine/fg.c` on this branch |
>
> The Claude engine reached ⟨4,4,4⟩ = 47 on 9/12 seeds (300 s) but plateaus on
> dimension-5 formats (e.g. ⟨2,5,5⟩ 47–50 vs record 40, ⟨3,5,5⟩ 73–75 vs 58);
> changing its restart or plus-max settings did not help, and the cause is
> undiagnosed. The hybrid reaches ⟨2,5,5⟩ = 40 (2/3 seeds, 60 s), but its
> grafted restarts did **not** recover ⟨4,4,4⟩ = 47 (0/4 at 120 s, all at 49).
> See `../NOTES.md` (2026-12-01 entries). To build the old engine:
>
> ```sh
> git show 2260d72:problems/matmul-small-rank/engine/fg.c > /tmp/fg_claude.c
> gcc -std=c11 -O3 -march=native -o fg_claude /tmp/fg_claude.c
> ./fg_claude --format 4 4 4 --target 47 --seed 4 --time-limit 120 --out x.json
> ```
>
> (The old engine's own defaults are `--plus-after 1000 --restart-after 2e7`;
> its Makefile is at `git show 2260d72:problems/matmul-small-rank/engine/Makefile`.)
> Checked 2026-12-01: this build and command print
> `RESULT format=4x4x4 rank=47 target=47 reached=1 flips=104857931`, the same
> flip count as `../runs/4x4x4_r47_f2.json`.

The base is the Codex engine from `engine-codex` commit `253582b`: SplitMix64,
stable term slots, intrusive factor groups, incremental dependency reductions,
and its original search defaults. This branch adds Claude-style restarts,
validated initial schemes, dead-end recovery, and scheme composition. It keeps
main's CLI/output contract. GCC/C11/libc build the engine; the Python tools use
only the standard library.

```sh
cd problems/matmul-small-rank/engine
make                         # native -O3 build
make fg-portable              # portable CI build
make check                    # selftest, CLI/oracle and composition tests
make sanitize                 # ASan + UBSan selftest and CLI/oracle tests
./fg --format 2 5 5 --target 40 --seed 1 --time-limit 60 --out scheme.json --quiet
python3 check_output.py scheme.json
```

## CLI and compatibility

```text
fg --format N M P --target R --seed S [--time-limit SEC] [--max-flips F]
   [--plus-after K] [--plus-max D] [--restart-after N] [--path-limit L]
   [--check-every C] [--init FILE.json] [--out FILE.json] [--quiet]
fg --selftest
```

The last stdout line on a normal search finish is:

```text
RESULT format=NxMxP rank=<r> target=<R> reached=<0|1> flips=<n> seconds=<t>
```

As on main, exit 0 means a normal finish, including a missed target; 2 means
invalid arguments or init; 3 means an output error; 4 means an internal invariant
failure. `--out` always writes the global lowest-rank scheme on a normal finish,
including on timeout. An invalid init is rejected before opening the output.
An already-reached target is still validated, then returns without a flip.
Zero time/flip budgets mean unlimited, as on main, unlike the original Codex
CLI where zero meant no search and an unsuccessful search exited 2.

JSON retains `format`, `rank`, `ring: "F2"`, `terms`, and `meta`. Each term has
U (n×m), V (m×p), and W (n×p), with W indexed like C, **not transposed**.
Metadata retains `reached`, `success`, `reached_rank`, `seed`, `flips`,
`steps_total`, `history` (rank/flips/seconds of each global improvement),
`plus`, `reductions`, `zero_drops`, `restarts`, `isolated_escapes`, `dead_end`,
`invariant_checks`, option values, `argv`, `git_commit`, `method`, and `tool`.
The Codex `path_resets` counter and the `init` filename are also recorded.
`git_commit` is the runtime working directory's HEAD, as on main; benchmark
receipts additionally pin the engine commit and binary SHA-256.

| Option | Default | Meaning |
|---|---:|---|
| `--plus-after K` | 5000 | Plus after K flips without a rank decrease; 0 disables scheduled plus transitions. |
| `--plus-max D` | 1 | Scheduled plus allowed while rank < current restart's best rank + D; 0 is treated as 1, as on main. |
| `--restart-after N` | **0** | Restart from the initial scheme after N flips without a new best level in this restart. 0 disables timed restarts. |
| `--path-limit L` | 1000000 | Reload the best scheme of this restart after L flips without a new level. 0 disables. |
| `--check-every C` | 10000 | Full Brent tensor check interval in flips; 0 disables periodic checks only. |
| `--max-flips F` | 0 | Total completed flip budget across all restarts; 0 means unlimited. |
| `--time-limit SEC` | 0 | Total monotonic wall-time budget across all restarts; 0 means unlimited. |

The plus/path/check defaults preserve the Codex search policy, rather than
main's 1000/0/1000000. A path reset does **not** reset the restart timer.
Each restart resets its local best level and stagnation counters, preserves the
PRNG stream and cumulative statistics, and retains the global best certificate.
The clock is checked on every loop iteration, including dead-end recovery.
The final validation can add a small time overrun. Fixed flip budgets and seeds
are deterministic apart from timing/provenance fields; wall-time cutoffs depend
on machine load.

At a dead end the engine uses a plus when enabled, otherwise restarts even if
`--restart-after 0`. If the initial scheme itself is isolated, a restart cannot
escape it, so an emergency plus is allowed even with `--plus-after 0`.
Dead-end plus transitions bypass the scheduled plus ceiling. The only genuinely
immobile case is a rank-one initial scheme; it returns with `meta.dead_end=true`
if asked for a smaller rank. Ordinary isolated schemes no longer terminate the
search prematurely.

Targets are integers in 0..512 (the Codex bound); seeds and flip intervals are
unsigned 64-bit integers. The native representation accepts positive dimensions with n·m, m·p, n·p ≤ 64
(including rectangular dimensions above 8). The Codex fixed storage is retained:
init rank ≤ 512 and live rank ≤ 513. `--plus-max` is also bounded by this live
capacity. Inputs must be under 8 MiB with JSON nesting at most 64; matrices must
have exactly the declared shapes, integer 0/1 coefficients, and nonzero factors.

## Initial schemes and composition

`--init FILE.json` reads this same schema, checks the format against `--format`,
rank against term count, F2 ring, matrix shapes and coefficients, then checks
**every Brent equation modulo 2** using the full tensor. Invalid, corrupted,
truncated and mismatched schemes are refused even when the target is already
met. Restarts reload this scheme rather than the standard one. Metadata and
unknown fields are ignored after JSON syntax validation.

`combine.py` checks both inputs and **every output** using the independent
`scheme_io.brent_failures(..., modulus=2)` oracle from `../scripts` before
writing anything. Direct sum concatenates terms after embedding factors with
the appropriate row/column offsets; unsplit dimensions must agree. Tensor
product takes pairwise Kronecker products of U, V and W, consistently ordering
paired row, inner, and column indices. Rank adds or multiplies respectively.
It can produce schemes larger than the native engine's limits.

```sh
# <2,2,5> + <2,3,5> = <2,5,5>, splitting the inner dimension:
python3 combine.py direct-sum --axis m a_225.json b_235.json --out start_255.json
# --axis n splits rows; --axis p splits columns.
./fg --format 2 5 5 --target 40 --seed 1 --init start_255.json \
  --restart-after 20000000 --time-limit 60 --out improved.json

# Strassen tensor Strassen: <4,4,4>, rank 49:
python3 combine.py tensor ../runs/2x2x2_r7_f2.json ../runs/2x2x2_r7_f2.json --out start_444.json
./fg --format 4 4 4 --target 47 --seed 1 --init start_444.json \
  --restart-after 20000000 --time-limit 120 --out improved_444.json
```

## Importing catalogue schemes (`import_fmm.py`)

`import_fmm.py FORMAT --out F2.json [--out-int INT.json] [--cache fmm_cache] [--param l=1]`
downloads `https://fmm.univ-lille.fr/FORMAT_tensor.mpl.bz2` (or reads it from the
cache directory, which is gitignored) and parses `Tensor:=TriadSet([...])` with a
small parser for integer/rational expressions. It does not evaluate Maple. It
checks the declared A, B, C shapes (C is p×n). Then it tries the
conventions "C as given" (W = Z) and "C transposed" (W = Zᵀ) with the **exact**
Brent check over Q (Fractions, `scheme_io.brent_failures`). Exactly one must
pass, or the import fails. The cyclic variants (Y,Z,Xᵀ) and (Z,X,Yᵀ) are tried
only as a fallback. For square formats they always pass by cyclic symmetry, and
for rectangular formats the shapes rule them out. The F₂ reduction is allowed
only when no coefficient has an even denominator (a/b ↦ a·b⁻¹ = a mod 2). If one
does, the import exits 3 with "not reducible mod 2". The F₂ scheme is re-checked
mod 2 before writing. Metadata records the source URL, sha256, convention,
rank, `ring: F2`, and `reduced_from: Z|Q`. `--out-int` writes the exact Int
scheme when every coefficient is an integer, ready for `../scripts/to_lean.py`.
Tests: `python3 test_import_fmm.py` (offline, embedded Strassen snippet).

Results (2026-12-01). Every catalogue file used the "C transposed" convention
(W = Zᵀ, as its own Maple check line says). "C as given" failed on square
formats and had a shape mismatch on rectangular ones.

| format | rank | exact Brent over Q | convention | reducible mod 2 | F₂ check | file |
|---|---|---|---|---|---|---|
| 2x4x5 | 32 | pass | C transposed | **no**: coefficients ±1/2 | — | — |
| 2x5x5 | 40 | pass | C transposed | yes (integer) | 0 failures | `fmm_init/2x5x5.json` |
| 3x4x5 | 47 | pass | C transposed | yes (integer) | 0 failures | `fmm_init/3x4x5.json` |
| 3x5x5 | 58 | pass | C transposed | yes (integer) | 0 failures | `fmm_init/3x5x5.json` |
| 4x4x5 | 61 | pass | C transposed | yes (integer) | 0 failures | `fmm_init/4x4x5.json` |
| 4x5x5 | 76 | pass | C transposed | yes (integer) | 0 failures | `fmm_init/4x5x5.json` |
| 5x5x5 | 93 | pass | C transposed | yes (integer) | 0 failures | `fmm_init/5x5x5.json` |
| 4x4x4 | 48 | pass | C transposed | **no**: ±1/2, ±1/4, ±1/8 | — | — |
| 3x3x3 | 23 | not checked as given: symbolic parameter `l` (±l, ±1/l) | — | — | — | — |
| 3x3x3, `--param l=1` | 23 | pass | C transposed | yes (integer after l=1) | 0 failures | `fmm_init/3x3x3_l1.json` |

The integer schemes also pass the exact check as Int JSON (`--out-int`). The
catalogue's 4x4x5 rank-61 scheme loads into the engine as a valid start:
`./fg --format 4 4 5 --target 61 --seed 1 --init fmm_init/4x4x5.json --time-limit 5 --out /tmp/x.json`
prints `RESULT format=4x4x5 rank=61 target=61 reached=1 flips=0 ...`.

## Search and validation

Each term uses three 64-bit masks with U bit i·m+k, V bit k·p+j, W bit i·p+j.
The sampler picks an eligible factor group uniformly, then an ordered pair
uniformly within that group. It is not uniform over all flips. Dependency
reduction scans up to **65** members: a 65th vector in a 64-dimensional space
must depend on earlier independent vectors, so the combination still fits
64 bits. Dirty groups are drained after each flip. Zero-factor terms are removed.

The identities over F₂ are:

- Flip: a⊗b⊗c + a⊗b′⊗c′ → a⊗(b+b′)⊗c + a⊗b′⊗(c+c′).
- Reduction: if bₜ = Σ bⱼ among terms sharing a, delete term t and add cₜ to each cⱼ.
- Plus: a⊗b⊗c + a′⊗b′⊗c′ → a⊗(b+b′)⊗c + a⊗b′⊗(c+c′) + (a+a′)⊗b′⊗c′.

These are the Kauers–Moosbauer flip/reduction and Arai–Ichikawa–Hukushima plus
moves already implemented by the base engine. Cyclic factor positions are used;
a plus requires different factors at all three positions and is not immediately
reduced away. There is a single walk, no multi-scheme pool or look-ahead.

The internal full-tensor check uses the Brent RHS independently of the initial
scheme. It runs at initialization, restart, each new local level, periodically,
and on both the final current state and saved best. `check_output.py` is the
independent scalar/list Brent checker for emitted JSON. Unlike main's former
engine, the executable itself uses one full-tensor checker; independent checking
is provided by this Python tool and the test suite.

Selftest covers all 96 single-bit corruptions of standard <2,2,2>, one million
<3,3,3> flips with reductions and plus transitions, tensor and bucket checks,
rectangular formats and bit 63, <2,2,2>→7, acceptance/rejection through the init
JSON reader, and four restarts retaining the global rank-7 best. It takes about
0.10 s in the portable release build (0.38 s under ASan/UBSan), well under 30 s.
CLI tests exercise deterministic trajectories, every exposed limit, schema and
corruption rejection, init round trips, dead-end escape, and restart timing even
with shorter path resets. Five composition tests cover all axes, rectangular
Kronecker layout, Strassen⊗Strassen rank 49, rejection, and composition→init.
CI runs the portable build, selftest and both Python suites. `make sanitize`
disables LeakSanitizer for traced environments; ASan/UBSan remain enabled.
`./scripts/verify_lean.sh` passed: 1,953 constants checked, no sorry/admit or
custom/nonstandard axioms.

## Short diagnosis of the dimension-5 plateau

The former engine does truncate reduction groups at 64 members, but this does
**not** explain these dimension-5 results: all factor spaces here have dimension
at most 25, so any first 26 vectors already contain a dependency. In particular,
<2,5,5> with plus-max 1 never even has 64 live terms. Both engines sample a
uniform active group then an ordered member pair, so that high-level sampling
policy also agrees. Concrete differences are the PRNG, term/group order after
updates, reduction traversal order, and Codex's one-million-flip best-scheme
path resets versus main's default of none. These change the walk and its basin
of attraction; attributing the performance gap to one requires controlled
ablations. This inspection found no demonstrated dimension-5 correctness bug.

## Hybrid measurements

The implementation is committed before running the requested measurements.
Reproduce with at most four concurrent searches (allowed range 1–8):

```sh
make -B fg
python3 benchmark_hybrid.py --workers 4 --out measurements/hybrid
```

The suite is <2,5,5>→40, seeds 1–3, 60 s, restart-after 0; and <4,4,4>→47,
seeds 1–4, 120 s, restart-after 20000000. All other search options use the
Codex defaults above. The flip budget is explicitly unlimited so it cannot
truncate a time-limited trial. Each trial saves its JSON, RESULT log and
`check_output.py` log; `summary.json` records exact commands, engine commit,
binary hash, counters, wall time and certificate hashes. The target ends a
successful run early. This shared host has no CPU affinity reservations.

Measured on 2026-12-01 on an AMD Ryzen 9 7900 (12 cores / 24 threads),
GCC 11.4.0, with `-std=c11 -O3 -march=native -Wall -Wextra
-Wno-unused-parameter`. The measured implementation commit is `c9e4b77`; no
engine source or binary changes were made during the trials. Results and
validation receipts are committed under `measurements/hybrid/`. Historical
Claude/Codex results supplied with the task describe different implementations
and are not measurements of this hybrid.

| Format → target | Seed | Restart after | Rank | Seconds | Flips | Restarts | Brent failures |
|---|---:|---:|---:|---:|---:|---:|---:|
| 2×5×5 → 40 | 1 | 0 | 40 | 14.362 | 137229506 | 0 | 0 |
| 2×5×5 → 40 | 2 | 0 | 44 | 60.000 | 551549686 | 0 | 0 |
| 2×5×5 → 40 | 3 | 0 | 40 | 5.403 | 53467285 | 0 | 0 |
| 4×4×4 → 47 | 1 | 20000000 | 49 | 120.000 | 1492351170 | 54 | 0 |
| 4×4×4 → 47 | 2 | 20000000 | 49 | 120.000 | 1454540377 | 52 | 0 |
| 4×4×4 → 47 | 3 | 20000000 | 49 | 120.000 | 1462336632 | 53 | 0 |
| 4×4×4 → 47 | 4 | 20000000 | 49 | 120.000 | 1478237271 | 48 | 0 |

Outcome: **2/3** reached rank 40 on <2,5,5>; **0/4** reached rank 47 on
<4,4,4>. All seven certificates passed `check_output.py` with **0 failures**.
The seed-2 <2,5,5> miss used its full 60 seconds; this is a shorter budget than
the supplied 120-second Codex comparison. Restarts ran 48–54 times in the
<4,4,4> trials, but these samples provide no evidence that the hybrid reproduces
Claude's rank-47 success rate. No performance claim is inferred from these
small samples. [summary.json](measurements/hybrid/summary.json) holds the exact
receipts; [tests.log](measurements/hybrid/tests.log) and
[lean.log](measurements/hybrid/lean.log) record the verification gates.
