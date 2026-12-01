# fg: native flip-graph search over F₂

A C11 engine (libc only) that works alongside `../scripts/flipgraph.py`. It writes the same JSON schema as `../runs/*_f2.json`, so `lift.py`, `to_lean.py` and the Lean checker work on its output unchanged.

```bash
cd problems/matmul-small-rank/engine
make                    # builds ./fg (gcc -std=c11 -O3 -march=native); `make fg-portable` drops -march=native
./fg --selftest         # < 1 s; exit 0 on success
./fg --format 3 3 3 --target 23 --seed 1 --time-limit 30 --out x.json --quiet
python3 check_output.py x.json      # scheme_io.brent_failures(..., modulus=2) must report 0
```

## CLI

```
fg --format N M P --target R --seed S [--time-limit SEC] [--max-flips F]
   [--plus-after K] [--plus-max D] [--restart-after N] [--path-limit L]
   [--check-every C] [--out FILE.json] [--quiet]
fg --selftest
```

- The search stops when rank ≤ R, when the time limit is hit, or when the total flip budget is used up.
- The last stdout line is always `RESULT format=NxMxP rank=<r> target=<R> reached=<0|1> flips=<n> seconds=<t>`.
- Exit code 0 means a normal finish, whether or not the target was reached. 2 is a usage error. 4 means an internal invariant failure; this should never happen, and no JSON is written in that case.
- **`--out` is always written** when given. It holds the lowest-rank scheme found, and `meta.reached` / `meta.success` tell you whether it reached the target. Other meta keys: `seed`, `steps_total` (= `flips`), `history` (the flip count and seconds at which each new best rank was reached), `plus`, `reductions`, `restarts`, `invariant_checks`, `argv`, `git_commit`, `tool`.
- The engine is deterministic for a given seed and set of arguments. It uses xoshiro256** seeded by splitmix64(S). `--time-limit` only decides where the trajectory is cut off, not the trajectory itself.
- Limits: each factor matrix can have at most 64 entries (n·m, m·p, n·p ≤ 64), which covers everything up to ⟨8,8,8⟩.

| option | default | meaning |
|---|---|---|
| `--plus-after K` | 1000 | [AIH] plus transition after K flips without a reduction. 0 turns it off. |
| `--plus-max D` | 1 | Plus transitions are allowed only while rank < (best rank of this restart) + D. |
| `--restart-after N` | 2·10⁷ | Restart from the standard scheme after N flips without a new best level in the current restart. The global best is kept. 0 turns it off. |
| `--path-limit L` | 0 (off) | [KM] Alg. 1/2 with pool size 1: go back to the saved scheme of the current level after L flips without progress. |
| `--check-every C` | 10⁶ | Period of the full-tensor invariant check, in flips. |

## Design

- **Representation.** Each term is three `uint64` bitmasks, packed exactly as in `scheme_io.py` and the Lean files: U bit i·m+k, V bit k·p+j, W bit i·p+j. **W is indexed like C and is not transposed.**
- **Flip sampling.**
  - Each position (U, V, W) has its own open-addressing hash map (linear probing, backward-shift deletion). It maps a factor value to a bucket of term indices; each term stores its bucket id and its slot in the bucket.
  - Buckets with ≥ 2 members sit in an "active" list. Following the implementation notes in [KM], a random flip is drawn in O(1) with no rejection: pick an active bucket uniformly, then an ordered pair of distinct members uniformly.
  - This is uniform over buckets, not over flips. It is a deliberate simplification.
- **Reductions.**
  - After each flip, every bucket that contains either touched term is pushed on a dirty stack.
  - Each dirty bucket is tested for the general [KM] Prop. 3 reduction: the members share a factor x, and their factors in a second position are linearly dependent over F₂. This uses Gaussian elimination with combination tracking, on up to 64 members.
  - A term whose factor becomes 0 is dropped.
- **Invariant (checker 1).**
  - The full tensor Σ u⊗v⊗w is stored as n·m·m·p words of W-bits. It is compared with the matmul tensor, which is built from the Brent right-hand side [k=k' ∧ i=i' ∧ j=j'] and not from the standard scheme.
  - The check also rejects zero factors and out-of-range bits.
  - It runs at the start, at every new best level, every `--check-every` flips, and on the final scheme.
- **Checker 2.** A naive, independent Brent-equation loop over unpacked 0/1 matrices, the same unpacking the JSON writer uses. It runs on the final scheme before anything is written.
- **Selftest.**
  - (a) Every single-bit corruption (8849 in total) of standard and walked valid ⟨2,2,2⟩, ⟨3,3,3⟩, ⟨2,3,4⟩ and ⟨4,4,4⟩ schemes must be rejected by both checkers. On ⟨4,4,4⟩ only checker 1 runs.
  - (b) 10⁶ random moves on ⟨3,3,3⟩ (flips, reductions, and a plus transition every 1000 moves). The full invariant and the hash-map/bucket structure are re-checked every 10⁴ moves, and checker 2 every 10⁵.
  - (c) The search must find ⟨2,2,2⟩ rank 7.
  - Mutation check (done by hand during development): five injected bugs all make the selftest fail. They were a wrong flip partner, a reduction without the update, a wrong plus transition, a transposed target and a stale index after removal.

## Move set

- **Flip** ([KM] M. Kauers, J. Moosbauer, arXiv:2212.01175, Def. 4): x⊗y⊗z + x⊗y'⊗z' → x⊗(y+y')⊗z + x⊗y'⊗(z+z'), in every position. Over F₂ the signs vanish.
- **Reduction** ([KM] Def. 2, Prop. 3): if y_t = Σ_{i∈J} y_i inside a group sharing x, drop term t and set z_i += z_t for i ∈ J.
- **Plus transition** ([AIH] Y. Arai, Y. Ichikawa, K. Hukushima, arXiv:2312.16960, Def. 4.1): a⊗b⊗c + a'⊗b'⊗c' → a⊗(b+b')⊗c + a⊗b'⊗(c+c') + (a+a')⊗b'⊗c', for two terms that differ in all three factors, with a random rotation of positions. The rank goes up by 1. The new terms are not marked dirty, so the move is not undone straight away.
- **Isolated schemes.** If no two terms share a factor, no flip exists. Strassen's scheme is like this, and so is the Strassen⊗Strassen-like rank-49 ⟨4,4,4⟩ scheme the walk often falls into. With plus transitions on, the engine escapes by a plus transition. With them off, the run stops and records `meta.dead_end = true`.
- **Restarts** (`--restart-after`): a single chain restarts from the standard scheme. This stands in for the [KM] Alg. 2 pool; the pool itself is not implemented.

## Tuning findings (development runs, 24-core shared box, ≤ 8 processes)

| experiment | result |
|---|---|
| ⟨3,3,4⟩→29, seeds 1–8, 20 s, plus off | 0/8 reached; stuck at 30–32 |
| same, `--plus-after` 1000 / 5000 / 50000 | 8/8 for each; the slowest successes took 3.4 s / 4.5 s / 19.9 s |
| ⟨3,3,4⟩→29, seeds 1–8, 30 s, plus-after 1000, `--restart-after` 0 / 5·10⁶ / 2·10⁷ | 8/8 for each; the slowest successes took 3.0 s / 0.53 s / 1.24 s |
| ⟨4,4,4⟩→47, 30 s, plus-after 1000 or 10000, no restarts | 0/8; stuck at 49 (an isolated scheme, millions of escape-and-return cycles) or 50–52 |
| ⟨4,4,4⟩→47, seeds 1–8, 60 s, plus-after 1000, restart-after 5·10⁶ / 1·10⁷ / **2·10⁷** / 5·10⁷ | 0/8 / 2/8 / **4/8** (8.3, 16.0, 33.3, 46.7 s) / 1/8 |
| ⟨4,4,4⟩→47, 60 s, plus-after 300 or 3000 with restart-after 2·10⁷ | 2/8 each |
| ⟨4,4,4⟩, plus-max 3 or 5 instead of restarts | 0/4 and 0/8 |

That is where the defaults `--plus-after 1000 --restart-after 20000000 --plus-max 1` come from. The ⟨4,4,4⟩ samples are small and noisy.

Every rank-47 ⟨4,4,4⟩ scheme found passed `check_output.py` with 0 failures. One was also checked against 200 random F₂ products. This matches the known F₂ rank of 47 (AlphaTensor 2022; [KM] Table 1); it does not beat it.

## Measured performance (partial run of `bench.sh`, 2026-12-01)

| measurement | result |
|---|---|
| raw speed ⟨3,3,3⟩, 20 s, defaults | 15.4 M flips/s (17.9 M with plus and restarts off) |
| raw speed ⟨4,4,4⟩, 20 s, defaults | 12.5 M flips/s (18.2 M with plus and restarts off) |
| ⟨3,3,3⟩→23, seeds 1–20, 30 s | 20/20, median 0.007 s, max 0.018 s; all pass `check_output.py` |
| ⟨3,3,4⟩→29, seeds 1–10, 60 s | 10/10, median 0.136 s, max 1.25 s; all pass `check_output.py` |
| ⟨4,4,4⟩→47 for 120 s, and the Python comparison | not run to completion in this session (the suite was stopped); `bench.sh OUTDIR 444` / `py` reproduce them (⟨4,4,4⟩→47 was later run in the cross-engine benchmark below) |

For reference, `NOTES.md` records about 1–2·10⁵ flips/s for `scripts/flipgraph.py` on ⟨3,3,3⟩, about 100× slower. That figure was not re-measured here on the same seeds.

`bench.sh OUTDIR [speed|333|334|444|py|all]` reproduces all of the above (about 9 min, ≤ 8 processes).

## Benchmark vs. alternative engine (2026-12-01)

A second, independent C engine was written by Codex on branch `engine-codex` (commits 82ddadd, 253582b). It was not merged and is kept as a branch for reference. Vera ran both engines in a neutral benchmark (harness `~/Projects/fg-bench/bench.sh`, not in this repo), each at its own defaults, with ≤ 8 parallel processes and the same seeds and time limits. All 76 output schemes passed an independent naive mod-2 Brent checker (0 failures).

| Format → target | this engine (`fg`, merged) | Codex engine |
|---|---|---|
| ⟨3,3,3⟩→23, seeds 1–20, 30 s | 20/20, median 0.0075 s | 20/20, median 0.0072 s |
| ⟨3,3,4⟩→29, seeds 1–10, 60 s | 10/10, median 0.144 s | 8/10 (2 stuck at 30), median 1.20 s |
| ⟨4,4,4⟩→47, seeds 1–8, 120 s | 4/8 reached 47 (others 49), median 24.7 s | 0/8 (best 49; others 51–52) |
| throughput | ~13–18 M flips/s | ~12.5–13 M flips/s |

The search strategy decided it, not raw speed: this engine escapes the isolated rank-49 Strassen⊗Strassen-like schemes with plus transitions plus periodic restarts (`--plus-after 1000 --restart-after 2e7`). The Codex engine had cleaner test tooling (ASan/UBSan, CLI tests) and was finished in one session. The seed-4 ⟨4,4,4⟩ rank-47 result is committed as `../runs/4x4x4_r47_f2.json` and kernel-checked in Lean (claim C3.8).

## Known limitations

- Flip sampling is uniform over active buckets, not over flips.
- The reduction check looks at only the first 64 members of a bucket. Missing a reduction never breaks correctness.
- There is no multi-scheme pool ([KM] Alg. 2 with s > 1) and no Alg. 1 line-4 look-ahead.
- Output is F₂ only. Use `../scripts/lift.py` to attempt a lift to Z. Checked: on a ⟨3,3,3⟩ r23 output, `to_lean.py` and `lake env lean` succeed both for the F₂ scheme and for its Z lift.
