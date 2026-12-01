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

## Measurements

Measurements and their independently checked output certificates will be
recorded here after the initial correctness commit.
