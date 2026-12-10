# wowii_check.c: brute-force WOWII checker (C implementation)

Build: `make -C problems/wowii-graffiti/scripts`. Run: `geng -c 9 | wowii_check [--dump]`.
Self-test: `problems/wowii-graffiti/scripts/selftest_c.sh` (from repo root).

Specification: Lean files in formal-conjectures (`FormalConjectures/WrittenOnTheWallII/GraphConjecture*.lean`,
definitions in `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/`, abbreviated `FCM/` below).
All arithmetic is exact (64-bit integers and reduced fractions).

Per graph, the program builds these O(2^n) subset tables, each filled from the table entry for S minus its lowest vertex:
edge count `ecnt`, `indep`, max independent subset `mis`, matching number `mm`,
open-neighbourhood union `one` and "≥2 neighbours" mask `two`, connectivity `conn` (BFS within S),
and Hamiltonian-path endpoint mask `ham`. Distances come from a BFS from every vertex.

## Invariants

| field | Lean | algorithm |
|---|---|---|
| n, m, dmin, dmax | `Fintype.card`, `edgeFinset.card`, `minDegree`, `maxDegree` | popcounts |
| alpha | Mathlib `indepNum` | `mis[V]` |
| rad | Mathlib `radius.toNat` | min of BFS eccentricities |
| Ls | `FCM/SpanningTree.lean` `Ls` (sSup of the leaf counts of spanning trees, ℝ) | n≥3: n − γ_c (γ_c = min |D| with G[D] connected and D dominating); n=2: 2; n=1: 0 |
| b | `FCM/Induced.lean` `b` = `largestInducedBipartiteSubgraphSize` | max over independent I of |I| + mis[V∖I] |
| tree | `FCM/LargestInducedTree.lean` `largestInducedTreeSize` | max |S| with conn[S] and ecnt[S]=|S|−1 |
| kappa | `FCM/Connectivity.lean` `vertexConnectivity` | n≤1: 0; else min(n−1, min{|S| : G[V∖S] not connected}). The empty G[V∖S] counts as not connected |
| hp | `∃ a b (p : G.Walk a b), p.IsHamiltonian` | `ham[V] ≠ 0`, Hamiltonian-path endpoint DP |
| d2nd | `FCM/Degrees.lean` `secondSmallestDegree` = `(degreeSequence G).getD 1 0` | sorted degrees, index 1 |
| annih | `FCM/AnnihilationNumber.lean` `annihilationNumber` (largest sub-multiset of degrees with sum ≤ m) | largest k with (sum of the k smallest degrees) ≤ m |
| gt | `FCM/Domination.lean` `totalDominationNumber` (sInf, so 0 if no set exists) | min |S| with one[S]=V |
| g2 | `FCM/Domination.lean` `kDominationNumber 2` | min |S| with V∖S ⊆ two[S] |
| idom | `FCM/Domination.lean` `indepDominationNumber` | min |S| with indep[S] and S∪one[S]=V |
| mu | `FCM/Matching.lean` `matchingNumber` (ℝ sSup) | `mm[V]` (DP: lowest vertex unmatched, or matched to each neighbour) |
| pc | `FCM/PathCover.lean` `pathCoverNumber` | 1 if hp; otherwise the DP f[S][v] = min number of paths covering S where v ends the last path |
| swc | `FCM/Degrees.lean` `szekeresWilfNumber` of `Gᶜ` | brute force: max over nonempty S of the min complement-degree inside S |
| mde | max_v `FCM/VertexDistance.lean` `distEven` (counts w with even `G.dist v w`, including w=v) | BFS distances |

## Conjectures (H = all hypotheses; L ≤ R as in Lean)

| field | Lean theorem | H | L | R |
|---|---|---|---|---|
| c84 | `conjecture84` (ℝ) | connected, n≥2, dmin>0 | 2·rad/dmin (fraction) | tree |
| c180 | `conjecture180` (ℝ) | connected, n≥2 | 1+alpha+mde | Ls+b |
| c190 | `conjecture190` | connected, n≥2, (Ls+1)/2 ≤ d2nd **as reals** (Ls is ℝ) | 1 | hp |
| c199 | `conjecture199` | connected, n≥2, tree −ℕ 2 ≤ kappa (truncated) | 1 | hp |
| c298 | `conjecture298` (ℕ) | connected, n>2 | gt | annih + (0 if a 4-cycle subgraph exists, i.e. two vertices with ≥2 common neighbours, else 1) |
| c384b | `conjecture384b` (ℤ) | connected, n>2 | g2 | ⌊n − \|T\|/2⌋ = n − ⌈\|T\|/2⌉, T = set of distinct `numTrianglesAtVertex` values (triangles at v = ecnt[N(v)]) |
| c389a | `conjecture389a` (ℤ) | connected, n>2, 4∣n | g2 | mult·(d[n/4 − 1] + \|{deg≤2}\|) − 1 |
| c389af | `conjecture389a.variants.floor` | connected, n>2 | g2 | mult·(d[max(1,⌊n/4⌋)−1] + \|{deg≤2}\|) − 1 |
| c389ac | `conjecture389a.variants.ceil` | connected, n>2 | g2 | mult·(d[⌈n/4⌉−1] + \|{deg≤2}\|) − 1 |
| c392f | `conjecture392f` (ℝ) | connected, n>2 | g2 | mu + mu(G[N(A2)]) + \|{v : \|N(v)∩N(A_δ)\|=1}\|, A2 = {deg = 2}, N = open neighbourhood union |
| c399c | `conjecture399c` (ℝ) | connected, n>2 | g2 | 2/3·WP + 2·\|M\|, WP = max k∈[1,n] with k + d[k−1] ≤ n (else 0), M = argmin_v mis[N(v)] |
| c402 | `conjecture402` (ℕ) | connected, n>2 | g2 | 2·(#{v∈A_δ with no neighbour in A_δ} + #{v : exactly one neighbour in A_Δ} + gt) |
| c418b | `conjecture418b` (ℕ) | connected, n>3 | idom | mis[V∖A_δ] + ecnt[N(A_δ)]·pc |
| c434d | `conjecture434d` (ℤ) | connected, n>3 | idom | swc − (#components of G[N[B]]) + 2, B = {v : ecc v = diam} |
| c434e | `conjecture434e` (ℤ) | connected, n>3 | idom | swc − ecc(G, center) + 2, center = {ecc = rad}, `ecc` (FCM/VertexDistance) = max over v∉C of dist(v, C), 0 if C = V |

Here mult = `degreeSequenceMultiplicity`, d = `degreeSequence` (ascending, `getD _ 0`).
In 389a the ℕ leaves are cast to ℤ before the `- 1` (binop elaboration), so the subtraction is not truncated.
In practice R ≥ 0 anyway, because the multiplicity is ≥1 and some degree is ≥1.

## Verification status

- `selftest_c.sh` checks hand-derived values for K3, C4, K4, K1,3, P4, C5, P5, K5, K3,3 and Petersen.
  It also checks these identities on every connected graph with n ≤ 7: alpha≤b, tree≤b, hp⇔pc=1, kappa≤dmin,
  2mu≤n, alpha+mu≤n, idom≤alpha, 2≤gt≤n, Ls≥dmax (n≥3), swc≤n−1−dmin, tree≥rad+1, annih≥⌊n/2⌋,
  dmin≤d2nd≤dmax, kappa=n−1⇒complete, and tree=b=n for trees. Runtime is under 1 s.
- Not done: an independent brute-force cross-check of Ls (by enumerating spanning trees) or of pc (by enumerating partitions).
  Both rely on standard reductions (Ls = n − γ_c for n ≥ 3; a path cover can be ordered as a sequence of paths).

## Throughput

`geng -c 9` (261080 graphs), search mode, single core, `-O2 -march=native`: 2.28 s, about **114,000 graphs/s**.
Graph generation is excluded (input pre-generated). Result: **no violations** of any of the 15 fields for n ≤ 9.
On the n = 9 set, minimum slack is 0 for every conjecture except c389ac (3). c389a has H = 0 for n = 9 since 4 ∤ 9. The n ≤ 8 sets were also run, with no violations.

## Formalization quirks

1. **389a (main)** requires `4 ∣ n`. WOWII gives no rounding rule for the quartile; the Lean variants supply floor and ceil.
   DeLaViña's |M| ("vertices of the smallest mode") is formalized as `degreeSequenceMultiplicity`, the largest multiplicity.
   Its value is the same: the count of the smallest mode equals the maximum multiplicity.
2. **392f**: A2 is "degree exactly 2" (`G.degree v = 2`), whereas 389a uses `≤ 2`. N(S) is the open neighbourhood union and can intersect S.
3. **399c**: WP(Ḡ) is defined from G's ascending degree sequence as max{k : k + d_k ≤ n}.
   The statement names it as a property of the complement, but Lean defines it directly as above, and the program implements the Lean form.
   M = vertices minimizing `indepNeighborsCard` (α of G[N(v)]). An empty neighbourhood would give 0, but that cannot happen for connected n ≥ 2.
4. **190**: the hypothesis `(G.Ls + 1) / 2 ≤ secondSmallestDegree` is a real inequality, so it is not natural-number division.
5. **199**: `largestInducedTreeSize G - 2` is ℕ-truncated (irrelevant in practice since tree ≥ 2 for n ≥ 2).
6. **298**: χ_{C4} tests for any 4-cycle subgraph (not necessarily induced), as the docstring says.
7. **434d**: B uses `eccent v = ediam` (periphery). N[B] is the closed neighbourhood, and its component count comes from `Nat.card` of `ConnectedComponent`.
8. **434e**: `ecc G G.center` is the distance from the farthest non-center vertex to the center. It is 0 if every vertex is central.
9. **vertexConnectivity** counts sets S whose removal leaves G[V∖S] disconnected *or empty*, capped at n−1. This matches the usual κ.
10. `totalDominationNumber`, `indepDominationNumber`, `kDominationNumber` and `pathCoverNumber` use `sInf`, which is 0 on an empty set.
    That only matters for graphs without such sets (e.g. K1 for γ_t), and those graphs are excluded by the hypotheses.

Apart from these points, no deviation from DeLaViña's meaning was found.

## Local search

Heuristic counterexample search for n = 11..14 (exhaustive search is done for n <= 10).

```
make -C scripts wowii_check_stream          # same source as wowii_check; --stream flushes stdout per graph
python3 scripts/wowii_local_search.py --conj c180 --n 13 --seed 1 --steps 2000 --out results/search/
```

Options: `--checker PATH` (default `scripts/wowii_check_stream`), `--patience 60` (restart after this many
steps without improving the restart's best score), `--rewires` (rewire samples per step, default 2n),
`--tabu 500` (number of recently visited labelled edge sets that may not be revisited),
`--min-density/--max-density` (range of the per-restart extra-edge probability, default 0..1),
`--stop-on-viol`.

How it works: the state is a connected labelled graph. A restart is a random recursive tree plus each non-edge
added with probability p ~ U(min,max). Each step sends one batch to a single persistent
`wowii_check_stream --dump --stream` process. The batch holds every add/delete flip that keeps the graph connected
plus about 2n random connected rewires (delete one edge and add one). The search moves to the best non-tabu
neighbour, breaking ties at random; moves to an equal or worse score are allowed.

Score (minimised, exact `Fraction`):
- inequality conjectures (`L <= R`): `R - L` if H=1, +inf (skipped) if H=0; a violation is score < 0;
- c199: `max(0, tree-2-kappa) + hp`; c190: `max(0, (Ls+1)/2 - d2nd) + hp`; a violation is score == 0;
- positive controls (pseudo-conjectures that are false on purpose, implemented only in the driver):
  `test_tree` = "tree <= n-2" (score `n-2-tree`), `test_alpha` = "alpha <= n//2".

Output: `VIOL <conj> <dump line>` on stdout. Each violating graph6 is reported once per run and appended to
`<out>/viol_<conj>_n<n>.txt`. Progress goes to stderr every 200 steps. At the end, one JSON line is appended to
`<out>/log_<conj>_n<n>.jsonl` (steps, restarts, best_score, best_graph6, violations, seconds).

Measured speed (one driver + one checker, about 1 core): n=12: about 52-59 steps/s (c180, c199, test_tree);
n=14: about 9-12 steps/s (c180, c399c, c190). Each step evaluates about n(n-1)/2 + 2n graphs.

Positive control: `--conj test_tree --n 12 --seed 1 --min-density 0.5` starts from dense graphs (p >= 0.5, so
tree is much smaller than n-1). It finds a violation (a 17-edge graph with tree=11) at step 341 (about 6 s).
`selftest_c.sh` runs this check, plus a byte-identity check of `wowii_check_stream` against `wowii_check` on all
connected graphs with n <= 7.
