# Python reference for Written on the Wall II

`wowii_ref.py` is a Python 3 standard-library reference for the 15 requested
Lean statements. It reads one connected simple graph in graph6 format per
line and prints exactly the requested ordered, single-space-separated fields.
`--dump` is optional. Blank lines and standalone or inline `>>graph6<<` headers
are accepted; the output graph6 token excludes the header. Invalid, empty, or
disconnected input graphs produce an error on stderr and a nonzero exit status.
K1 is accepted. There is no built-in order limit, but the exhaustive searches
are intended for orders at most eight; the self-test also includes Petersen.

```sh
python3 -B problems/wowii-graffiti/scripts/wowii_ref.py --dump < graphs.g6
problems/wowii-graffiti/scripts/selftest_py.sh
```

The specification was read from `/tmp/erdos/formal-conjectures`, revision
`e45e0484418a66ec3bf9a9abcf36a5aa40fd7268`, on 2026-12-10. Nothing in that
clone was built or executed. Its manifest pins Mathlib to
`0df444a360eaa60ab8c11dca51a86af692955474`; missing dependency sources were
inspected read-only at that exact revision, including
[Hamiltonian.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/SimpleGraph/Hamiltonian.lean),
[Diam.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/SimpleGraph/Diam.lean), and
[Clique.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/SimpleGraph/Clique.lean).
This is a manual transcription with executable checks, not a Lean-verified
extraction. No other implementation or worktree was consulted.

## Implementation and arithmetic

Vertex subsets use `itertools.combinations`. Spanning trees enumerate
`n-1`-edge subsets and test connectedness; induced trees enumerate vertex
subsets and test connectedness and edge count. Independent sets, domination
sets, deletion cuts, matchings, and induced minimum degrees are enumerated
directly. Bipartiteness is checked by two-coloring and distances by BFS.
Hamiltonian paths enumerate permutations. Path covers enumerate partitions
into disjoint nonempty path supports, memoizing only repeated remaining sets
and repeated path-existence checks. Searches may stop at a witnessed extremum
after enumerating cardinalities in order; `Ls` may stop at its absolute leaf
bound. No open conjecture is used as a shortcut.

Every finite `sSup` is a maximum and every nonempty finite `sInf` is a minimum.
For these Lean definitions, empty natural suprema/infima and the real supremum
of the empty spanning-tree family are zero. `Fraction` represents all
real-valued arithmetic occurring here exactly; no floating point is used.
`nat_sub` implements truncated subtraction. `//` implements natural division
and integer floor where indicated. Integer subtraction stays signed.
`None` represents infinite extended distance internally; natural `dist`
returns zero for unreachable vertices, and `radius.toNat` maps infinity to
zero. Disconnected induced subgraphs and the complement are handled normally.

## Invariant mapping

In this table, `F/` means
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/`, and `M/` means
`Mathlib/Combinatorics/SimpleGraph/`. Names without an explicit namespace are
in `SimpleGraph`. Types below are Lean types before output formatting.

| Field | Lean source and name | Type / interpretation |
|---|---|---|
| `n` | `Mathlib/Data/Fintype/Card.lean`: `Fintype.card α` | ℕ; vertex count |
| `m` | `M/Finite.lean`: `G.edgeFinset.card` | ℕ; unordered edge count |
| `dmin` | `M/Finite.lean`: `G.minDegree` | ℕ; zero on the empty graph |
| `dmax` | `M/Finite.lean`: `G.maxDegree` | ℕ; zero on the empty graph |
| `alpha` | `M/Clique.lean`: `G.indepNum`; `F/Independence.lean`: `computable_indep_num` and its equivalence theorem | ℕ; largest independent vertex subset |
| `rad` | `M/Diam.lean`: `G.radius.toNat`; `F/Eccentricity.lean`: `radius_eq_computable` | ℕ∞ converted to ℕ |
| `Ls` | `F/SpanningTree.lean`: `Ls` | ℝ; maximum degree-one count in a spanning tree |
| `b` | `F/Induced.lean`: `b`, `largestInducedBipartiteSubgraphSize` | ℕ cast to ℝ; maximum induced bipartite order |
| `tree` | `F/LargestInducedTree.lean`: `largestInducedTreeSize` | ℕ; maximum induced tree order |
| `kappa` | `F/Connectivity.lean`: `vertexConnectivity` | ℕ; minimum vertex deletion cut, with complete-graph convention |
| `hp` | `M/Hamiltonian.lean`: `Walk.IsHamiltonian`; existential in `conjecture190`, `conjecture199` | Prop encoded 0/1; every vertex visited exactly once |
| `d2nd` | `F/Degrees.lean`: `secondSmallestDegree` | ℕ; `degreeSequence.getD 1 0` |
| `annih` | `F/AnnihilationNumber.lean`: `annihilationNumber` | ℕ; largest degree-submultiset cardinality with sum ≤ m |
| `gt` | `F/Domination.lean`: `totalDominationNumber`, `IsTotalDominating`, `IsTotalNDominatingSet` | ℕ; every vertex needs a neighbor in D |
| `g2` | `F/Domination.lean`: `kDominationNumber 2`, `IsKDominating` | ℕ; vertices outside D need at least two neighbors in D |
| `idom` | `F/Domination.lean`: `indepDominationNumber`, `IsNIndepDominatingSet`, `IsIndepDominating`, `IsDominating` | ℕ; minimum independent dominating set |
| `mu` | `F/Matching.lean`: `matchingNumber` | ℝ; maximum number of pairwise vertex-disjoint edges |
| `pc` | `F/PathCover.lean`: `pathCoverNumber`, `IsPathCover`; `M/Paths.lean`: `Walk.IsPath` | ℕ; minimum disjoint path-support partition |
| `swc` | `F/Degrees.lean`: `szekeresWilfNumber`, applied to `Gᶜ` | ℕ; maximum minimum degree over nonempty induced subgraphs of the complement |
| `mde` | `F/VertexDistance.lean`: `distEven`; `GraphConjecture180.lean`: local `maxDistEven` | ℕ; maximum even-distance vertex count |

Auxiliary definitions also have separate Python functions with source docstrings:

| Python function | Lean source and name |
|---|---|
| `degreeMultiset` | `F/Degrees.lean`: `degreeMultiset` |
| `degreeSequence` | `F/Degrees.lean`: `degreeSequence` |
| `degreeSequenceMultiplicity` | `F/Degrees.lean`: `degreeSequenceMultiplicity` |
| `sortedDegree` | `FormalConjectures/WrittenOnTheWallII/GraphConjecture389a.lean`: `WrittenOnTheWallII.GraphConjecture389a.sortedDegree` |
| `numTrianglesAtVertex` | `F/Degrees.lean`: `numTrianglesAtVertex` |
| `indepNeighborsCard` | `F/Independence.lean`: `indepNeighborsCard` |
| `internalEdges` | `F/Independence.lean`: `internalEdges` |
| `maxEccentricityVertices` | `F/Eccentricity.lean`: `maxEccentricityVertices` |
| `ecc`, `distToSet` | `F/VertexDistance.lean`: `ecc`, `distToSet` |
| `dist`, `eccent`, `center` | `M/Metric.lean`: `dist`; `M/Diam.lean`: `eccent`, `center` |
| `neighborhood` | `GraphConjecture392f.lean`, `GraphConjecture418b.lean`: local `N` |
| `has_four_cycle` | `GraphConjecture298.lean`: existential four-distinct-vertex cycle predicate |
| `WP` | `GraphConjecture399c.lean`: local `WP` |
| `connected`, `connected_components` | `M/Connectivity/Connected.lean`: `Connected`, `ConnectedComponent` |
| `IsBipartite` | `M/Bipartite.lean`: `IsBipartite`; `F/Induced.lean`: `induce_isBipartite_iff_exists_coloring` |
| `Graph.induce`, `Graph.complement` | `M/Maps.lean`: `induce`; `M/Basic.lean`: complement instance |

## Conjecture mapping

Every source below is under `FormalConjectures/WrittenOnTheWallII/` and each
theorem is in namespace `WrittenOnTheWallII.GraphConjecture<ID>`. Only the
theorems tagged `category research open` are evaluated. All have the finite,
decidable simple-graph typeclass assumptions realized by the representation,
and all require connectedness. The table lists additional graph hypotheses.
If any hypothesis fails, the field is exactly `0:-:-`; otherwise it is
`1:L:R`. For the two implications, the conclusion is encoded as `1 ≤ hp`.

Let `Ad`/`AD` be the minimum/maximum degree vertex sets, `A2eq` the degree-two
vertices, `A2le` the degree-at-most-two vertices, and `N(S)` the union of open
neighborhoods. In 389, `mult` is `degreeSequenceMultiplicity`, and `d(k)` is
`sortedDegree`. In 399, `Mlocal` consists of vertices minimizing local
independence. In 434d, `B` is `maxEccentricityVertices`, `NB = B ∪ N(B)`.

| Field | Lean file / theorem | Additional H | L | R and arithmetic type |
|---|---|---|---|---|
| `c84` | `GraphConjecture84.lean` / `conjecture84` | n ≥ 2; dmin > 0 | 2 rad / dmin | tree; ℝ |
| `c180` | `GraphConjecture180.lean` / `conjecture180` | n ≥ 2 | 1 + alpha + mde | Ls + b; ℝ |
| `c190` | `GraphConjecture190.lean` / `conjecture190` | n ≥ 2; (Ls + 1)/2 ≤ d2nd in ℝ | 1 | hp |
| `c199` | `GraphConjecture199.lean` / `conjecture199` | n ≥ 2; max(tree − 2, 0) ≤ kappa in ℕ | 1 | hp |
| `c298` | `GraphConjecture298.lean` / `conjecture298` | n > 2 | gt | annih + (0 if any C4 exists, else 1); ℕ |
| `c384b` | `GraphConjecture384b.lean` / `conjecture384b` | n > 2 | g2 | floor(n − cardinality({triangle counts at vertices})/2); ℤ with inner ℝ division |
| `c389a` | `GraphConjecture389a.lean` / `conjecture389a` | n > 2; 4 divides n | g2 | mult × (d(n // 4) + cardinality(A2le)) − 1; ℤ |
| `c389af` | `GraphConjecture389a.lean` / `conjecture389a.variants.floor` | n > 2 | g2 | mult × (d(max(1, n // 4)) + cardinality(A2le)) − 1; ℤ |
| `c389ac` | `GraphConjecture389a.lean` / `conjecture389a.variants.ceil` | n > 2 | g2 | mult × (d((n + 3) // 4) + cardinality(A2le)) − 1; ℤ |
| `c392f` | `GraphConjecture392f.lean` / `conjecture392f` | n > 2 | g2 | mu + matchingNumber(G[N(A2eq)]) + cardinality({v: cardinality(N(v) ∩ N(Ad)) = 1}); ℝ |
| `c399c` | `GraphConjecture399c.lean` / `conjecture399c` | n > 2 | g2 | (2/3) WP + 2 cardinality(Mlocal); ℝ |
| `c402` | `GraphConjecture402.lean` / `conjecture402` | n > 2 | g2 | 2 × (isolates in G[Ad] + cardinality({v: cardinality(N(v) ∩ AD) = 1}) + gt); ℕ |
| `c418b` | `GraphConjecture418b.lean` / `conjecture418b` | n > 3 | idom | indepNum(G[V \ Ad]) + cardinality(internalEdges(G,N(Ad))) × pc; ℕ |
| `c434d` | `GraphConjecture434d.lean` / `conjecture434d` | n > 3 | idom | swc − number of components of G[NB] + 2; ℤ |
| `c434e` | `GraphConjecture434e.lean` / `conjecture434e` | n > 3 | idom | swc − ecc(G,center(G)) + 2; ℤ |

## Formalization quirks

No definite substantive formalization error was found in the inspected
definitions/statements. The following conventions and source ambiguities are
recorded because changing them can change a comparison. This audit does not
claim an independent, complete comparison with DeLaViña's original register.

1. **Quartile ambiguity (389a).** The source, as quoted by Lean, does not specify
   rounding for the index n/4. The main theorem restricts n to multiples of four;
   the floor and ceil versions are separate proposed interpretations, not a
   documented choice made by the source. They round the one-based index, not a
   quantile interpolation. `sortedDegree(0)` uses the first entry because
   natural `0 - 1 = 0`; out-of-range lookups return zero. Floor clamps its index
   to at least one.
2. **Boundary defaults.** Natural `sInf ∅ = 0` makes total domination zero on a
   graph with an isolated vertex (in particular K1), where a graph-theory
   convention may call it undefined/infinite. `Ls` is zero without a spanning
   tree; K1 has zero leaves because leaves mean degree exactly one. An empty
   graph is not connected; an induced singleton is a tree. The conjectures'
   size hypotheses exclude these boundary cases where needed.
3. **Distance conventions.** `distEven` counts distance zero, including the
   vertex itself; it is not a count of other vertices at positive even distance.
   Natural `dist` is also zero when unreachable. Extended radius is converted
   with `toNat`, which sends infinity to zero. Input graphs are connected, so
   unreachable-distance behavior does not affect the dumps.
4. **Arithmetic domains.** 190 has real division, so `(Ls+1)/2` must not be
   rounded down. In 199, `tree-2` is truncated natural subtraction. The final
   subtraction in 389a and both variants, and in 434d/e, is signed integer
   subtraction. In 384b the real expression is floored only after division;
   399c uses the exact rational 2/3, not natural division.
5. **Which degree/order statistic.** `secondSmallestDegree` means the second
   entry with repetitions, not the second distinct degree; it returns zero
   for fewer than two entries. `degreeSequenceMultiplicity` is the largest
   multiplicity, consistent with the size of the vertices of any modal degree;
   the smallest-mode tie-break does not change that size. 389's A2 uses degree
   at most two, whereas 392f's A2 uses degree exactly two.
6. **C4 indicator (298).** The bonus is one when there is *no* four-cycle, zero
   otherwise. Four distinct vertices with cyclic edges suffice; chords are
   allowed. Testing only induced C4s would give different results on K4.
7. **Triangle-count set (384b).** T is a set of distinct per-vertex triangle
   counts, not a multiset, not the set of triangles, and not the triangle-bearing
   vertex set. Zero is included when realized by a vertex.
8. **Neighborhoods and edge counting.** `N(S)` is the union of open vertex
   neighborhoods and can intersect S. It does not automatically remove S.
   434d explicitly uses the closed set `B ∪ N(B)`. `internalEdges` counts
   unordered edges once. The isolates term in 402 counts vertices isolated in
   the *induced minimum-degree graph*, not isolated vertices of G.
9. **Path-cover meaning.** Paths need not be induced, singleton paths are
   allowed, and their vertex supports are disjoint and cover all vertices.
   This is not an overlapping cover, induced-path cover, or edge-path cover.
   `hp` is existence of a Hamiltonian *path*, not a Hamiltonian cycle.
10. **Set eccentricity (434e).** `ecc` maximizes only over vertices outside S,
    returning zero for an empty outside set. `distToSet` returns zero for an
    empty S. For a nonempty center in a connected graph, omitting the vertices
    inside S (whose distance is zero) has no effect on the usual set eccentricity.
    It is not the eccentricity of an arbitrary individual central vertex.
11. **Szekeres–Wilf convention.** The definition is degeneracy itself, with no
    added one, evaluated on the complement for both 434 statements. It is
    zero for an edgeless graph, including the complement of a complete graph.
    Some coloring-bound conventions use degeneracy plus one instead.
12. **WP in 399c.** Although described as WP of the complement, the explicit
    formula uses the ascending degree sequence of G: the largest positive
    k ≤ n with k + d_k ≤ n (default zero). Applying this formula to G's
    complement again would implement a different statement.
13. **Induced order, annihilation, connectivity.** `b` and `tree` count vertices,
    not edges. The exact `annihilationNumber` enumerates submultisets and is
    not replaced with the separately defined primed prefix formula (whose
    equivalence is only `proof_wanted` in this clone). `vertexConnectivity`
    explicitly includes deletion sets of size n−1, giving κ(K_n)=n−1, and
    specifies zero at orders zero and one.

## Verification and dumps

`selftest_py.sh` is executable and runs from the repository root. It checks
15 literal graph6 fixtures: K1, K2, P3, P4, C3, C4, C5, K4, K4 with a pendant
vertex, two stars, K2,3, K3,3, K2,4, and Petersen. The hand expectations and
their derivations are next to the fixtures. In particular, it does not assert
hard-to-hand-check Petersen domination or induced-tree values.

It then runs `geng -c n` for all 1 ≤ n ≤ 6 (143 graphs), checks exact output
format and theorem identities/bounds, and compares every field after reversing
the vertex labeling. The bounds include alpha ≤ b, tree ≤ b, hp=1 iff pc=1,
kappa ≤ dmin, 2 mu ≤ n, and idom ≤ alpha ≤ annih. Path covers are independently
checked by permutations and necessary cuts; spanning leaves are independently
checked by enumerating labeled trees through Prüfer words. Parser/header/error
cases and the empty/default/index conventions are also exercised. The complete
suite ran in less than one second in this environment, well under two minutes.
`GENG` may override the default executable path.

To regenerate a dump, from the repository root (change n as needed):

```sh
set -o pipefail
/home/nbeerbower/opt/nauty2_9_3/geng -c 7 |
  python3 -B problems/wowii-graffiti/scripts/wowii_ref.py --dump \
  > problems/wowii-graffiti/results/ref_dump_n7.txt
```

The committed dumps preserve `geng`'s
order; no graph canonicalization or sorting is added by the reference.

| Dump | Connected graphs | Violations (H=1 and L>R) |
|---|---:|---:|
| `results/ref_dump_n3.txt` | 2 | 0 |
| `results/ref_dump_n4.txt` | 6 | 0 |
| `results/ref_dump_n5.txt` | 21 | 0 |
| `results/ref_dump_n6.txt` | 112 | 0 |
| `results/ref_dump_n7.txt` | 853 | 0 |
| `results/ref_dump_n8.txt` | 11117 | 0 |

The n=8 exhaustive dump completed in approximately 125 seconds. All 12,111
dump rows were checked for format, enumeration order/count, the listed basic
invariant bounds, and exact rational inequality violations. No violations
were found. These finite checks prove none of the conjectures in general;
no Lean build/proof checking or comparison with the independent implementation
has been performed.
