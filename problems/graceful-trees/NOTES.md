# Lab Notebook: Graceful Tree Conjecture

## 2026-12-06: computational phase (Python 3.10.12, stdlib only, no Lean)

### Prior work (2026-12-06)

A web search was done before any code. **Bottom line:**
- The computational record is ≤ 35 vertices (Fang 2010).
- **No kernel-checked exhaustive verification exists for any n**, so there is no reason to pivot.
- The full conjecture exists formally only as a `sorry` statement.

Each item says how confident we are. "Read" means we opened the source itself; "snippet" means we saw only a search result or abstract.

**(a) Exhaustive computational verification (all trees up to n vertices).**
- **Record: n ≤ 35.** W. Fang, "A computational approach to the graceful tree conjecture", arXiv:1003.3045 (2010), https://arxiv.org/abs/1003.3045. It uses a deterministic backtracking search.
  - J. Gallian, *A Dynamic Survey of Graph Labeling*, Electron. J. Combin. DS6, **29th ed. (Nov 6, 2026)**, https://www.combinatorics.org/files/Surveys/ds6/ds6v29-2026.pdf. It still states 35 and mentions nothing higher (read, high confidence). Wikipedia (https://en.wikipedia.org/wiki/Graceful_labeling) agrees.
- **Earlier records:**
  - Aldred–McKay 1998: ≤ 27.
  - Horton 2003 (thesis): ≤ 29.
  - Rosa's historical ≤ 16, which Knuth cites in TAOCP §7.2.2.3. We did not read Knuth's text.
- **"39 vertices":** MathWorld (https://mathworld.wolfram.com/GracefulTreeConjecture.html) mentions an *unpublished* verification through 39 (Fang 2012). Gallian does not repeat it. We treat it as unconfirmed.
- **"22 vertices" on MathWorld is a different statement.** It is Weisstein's Aug 2026 check that every *rooted* tree up to order 22 has a one-leaf "gap extension". It is not an "all trees are graceful" record.
- Knuth–Elkies (2021) extended the *counts* of gracefully labelled trees to n = 31. That is enumeration, not a coverage record.
- We found no new published exhaustive record from 2015–2026 (medium-high confidence). ProofAtlas (https://www.proofatlas.ai/collaboration/graceful-tree-conjecture/) says it has not re-run Fang.

**(b) Formal (proof-assistant) work.** We found **no kernel-checked exhaustive small-n verification in Lean, Coq/Rocq, Isabelle or HOL.**
- **google-deepmind/formal-conjectures**, `FormalConjectures/Wikipedia/GracefulLabeling.lean` (PR #4189, 2026-06-26). It is the statement `graceful_tree_conjecture` with `sorry`, tagged *research open*. Its only proved lemmas are trivial 1- and 2-vertex sanity checks (read).
- **lefttosolve.com** lists that same formal-conjectures theorem as "Open: find a proof". It is a statement only (read).
- **vibemathed.com** lists two AI-generated, "lean-checked", unreviewed results. Neither the site nor we rebuilt them.
  1. Every lobster of max degree ≤ 3 is graceful (Zenodo 23932907). The site says there is no `sorry`/`axiom`, but three checks use **`native_decide`**, so they trust the compiler rather than only the kernel.
  2. Every tree with ≥ 3,955,201·h⁷ edges is graceful, where h is the number of internal vertices (https://github.com/Aky-lab/graceful-leaf-threshold-preprint, 165 Lean files).

  MathWorld attributes these to "Younso 2026".
- **conjectures.io:** its search page is rendered by JavaScript, so we could not determine what it lists. Unknown.
- **BrettKnox/open-problems-lab** (GitHub) has Lean proofs that paths and stars are graceful (README says `sorry`-free). Its "all trees ≤ 18 vertices" result is a **Python** computation, not a Lean check (read the README / RESULTS.md).
- **prideout.net, "Graceful Lean"** (https://prideout.net/blog/graceful-lean/) is an educational post on paths and caterpillars. Its key steps are *axioms*, so it is not a proof.
- **arXiv:2610.34877**, "Rainbow maps and the number of graceful labelings of trees" (Oct 2026), counts labelings asymptotically. It has a Lean 4 formalization of the combinatorial half. It does not verify the conjecture (abstract only).
- **Gnang:** snippets mention a Lean 4 project aimed at the full conjecture (FAU talk abstract). The PDF returned 404, so it is unverified. Gallian lists Gnang's arXiv "proofs" (1811.07614, 2202.03178) without endorsing them.
- Isabelle AFP has no "graceful" entries (topic/index search). Lean Zulip was not searched directly.

**(c) Related results, as context.**
- **Ringel's tree-packing conjecture**, which is related but *different*, was proved by Montgomery–Pokrovskiy–Sudakov (2020) and by Keevash–Staden (2020).
- Every tree is almost-harmonious (MPS 2018).
- Letzter–Pokrovskiy–Williams, "On the gracesize of trees", arXiv:2511.11331: every large tree has gracesize ≥ (1 − ε)n.
- Adamaszek et al., "almost all trees are almost graceful", arXiv:1608.01577 (not re-read).

**Implication for us.** The computational frontier (35) is far beyond anything a kernel can reach exhaustively. The open, unclaimed niche is a **kernel-only** (no `native_decide`) exhaustive check for small N, together with a *formal coverage argument*: a verified enumerator or canonical form, so that the certificate list provably contains every tree up to isomorphism. The Python "≤ 18" result is the closest existing work, and it is not formal.

### Runs (logs committed as receipts)

- `python3 scripts/graceful.py --selftest`: PASSED in about 0.2 s.
- `python3 scripts/graceful.py --run 1 20 --jobs 22 --cert-max 14 --cert-out certificates_n1-14.json` → `logs/run_n1-20.log` (+ `logs/run_n1-20.time`, `/usr/bin/time -v`): ALL TREES GRACEFUL, 49.6 s wall, 140 MB max RSS.
- `python3 scripts/graceful.py --run 21 24 --jobs 22` → `logs/run_n21-24.log` (+ `.time`): ALL TREES GRACEFUL for n = 21, 22, 23, 24 (0 fails, counts = A000055; n = 24 = 39,299,897 trees, 2261.5 s wall, rc=0). It was run detached under `setsid nohup`.
- `python3 scripts/graceful.py --verify-certs certificates_n1-14.json`: 5447 labelings over n=1..14, ALL OK.

The machine has 24 cores and 187 GB RAM; 22 worker processes were used.

| n | trees | A000055 | fails | search nodes | max nodes / tree | wall s |
|---|---|---|---|---|---|---|
| 1–19 | match | match | 0 | 0 → 53.6M | ≤ 22,549 | (part of 49.6 s) |
| 20 | 823,065 | 823,065 | 0 | 164,871,693 | 26,012 | (part of 49.6 s) |
| 21 | 2,144,505 | 2,144,505 | 0 | 507,381,401 | 31,241 | 91.5 |
| 22 | 5,623,756 | 5,623,756 | 0 | 1,385,462,683 | 91,230 | 246.6 |
| 23 | 14,828,074 | 14,828,074 | 0 | 3,966,416,367 | 119,968 | 790.6 |
| 24 | 39,299,897 | 39,299,897 | 0 | 11,454,133,217 | 87,294 | 2261.5 |

**Where it slows:**
- Wall time grows about ×3 per vertex. That is the tree count (≈ ×2.6) times a slowly growing per-tree cost.
- The single-threaded estimate is about 0.6 ms per tree at n = 20, rising to about 1.3 ms at n = 24 (0.058 ms wall per tree on 22 cores).
- n ≤ 20 is effectively instant, and n = 24 is about 38 min on 22 cores.
- n = 25 (104.6M trees) would take roughly 2.5–3 h with this code. Beyond that, pure Python is the bottleneck, not the search.

### Search design and what mattered

1. **First version: complete difference-driven search, no tricks.** Fine up to n ≈ 11, then the cost exploded:
   - n = 12 needed 5.29M nodes and 8.3 s;
   - the hardest tree was K_{1,10} with one edge subdivided (spider S(2,1,…,1)), at 1.97M nodes.

   The cause: with 0 on the centre, the search tries m−1, m−2, … on each of the interchangeable leaves.
2. **Twin-leaf symmetry breaking.** Unlabelled leaves of the same vertex are interchangeable: swapping them is an automorphism that fixes every labelled vertex, so trying one is complete. With this, n = 12 dropped to 66.8k nodes (×80) and n = 15 took 14.8 s single-threaded.
3. **Seeded restarts of a connected-only search.** The connected-only search grows labelled vertices only from already-labelled ones. It is incomplete. Each attempt has a node budget (100, then ×1.5 per attempt) and a seeded shuffle of the adjacency and first-edge order; there are up to 40 attempts.
   - n = 15 went from 14.8 s to 1.2 s single-threaded.
   - The worst tree ever needed 26k nodes at n = 20.
   - The behaviour is a classic heavy tail: one bad ordering is expensive, and a fresh ordering usually succeeds quickly.
   - **The complete fallback was never triggered for any tree with n ≤ 24.**
4. **Completeness is still guaranteed.** If all 40 attempts fail, the full search runs. The full search adds "fresh edge" placements (both endpoints unlabelled), and only its "none" answer would count. The selftest checks the full search:
   - against brute force over all (m+1)! labelings, for every tree with n ≤ 7;
   - alone, without heuristics, on every tree with n ≤ 10;
   - on cycles C3..C9, where it correctly returns None for C5, C6 and C9 (Rosa: C_n is graceful iff n ≡ 0, 3 mod 4).

### Surprises / observations

- **The hardest trees are symmetric "firecracker / banana"-like trees, not long or irregular ones.** For example:
  - n = 17 worst (15,000 nodes): a root with five children that each carry two leaves, plus one pendant leaf. This is a diameter-4 tree, a class that is already *proved* graceful (diameter ≤ 5).
  - n = 19 and n = 20 worst trees: also a root or hub with many isomorphic depth-2 branches.

  Twin-leaf pruning handles identical leaves but not identical *subtrees*. A natural next step is twin-subtree pruning: identical, fully unlabelled branches at the same vertex are interchangeable.
- **Every tree is labelled by the connected-only heuristic.** The labelled set can always be grown as a connected subtree in decreasing-difference order. This was observed for every tree with n ≤ 24; it is not proved. Labelings that are built "connected from the 0–m edge" are exactly the kind a constructive proof would produce, so this may be worth recording as an observation (it is not a claim).
- **The generator was not the bottleneck.** WROM in the main process kept up with 22 workers through n = 24 (batches of 500 level sequences).

### Certificate format (`certificates_n1-14.json`)

- The top level has `{"format": …, "trees": {"<n>": [[parents, labels], …]}}`.
- `parents` has length n−1: `parents[i-1]` is the parent of vertex i, and vertex 0 is the root.
- `labels[v]` = f(v).
- There is one entry per isomorphism class, in WROM order: 5,447 entries, 355 KB.
- `--verify-certs` checks the following without using the search code:
  - every entry is a tree;
  - every labeling is graceful;
  - per n, the number of entries and the number of distinct canonical forms both equal A000055.

## 2026-12-07: Lean phase 1, N=6 milestone

The first formal result uses **all preceding-parent arrays**, rather than the earlier one-per-isomorphism-class certificates. Start at vertex 0; each new vertex i chooses any parent in 0..i−1. Thus the number of arrays is (n−1)!, and completeness follows by induction on this representation. Rooting and BFS-ordering any ordinary finite tree yields such an array, and transporting labels back preserves edge differences. The formal API takes parent arrays as its tree representation; it does not assert a separately formalized graph-library equivalence.

Files under `SchneewolfMath/Graceful/`:

- `Defs.lean`: inductive `ParentArray`, parent function, root and preceding-parent properties, edges, bijection-based `IsGracefulLabeling`, and existential `TreeIsGraceful`.
- `Enumeration.lean`: structurally recursive `allParentArrays` and the arbitrary-n theorem `allParentArrays_complete {n} (par : ParentArray n) : par ∈ allParentArrays n`.
- `Checker.lean`: finite Boolean checker, proved equivalent to the graceful-labeling predicate; table soundness and the lift through enumeration completeness.
- `Certificates6.lean`: literal `(parent code, labels)` rows, each order checked by `decide +kernel`. The zero-vertex table has one empty row; positive orders have 1, 1, 2, 6, 24, 120 rows (154 total).
- `Small.lean`: `every_tree_graceful_le_6` and headline `every_tree_graceful_le_N : ∀ n ≤ 6, ∀ par : ParentArray n, TreeIsGraceful par`.
- `CheckerTests.lean`: path/star/empty/singleton positive cases; repeated edge differences, duplicate or out-of-range labels, and missing/extra/malformed table rows are rejected in the kernel.

The generator `scripts/gen_parent_arrays.py --max-n 6 --check` reproduces the committed file. It uses complete deterministic vertex-order backtracking, validates each output independently, and asserts the factorial counts and distinctness. These Python assertions are not premises of the Lean result. Lean independently enumerates every array and pairs it with exactly one row; row keys, lengths and graceful labels are all checked. No JSON parsing or external computation enters a proof.

Measured with warm dependency imports, but fresh evaluation of the certificate source (not a cached Lake no-op):

```bash
/usr/bin/time -v lake env lean -j1 -s65536 SchneewolfMath/Graceful/Certificates6.lean
```

Result: **3.14 s wall, 2.82 s user, 897,692 KiB peak RSS**, exit 0. This includes elaboration and all `decide +kernel` checks for n=0..6, plus the finite count check. Receipts: `logs/lean_n6.time` and `logs/lean_n6.log` (empty successful compiler output).

`#print axioms` for the headline, completeness lemma, and checker soundness reports **`[propext, Quot.sound]`**. These are Lean's standard logical foundations; there are no custom axioms, no Mathlib, and no compiled proof shortcuts. The headline/checker/coverage/count lemmas are registered in both axiom-audit lists, and the root library imports the modules.

The CI gate passed: **20.27 s wall, 979,660 KiB peak RSS**, 110 headline theorems audited; all sources passed the policy scan. See `logs/lean_n6_ci.log` and `.time`. The first audit caught unused compiler-generated specialization declarations from computable list operations. Marking the enumeration and list checkers `noncomputable` follows the existing repository pattern: it suppresses compilation while retaining kernel reduction. The final declaration census passes without exemptions.

## 2026-12-07: N=7 extension after committing N=6

The complete, green N=6 milestone was committed as **`d6a1da76b5d0624b791991d3b9879d613c387755`** before generating the N=7 table. Its theorem and `Certificates6.lean` are preserved. `Certificates7.lean` adds 720 arrays, for **874 positive-order arrays** altogether, plus the one empty case. The per-n counts through seven are **1, 1, 2, 6, 24, 120, 720**.

The final headline is now:

```lean
-- namespace SchneewolfMath.Graceful
theorem every_tree_graceful_le_N :
    ∀ n ≤ 7, ∀ par : ParentArray n, TreeIsGraceful par
```

`every_tree_graceful_le_7` combines the N=6 result with the N=7 table and the same arbitrary-n completeness theorem. `#print axioms SchneewolfMath.Graceful.every_tree_graceful_le_N` reports **`[propext, Quot.sound]`**; the checker and completeness theorem have the same dependencies. The direct table theorem `certificates7_checked` reports `[propext]`. See `logs/lean_axioms.log`.

Both `--max-n 6 --check` and `--max-n 7 --check` reproduce their respective source files. Fresh certificate-source measurements, with warm dependency imports:

| Source | Certificate rows | Wall time | User time | Peak RSS (KiB) |
|---|---:|---:|---:|---:|
| `Certificates6.lean` | 155 (n=0..6) | 3.14 s | 2.82 s | 897,692 |
| `Certificates7.lean` | 720 (n=7) | 20.80 s | 19.27 s | 3,422,912 |

The N=7 timing command was `/usr/bin/time -v lake env lean -j1 -s65536 SchneewolfMath/Graceful/Certificates7.lean`; it evaluates the source's `decide +kernel` checks again rather than using a cached build. Measurements include elaboration and the finite count theorem; N=7 imports the already-checked N=6 artifact. Both commands exited 0. Receipts: `logs/lean_n7.time` and `.log`. The initial N=7 Lake module build separately took 21.14 s and 3,423,740 KiB RSS.

The final `./scripts/verify_lean.sh --ci` passed in **18.66 s**, peak **981,872 KiB**, with warm module artifacts. It audited **112 headline theorems**, scanned all sources, and checked the declaration census. Its final output was:

```text
checked 112 explicit headline theorems
OK: CI build and headline axiom check passed; ALL sources passed policy scan.
```

Receipts: `logs/lean_n7_ci.log` and `.time`. The full offline BB4/W(3,3) gate was not run; it is outside this phase's requested CI check.

## Current frontier / next

- Phase 1 committed N=6 and then N=7; phase 2 milestones follow below.
- Factorial parent-array growth is not the route to the computational frontier; phase 2 measures bounded modules before raising the finite bound.
- C1 remains computational through n=24; its larger certificate library is not upgraded to a formal coverage result. The full conjecture remains unclaimed.

## 2026-12-07: phase 2a, N=8 split milestone

The exact headline is now `every_tree_graceful_le_N : ∀ n ≤ 8, ∀ par : ParentArray n, TreeIsGraceful par`. All 5,040 arrays at n=8 are checked in **24 independent modules of 210 rows** (`Chunks8/Chunk000.lean` through `Chunk023.lean`). Each starts with one of the 24 five-vertex prefixes and makes all 5×6×7 next-parent choices. There are 5,914 positive-order arrays through eight, plus the empty case.

`Partition.lean` proves that extension distributes over concatenation. `extendBy_partition` identifies the flattened chunks with the extension of the prefix list; `prefixes8_eq` identifies the 24 literal prefixes with `allParentArrays 5` by `rfl`. Together with `extendBy_all` this proves `chunks8_flatten : chunks8.flatten = allParentArrays 8`. The assembly uses checker soundness per chunk and the original arbitrary-n completeness lemma. Neither Python counts nor a graph isomorphism assumption enters Lean.

Fresh chunk compilation was detached with `setsid nohup`, two jobs, and the existing scheduler's 3,072 MiB per-process RSS guard. All 24 kernel checks passed: **6.67–8.19 s per module, maximum 1,700,272 KiB (1.62 GiB)**. Detailed GNU-time receipts, source hashes, and fresh-compilation flags are in `logs/lean_n8_detached/`. The initial assembly used left-associated append notation and failed elaboration after the chunks had passed; the generator now emits explicit right association. The corrected assembly's fresh source check passed in **0.23 s / 435,820 KiB**, recorded separately in `logs/lean_n8_assembly.{log,time}`. The original failed assembly receipt is retained to distinguish it from successful chunk measurements.

Hosted CI includes **all n≤8 certificates and the headline proof**. Its scheduler now uses two simultaneous module builds to leave memory headroom. The full offline scheduler still defaults to four. The generator reproduces n=6, n=7, and all 26 generated n=8 files; the script regression suite passes (16 tests). The final CI receipt is `logs/lean_n8_ci.{log,time}`; the axiom audit reports only `[propext, Quot.sound]` for the headline.

## 2026-12-07: phase 2a, N=9 offline extension

N=8 was committed green as **`b7d0a42`** before generating any nine-vertex certificates. Its final CI gate took **26.98 s / 1,017,408 KiB**, auditing 116 headlines. The headline at that commit is n≤8; the later offline headline extends it to n≤9.

The n=9 generator emits **240 chunks of 168 rows**, covering all **40,320 arrays**. Each seed contains three adjacent seven-vertex prefixes, and `extendBy` makes the remaining 7×8 parent choices. `GroupedPartition.lean` proves extension distributes over a flattened list of seed groups. The seed groups flatten to `allParentArrays 7` by `rfl`; their extension therefore flattens to `allParentArrays 9` by the general structural lemmas. The final assembly again uses only per-chunk checker soundness and `allParentArrays_complete`. The original checker, definitions, and arbitrary-n completeness proof are unchanged.

The split deliberately uses 168-row chunks instead of 336-row chunks to leave headroom below 3 GiB. Generation and the fresh module build run detached; the build uses four jobs and the 3,072 MiB RSS guard. All per-module GNU-time logs, return codes, source SHA-256 values, and fresh-compilation flags are preserved in `logs/lean_n9_modules/`. These timings measure real kernel checks, not warm-cache Lake no-ops.

The complete measured build passed in **471.90 s** with four workers. All 240 chunk records have `compiled: true`, exit 0, and source hashes matching the committed sources. Chunk times were **6.67–8.68 s**, with **1,758,020 KiB (1.68 GiB)** maximum RSS. The prefix/coverage module took **6.64 s / 654,028 KiB**; the assembly took **1.21 s / 785,344 KiB**. The sum of chunk wall times was 1,849.55 s, explaining the hosted-CI exclusion despite the low peak memory per module.

`lake build SchneewolfMath.Graceful.Small` then passed. The targeted offline audit printed all 19 registered graceful headlines: only `propext` and `Quot.sound` appear, and the exact headline output is:

```text
'SchneewolfMath.Graceful.every_tree_graceful_le_N' depends on axioms: [propext, Quot.sound]
SchneewolfMath.Graceful.every_tree_graceful_le_N (n : Nat) :
  n ≤ 9 → ∀ (par : SchneewolfMath.Graceful.ParentArray n), SchneewolfMath.Graceful.TreeIsGraceful par
```

Receipts: `logs/lean_n9_small.{log,time}` and `logs/lean_n9_axioms.{log,time}`. Generator `--check` passes separately for 6, 7, 8, and 9, including byte-for-byte preservation of the n=8 milestone. The script regression suite passes **17 tests**. The final `verify_lean.sh --ci` passes in **28.05 s / 1,017,740 KiB**, scanning all **1,359 modules** and auditing **115 headlines**:

```text
checked 115 explicit headline theorems
OK: CI build and headline axiom check passed; ALL sources passed policy scan.
```

CI receipts are `logs/lean_n9_ci.{log,time}`. The full unrelated BB4/W(3,3) offline gate was not rerun; the complete graceful n≤9 import closure and its registered headlines were checked directly.

The hosted-CI boundary is explicit:

- `Small8.lean`, all n≤8 certificates, the checker, both structural partition lemmas, and `Statement.lean` are compiled in CI. `Statement.lean` defines `CurrentGracefulBound : Prop := ∀ n ≤ 9, ∀ par : ParentArray n, TreeIsGraceful par`; this is a statement, not a proof of n≤9.
- `Chunks9/*`, `Certificates9.lean`, and `Small.lean` are offline-only. The latter proves `every_tree_graceful_le_9`, the explicit n≤9 `every_tree_graceful_le_N`, and `currentGracefulBound_proved`. The full root `SchneewolfMathBB4.lean` imports this proof.
- The full headline list audits the n≤9 results; the CI list excludes exactly the six explicit n=9 headlines. Both gates still scan **all** sources. A regression test checks the retained statement/lower bound, omitted n=9 imports and headlines, forbidden-token scanning of excluded modules, and rejection of a CI import that would pull in the offline proof.

N=10 is **not attempted** in this phase. It requires 362,880 arrays, nine times n=9, with a more expensive check for every row. At the measured n=9 rate this would already require over an hour with four workers before accounting for the larger per-row cost, and many more modules. The memory split is successful, but the factorial total cost is not comfortable for another milestone in this run. Future work can optimize the checker or formalize a smaller complete enumeration. C1 remains computational through n=24, and the full conjecture remains open.

## 2026-12-08: phase 2b, isomorphism checkpoint

`Iso.lean` defines an explicit permutation of `Fin n` with inverse and defines
`Iso p q` by preservation and reflection of undirected edge membership. The
existing child-first `ParentArray.edges` convention is retained; `Adj` forgets
orientation using `SameEdge`. `iso_equivalence` proves reflexivity, symmetry,
and transitivity for arbitrary n. `treeIsGraceful_iso_iff` proves
`Iso p q → (TreeIsGraceful p ↔ TreeIsGraceful q)` by pulling back a labeling.
The proof transports both vertex and edge bijections, using the strict parent
ordering to rule out two different indices for one undirected edge.

### Canonical count de-risk: stopped at n=7

Checkpoint 1 was committed as `3b49c2e` before the canonical experiment.
The candidate canonical form takes the first parent array in structural
lexicographic enumeration order in each isomorphism class. The implementation
searches finite vertex maps while preserving equality and undirected adjacency;
completed maps also pass an independent injectivity/surjectivity/edge check.
The correctness of this search was not proved before stopping.

The monolithic count reduction grew beyond 12 GiB and was stopped. Splitting
class removals into separate `decide +kernel` equations still hit the 3 GiB
per-process guard on the first n=6 stage. Degree pruning reduced those costs:
all n≤6 equations and the partial count assembly passed, giving **1,1,1,2,3,6**
for n=1..6 (`canonical_count_6` has only `propext`). The zero-based n=7 stage 5
then hit the guard: **3,169,336 KiB observed, 3,145,728 KiB limit**. GNU time
records **3,168,056 KiB peak, 12.13 s**, and the compiler was terminated with
exit 143. That stage filters 481 remaining arrays after selecting the head of
its 482-row input. The guarded scheduler failed after **82.18 s**. N=7 stages
0..4, 6, and 10 passed; 7..9 and the final count assembly were not checked.
This is a chosen resource bound, not a counterexample or an impossibility result.

Per the brief's stop-on-stall instruction, the canonical phase stopped here.
There is no verified n=7 count, no iso-test correctness or canonical uniqueness
proof, no completeness-up-to-iso theorem, and no canonical graceful n≤7 theorem
to compare with `every_tree_graceful_le_N`. The three-checkpoint deliverable is
therefore **incomplete**: only checkpoint 1 is achieved. No n>7 canonical work
was attempted, and the existing n≤9 proof was not changed.

The failed prototype and an explicit-output, reproducible generator are kept
under `experiments/iso-enumeration/` and `scripts/gen_canonical_counts.py`;
generated unfinished modules are outside the active library. All 33 generated
stage/count sources reproduce byte-for-byte. `PartialCounts.lean` records the
accepted n≤6 count assembly. These counts are numeric checks of the candidate
algorithm, not an unproved assertion that it enumerates exactly Iso classes.
The generator's separate rooted-tree string key is used only to propose lists;
Lean recomputes every filtering equation. See C4 and the experiment README.

Receipts: `logs/lean_iso/counts-degree.log`, `counts-unpruned.log`, and
`blocked-stage.{log,time}`. The first CI attempt finished its library build but
its audit raced with newly introduced count sources and reported a missing
object file. The final gate is rerun with only the completed isomorphism module
in the library; `logs/lean_iso/ci.log` records its result. The direct axiom and
partial-count audit is in `logs/lean_iso/axioms.log`.

The first completed final audit detected compiler-generated proof placeholders
(`VertexPerm.refl/symm/trans._elambda_*`) in its declaration census, despite
these not occurring in the headline dependencies. The permutation constructors
are now `noncomputable`, following the existing checker definitions: compiler
specializations are skipped but kernel reduction is unchanged. A focused
whole-namespace declaration census passed after the fix, with the same headline
axioms. The failing audit is preserved as `ci-before-no-codegen.{log,time}`;
the final `ci.{log,time}` receipt is from the rerun after this correction.

Final verification passed in **27.33 s**, peak **1,017,600 KiB**, auditing
**117 headlines**. The exact final line is:

```text
OK: CI build and headline axiom check passed; ALL sources passed policy scan.
```

The full unrelated offline gate was not rerun. The branch retains the accepted
isomorphism checkpoint and this stopped-experiment report; it was not pushed.

## 2026-12-08 — closed at a plateau (Vera, decided with Nina)

- Checkpoint 1 (`Iso.lean`) was fast-forwarded to main at `d2ea93f` and pushed.
- **Dead end (do not retry):** computing canonical representatives by filtering `allParentArrays`. The filter still walks all (n−1)! arrays, so it costs *more* kernel work than checking every array directly. It hit the 3 GiB guard at n=7.
- **The only way forward:** a direct canonical generator that emits only one tree per isomorphism class (~A000055 trees, e.g. WROM / Beyer–Hedetniemi level sequences), together with a proof that it covers every class. We judged this multi-day effort not worth a few more vertices, given the 35-vertex computational record.
- Status: n≤9 kernel-verified (C3), iso invariance kernel-verified (C4). The investigation is closed.
