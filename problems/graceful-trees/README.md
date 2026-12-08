# Problem: the Graceful Tree Conjecture (Ringel–Kotzig, 1964)

- **Status:** `lean-verified` for **n ≤ 9** (C3); `tested` for n ≤ 24 (C1). The full conjecture remains open (C2).
- **Isomorphism de-risk (C4):** equivalence and graceful transport proved for all parent arrays; canonical enumeration stopped at an n=7 kernel-count resource limit. See [C4](claims/c4-isomorphism-enumeration.md).
- **Investigation closed (2026-12-08), at a plateau:** filtering parent arrays by a canonical form still visits all (n−1)! arrays, so it cannot beat the n=9 kernel memory wall. Going further would need a *direct* canonical-tree generator (WROM-style) with a completeness-up-to-isomorphism proof. That is a multi-day formalization whose payoff is only a few more vertices. We chose not to pursue it. Anyone who resumes this work should start from `treeIsGraceful_iso_iff`.
- **Lean module:** [`SchneewolfMath/Graceful/Small.lean`](../../SchneewolfMath/Graceful/Small.lean), Lean 4.19.0, standard library only, kernel reduction throughout.
- **Prior-work verdict (2026-12-06):**
  - The prior-work search found no kernel-checked exhaustive verification in Lean or another proof assistant for all trees up to a finite bound. This is the niche pursued here; see the dated search notes for its limits.
  - The computational record is **all trees with ≤ 35 vertices** (Fang 2010; restated in Gallian DS6, Nov 2026).
  - Details and URLs are in [`NOTES.md`](NOTES.md#prior-work-2026-12-06).

## The problem in plain words

Take a tree with n vertices, so it has m = n − 1 edges. Write the numbers 0, 1, …, m on the vertices, each number used exactly once. Then label each edge with the difference of its two endpoint numbers. The labeling is **graceful** if the edge labels are exactly 1, 2, …, m, each once.

Example: the path P5 with vertex labels 0–4–1–3–2 has edge labels 4, 3, 2, 1.

**Conjecture (Ringel, Kotzig; Rosa 1967 "β-valuations"):** *every* tree has a graceful labeling. It has been open for 60 years. Rosa showed that it implies Ringel's conjecture that K_{2m+1} decomposes into 2m+1 copies of any tree with m edges, by cyclic rotation of a graceful copy.

## Why it fits this lab

- **The certificates are trivially kernel-checkable.** A graceful labeling is a finite object, and checking it means sorting m differences. Each "this tree is graceful" fact is a `decide`-sized proof with no search.
- **The real formal content is coverage:** the new parent-array enumerator has a general, proved completeness lemma. No canonical form or external count is needed for the small bound.
- **Prior-work search (2026-12-06):**
  - The only formal artefact of the conjecture is a `sorry` statement in google-deepmind/formal-conjectures.
  - Formal positive results cover paths and stars, plus two unreviewed AI-generated families (subcubic lobsters; trees with very many leaves relative to internal vertices) whose Lean builds use `native_decide` or were not rebuilt by anyone independent.
  - A Python check "all trees ≤ 18 vertices" exists in a GitHub repo, but it is not kernel-checked.

## Honest framing

- **The headline conjecture is open, and we do not claim it (C2).** It is also semi-crowded: several AI-math sites (lefttosolve.com, vibemathed.com, formal-conjectures) list it as a target, and AI-generated partial proofs are circulating.
- **Our computational result (C1) re-runs known territory.** It covers n ≤ 24 here, against a published record of 35.
- **Our formal result (C3):** kernel-only exhaustive verification through nine vertices, with complete enumeration of parent arrays. The eight- and nine-vertex checks use independent prefix-extension chunks.
- The earlier **certificate library** (`certificates_n1-14.json`, one labeling per isomorphism class) remains a computational artifact. The Lean proof uses fresh literal certificates for *all* parent arrays; it does not trust that JSON file or its coverage.

## Kernel-only parent-array result (2026-12-07)

`SchneewolfMath.Graceful.every_tree_graceful_le_N` states:

```lean
∀ n ≤ 9, ∀ par : ParentArray n, TreeIsGraceful par
```

`ParentArray` starts with a root and repeatedly attaches the next vertex to an earlier vertex. This is exactly the preceding-parent representation (`par 0 = 0`, `par i < i` for nonroots). A rooted tree with vertices ordered breadth first has this representation; transporting labels along that renumbering preserves gracefulness. The Lean theorem uses parent arrays as its tree type. It does not contain a separate equivalence with a graph library.

The structural enumeration has **1, 1, 2, 6, 24, 120, 720, 5040, 40320** arrays at n = 1..9, namely (n−1)!; 46,234 in total. There is also one empty array at n = 0, whose empty labeling is accepted. The general lemma is:

```lean
allParentArrays_complete {n : Nat} (par : ParentArray n) :
  par ∈ allParentArrays n
```

The generator emits parent and label list literals. Lean walks the enumerator and certificate rows together, checks row count, keys and label lengths, and runs the proved graceful checker on each *enumerated* array. `decide +kernel` verifies the tables; checker soundness and completeness then give the universal theorem. Python search, factorial assertions, and prior isomorphism counts are outside the trust boundary. `#print axioms` for the headline and completeness lemma reports only `[propext, Quot.sound]`; no custom axioms or compiled proof shortcuts are used.

From the repository root:

```bash
python3 problems/graceful-trees/scripts/gen_parent_arrays.py --max-n 6 --check
python3 problems/graceful-trees/scripts/gen_parent_arrays.py --max-n 7 --check
python3 problems/graceful-trees/scripts/gen_parent_arrays.py --max-n 8 --check
python3 problems/graceful-trees/scripts/gen_parent_arrays.py --max-n 9 --check
# Fresh --profile directory; poll /tmp/graceful-build.log for completion.
setsid nohup python3 scripts/build_lean.py --jobs 4 \
  --target SchneewolfMath.Graceful.Small --profile /tmp/graceful-profile \
  --max-rss-mib 3072 --enforce-rss > /tmp/graceful-build.log 2>&1 < /dev/null &
./scripts/verify_lean.sh --ci
```

For n=8, 24 modules each check 210 arrays obtained by extending one five-vertex prefix. A general structural lemma proves that concatenating these chunks equals `allParentArrays 8`; the finite prefix list equals `allParentArrays 5` by `rfl`. For n=9, 240 modules each check 168 arrays, using three adjacent seven-vertex prefixes and two extensions. The grouped structural lemma proves the same exact concatenation equality.

**Hosted CI proves n≤8** (`Small8.lean`) and compiles the n≤9 proposition in `Statement.lean`. The 240 n=9 checks, `Certificates9.lean`, and the n≤9 headline proof in `Small.lean` are **offline-only**; the full offline root imports them. Both modes scan every Lean source for forbidden proof shortcuts. N=10 is deferred because it requires nine times as many arrays and a larger per-row check; see the measured cost in NOTES.

Fresh certificate-check measurements (detached, warm imports):

| Order | Chunks × rows | Per-chunk wall time | Maximum chunk RSS |
|---|---:|---:|---:|
| 8 | 24 × 210 | 6.67–8.19 s | 1,700,272 KiB (1.62 GiB) |
| 9 | 240 × 168 | 6.67–8.68 s | 1,758,020 KiB (1.68 GiB) |

The n=9 build took 471.90 s with four workers; the final CI gate passed all 115 retained headlines in 28.05 s with warm module artifacts.

See [C3](claims/c3-parent-arrays-lean-verified.md) and [the notebook](NOTES.md) for measurements and scope. The factorial growth is deliberate for this first milestone; isomorphism equivalence and graceful transport are now proved (C4), while the canonical enumeration experiment stopped before its n=7 count checkpoint.

## Current status (2026-12-06)

- `scripts/graceful.py --run 1 24 --jobs 22`: all trees on n = 1..24 are graceful (counts = A000055, 0 fails); n = 24 has 39,299,897 trees.
- Every tree count matches OEIS A000055, and the trees are pairwise non-isomorphic (canonical-form check).
- `certificates_n1-14.json`: 5,447 labelings, one per isomorphism class for n = 1..14. `--verify-certs` re-checks them: ALL OK.
- `scripts/graceful.py --selftest` (< 1 s on this machine) checks:
  - the A000055 counts for n ≤ 13, and the WROM generator against an independent leaf-extension enumerator for n ≤ 11;
  - that the verifier accepts known labelings of P5 and K_{1,5} and rejects bad ones;
  - the complete search against brute force (n ≤ 7) and against cycles C3..C9 (graceful iff n ≡ 0, 3 mod 4), which exercises the "none" path;
  - that labelings are found for all trees n ≤ 11.

## How to run

```bash
cd problems/graceful-trees
python3 scripts/graceful.py --selftest                       # < 60 s (≈ 0.2 s here)
python3 scripts/graceful.py --run 1 20 --jobs 22 --cert-max 14 --cert-out certificates_n1-14.json   # ≈ 50 s
python3 scripts/graceful.py --run 21 24 --jobs 22            # ≈ 57 min on 22 cores (n=24 alone ≈ 38 min)
python3 scripts/graceful.py --verify-certs certificates_n1-14.json
```

The script uses the standard library only and is deterministic: the WROM order is fixed, and the restart seeds are fixed. It exits nonzero if any tree is not labelled, if any count differs from A000055, or if any duplicate appears.

## Method (short)

- **Enumeration:** the WROM constant-time free-tree generator (Wright–Richmond–Odlyzko–McKay 1986) on level sequences. Its output is cross-checked by an AHU canonical form (centre/bicentre rooted) for distinctness, and by count against A000055.
- **Search:**
  - **Edges are labelled by difference, largest first.** The edge labelled m must join the vertices labelled 0 and m. At each step, the largest unrealised difference d has to be placed on some edge whose endpoints get labels {a, a + d}.
  - **The complete search allows two kinds of placement:** extend from a vertex that is already labelled, or start a fresh edge whose endpoints are both unlabelled.
  - **Symmetry breaking:** the complement f ↦ m − f means only one orientation of the 0–m edge needs to be tried, and interchangeable twin leaves are tried only once.
  - **Two phases:**
    1. Up to 40 seeded, budgeted, *connected-only* attempts. These are incomplete and only used to find labelings.
    2. If those all fail, the complete search, whose "none" answer is authoritative. It was never needed for n ≤ 24.
- **Verifier:** `is_graceful(edges, n, f)` checks that f is a bijection onto {0..m} and that the sorted edge differences are exactly 1..m. Every reported labeling passes it.

## Claim family summary

| ID | Statement | Status | Artifact |
|----|-----------|--------|----------|
| C1 | Every tree on ≤ N vertices is graceful; tree counts match A000055 | `tested` (N = 24) | `claims/c1-small-trees-graceful.md` |
| C2 | Graceful Tree Conjecture (all trees), open since 1964 and **not claimed** | `conjectured` | `claims/c2-ringel-kotzig.md` |
| C3 | Every parent array on ≤ 9 vertices is graceful, complete parent-array coverage | `lean-verified` | `claims/c3-parent-arrays-lean-verified.md` |
| C4 | Parent-array isomorphism equivalence and graceful transport; canonical enumeration incomplete | `lean-verified` transport; count de-risk stopped at n=7 | `claims/c4-isomorphism-enumeration.md` |
