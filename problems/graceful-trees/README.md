# Problem: the Graceful Tree Conjecture (Ringel–Kotzig, 1964)

- **Status:** `tested` (computational phase only; nothing here is beyond `tested`).
- **Lean module:** not started. This phase adds no Lean files.
- **Prior-work verdict (2026-12-06):**
  - No kernel-checked exhaustive verification exists, in Lean or any other proof assistant, for all trees up to any n. So there is no reason to pivot away.
  - The computational record is **all trees with ≤ 35 vertices** (Fang 2010; restated in Gallian DS6, Nov 2026).
  - Details and URLs are in [`NOTES.md`](NOTES.md#prior-work-2026-12-06).

## The problem in plain words

Take a tree with n vertices, so it has m = n − 1 edges. Write the numbers 0, 1, …, m on the vertices, each number used exactly once. Then label each edge with the difference of its two endpoint numbers. The labeling is **graceful** if the edge labels are exactly 1, 2, …, m, each once.

Example: the path P5 with vertex labels 0–4–1–3–2 has edge labels 4, 3, 2, 1.

**Conjecture (Ringel, Kotzig; Rosa 1967 "β-valuations"):** *every* tree has a graceful labeling. It has been open for 60 years. Rosa showed that it implies Ringel's conjecture that K_{2m+1} decomposes into 2m+1 copies of any tree with m edges, by cyclic rotation of a graceful copy.

## Why it fits this lab

- **The certificates are trivially kernel-checkable.** A graceful labeling is a finite object, and checking it means sorting m differences. Each "this tree is graceful" fact is a `decide`-sized proof with no search.
- **The real formal content is coverage:** proving that a finite list of certificates covers *every* tree on n vertices up to isomorphism. That is a clean, finite, mechanisable problem: a verified enumerator or canonical form, plus a count. It is the kind of exhaustive kernel check this repo already did for BB(4).
- **No one has done it.**
  - The only formal artefact of the conjecture is a `sorry` statement in google-deepmind/formal-conjectures.
  - Formal positive results cover paths and stars, plus two unreviewed AI-generated families (subcubic lobsters; trees with very many leaves relative to internal vertices) whose Lean builds use `native_decide` or were not rebuilt by anyone independent.
  - A Python check "all trees ≤ 18 vertices" exists in a GitHub repo, but it is not kernel-checked.

## Honest framing

- **The headline conjecture is open, and we do not claim it (C2).** It is also semi-crowded: several AI-math sites (lefttosolve.com, vibemathed.com, formal-conjectures) list it as a target, and AI-generated partial proofs are circulating.
- **Our computational result (C1) re-runs known territory.** It covers n ≤ 24 here, against a published record of 35.
- **Our intended niche:**
  1. A **kernel-only exhaustive verification** of "every tree on ≤ N vertices is graceful" for a modest N (target 12–16 first), including a formally verified coverage argument.
  2. A **certificate library** (`certificates_n1-14.json`, one graceful labeling per isomorphism class) that the Lean phase consumes.

  That would be, as far as we can find, the first kernel-checked small-case verification.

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
