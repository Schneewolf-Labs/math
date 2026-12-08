# Dimension-8 APN permutations with a linear self-equivalence: open cases (literature check, Vera, 2026-12-08)

## Source
- Beierle, Brinkmann, Leander, "Linearly Self-Equivalent APN Permutations in Small Dimension", arXiv:2003.12006v3 (IEEE TIT 2021).
- Local copy: `bbl2020.pdf` (sha256 e0837120…b487), text in `bbl2020.txt`.

## What they proved
- An LE-automorphism of F is a pair of linear permutations (A, B) with F∘A = B∘F.
- The paper classifies these pairs up to similarity and cycle type: 32 tuples for n = 8.
- Propositions 4 and 5 exclude 15 of them. Exhaustive tree search (their Algorithm 1) excludes 15 more.
- **Theorem 4:** if F is an 8-bit APN permutation with a non-trivial LE-automorphism, then F is CCZ-equivalent to a permutation G with G∘A = A∘G for one of two choices of A:
  1. **class 22:** A = Comp(X⁴+X³+X²+X+1) ⊕ Comp(X⁴+X³+X²+X+1). Order 5, and no nonzero fixed points. On F_16² it acts as multiplication by a primitive 5th root of unity.
  2. **class 30:** A = I₂ ⊕ Comp(X²+1)³. An involution with 32 fixed points.
- For these two classes they could not finish the exhaustive search. A randomized search ran ≥ 128 CPU-days per class and found nothing.
- Section 6 states it as an **open problem**: "settle the cases described in Theorems 3 and 4, i.e., show that those cases contain no APN permutations."

## Follow-ups found (none settles the permutation question)
- **Kuznetsov, arXiv:2606.11967 (Jun 2026):** quadratic APN *functions* in the class-22 commutant. Quadratic APN *permutations* cannot exist in even dimension (Nyberg), so this is not relevant to permutations.
- **arXiv:2611.18358 (Nov 2026):** quadratic APN functions of F_2^10 with a prime-order self-equivalence. Different dimension, and again functions rather than permutations.
- Targeted searches for settling classes 22 or 30, for SAT treatments, and for follow-ups to Theorem 4 returned nothing.

## UPDATE 2026-12-08 (evening): class 30 is already settled
Baudrin et al. (*Des. Codes Cryptogr.* 2025, ePrint 2024/1678), Cor. 3 + Rem. 1, gives dim Fix(A) + dim Fix(B) ≤ n + 1 for APN F with F∘A = B∘F. Class 30 violates it (5 + 5 > 9). We found this via arXiv:2611.18358, eq. (2). **Only class 22 remains open**, as far as we know. See the NOTES correction.

## Status of our claim (superseded for class 30)
- As of 2026-12-08, in our search, classes 22 and 30 are **open**.
- Settling either one would be **new**, in one of two ways:
  - an APN permutation in the class, which would be a major find: the first even-dimension example beyond n = 6;
  - a complete proof that the class contains none. This closes half of the BBL n = 8 open problem.
- Before any public claim:
  - re-search, including Google Scholar and the authors' pages;
  - email the authors if a result is found.

## Dimension 7: open cases of BBL Theorem 3 (forward-citation check, 2026-12-08 evening)
- Check done BEFORE any compute: all 17 papers citing arXiv:2003.12006 on Semantic Scholar (`bbl2020_citations_semanticscholar_2026-12-08.json`), read by title and abstract.
  - None settles a Theorem 3 case. "On Known APNs" (2026) and "Spectral moment… Dublin" (2025) are about dimension 6.
  - 2611.10269 and 2611.18358 are about quadratic functions in even dimension.
  - Baudrin et al. 2025 gives only the fixed-space bound.
- **BBL Theorem 3:** a non-monomial-class APN permutation of F₂⁷ with a non-trivial LE-automorphism is CCZ-equivalent to G with G∘A = A∘G, where A is one of:
  1. I₂ ⊕ Comp(X⁵+1): order 5, dim Fix = 3
  2. I₁ ⊕ Comp(X³+1)²: order 3, dim Fix = 3
  3. Comp(X²+X+1)² ⊕ Comp(X³+1): order 3, dim Fix = 1
- Baudrin bound check: dim Fix(A) + dim Fix(B) ≤ 8 holds for all three (6, 6, 2), so the bound **excludes none**.
- Status: all three are open in our search.
- Any solution found must be compared with the known n = 7 monomial APN classes before claiming anything is "new".
