# C5: The orbit-pair capacity lemma, and BBL's n=7 class 16 is impossible

**Status:** `lean-verified` (2026-12-08) for the n=7 class-16 consequence: `SchneewolfMath.APN.no_apn_perm_dim7_bbl_class16 : ¬ ∃ F : Nat → Nat, IsPermOn 7 F ∧ IsAPN 7 F ∧ CommutesOn 7 F bblN7C16` (`SchneewolfMath/APN/SelfEquivC16.lean`; statement-level definitions `bblN7C16`, `CommutesOn` in `SchneewolfMath/APN/SelfEquiv.lean` with kernel sanity theorems `bblN7C16_columns`, `bblN7C16_isHom`, `bblN7C16_isPerm`, `bblN7C16_pow5`, `bblN7C16_ne_id`, `bblN7C16_fixed_points`). Axioms `[propext, Classical.choice, Quot.sound]`. Also kernel-checked, as a re-proof of a **known** result (Baudrin et al. 2025): `SchneewolfMath.APN.no_apn_perm_dim8_bbl_class30` (`SchneewolfMath/APN/SelfEquivC30.lean`). **Row form, general n (lean-verified 2026-12-08):** `SchneewolfMath.APN.orbit_pair_row` (`SchneewolfMath/APN/OrbitCapacity.lean`) proves the row form for every `n`, every APN permutation `F` and arbitrary maps `A`, `B` (no linearity or bijectivity assumed; only `A` preserves `[0,2^n)` and `F∘A = B∘F` there): a list of within-`A`-orbit pairs `(x, i)` with `Aⁱx = x ⊕ a`, pairwise neither equal nor differing by `a`, is no longer than any list `S` containing every nonzero `Bⁱv ⊕ v` (e.g. `Im(I+B) \ {0}`). The class-16 theorem is re-derived from it as `no_apn_perm_dim7_bbl_class16_via_row`, and `cube3_frobenius_row` instantiates it on a real APN permutation (x³ on GF(8), A = B = Frobenius) as a non-vacuity check. Axioms `[propext, Classical.choice, Quot.sound]`. The summed form is still proved only informally below.
**Novelty:** new **to our knowledge** (2026-12-08 check, see bottom). The argument is elementary; we would ask the authors before any public "first" claim.

## Statement (lemma)
- **Setup:**
  - F : F₂ⁿ → F₂ⁿ is an APN permutation.
  - A, B ∈ GL(n, 2) with F∘A = B∘F.
  - r_A = rank(I+A) and r_B = rank(I+B).
- **Notation:** for a ≠ 0, let π(a) be the number of unordered pairs {x, Aⁱx} (x ≠ Aⁱx, i ≥ 1) with x + Aⁱx = a. In other words, π(a) counts the pairs *inside one A-orbit* that have difference a.
- **Conclusion:**
  - (row form) π(a) ≤ 2^{r_B} − 1 for every a ≠ 0;
  - (summed form) Σ_{A-orbits O} C(|O|, 2) ≤ (2^{r_A} − 1)(2^{r_B} − 1).

## Proof
1. **Input differences lie in Im(I+A).** Take x in an A-orbit and i ≥ 1. Then x + Aⁱx = (I+Aⁱ)x, and I+Aⁱ = (I+A)(I+A+…+A^{i−1}). So the input difference a lies in Im(I+A), and a ≠ 0.
2. **Output differences lie in Im(I+B).** F(Aⁱx) = BⁱF(x), so the output difference is F(x) + F(Aⁱx) = (I+Bⁱ)F(x) ∈ Im(I+B). It is nonzero because F is injective.
3. **APN gives at most one pair per (a, b) cell.** For fixed a ≠ 0 and b, APN says F(y+a) + F(y) = b has at most two solutions y, i.e. at most one unordered pair {y, y+a}.
   - So, for fixed a, distinct unordered pairs with input difference a have distinct output differences.
   - There are at most 2^{r_B} − 1 of those, which gives the row form.
4. **Summed form.** Sum the row form over the 2^{r_A} − 1 nonzero values a ∈ Im(I+A). Each within-orbit unordered pair is counted exactly once. ∎

**Comparison with Baudrin et al. 2025:** their Prop. 2 / Cor. 3 counts only the single-step transitions x ↦ Ax, i.e. i = 1. Using every power i is what gives the extra C(|O|, 2) factor.
- **Prime order:** suppose A = B has prime order p, and k = dim Fix(A), so r = n − k. All non-fixed orbits then have length p. The summed form becomes 2^{k−1}(p − 1) ≤ 2^{n−k} − 1.
- **Example, p = 5 (n=7 class 16):** this forces k ≤ (n−2)/2. Baudrin's bound only gives k ≤ (n+1)/2.

## Consequence: BBL n=7 class 16 is impossible
BBL (IEEE TIT 2021, arXiv:2003.12006), Theorem 3 item 1, Table 1 n=7 No. 16, marked "?".
- **The class:** A = B = I₂ ⊕ Comp(X⁵+1). This is a cyclic shift of 5 coordinates, so the order is 5.
  - Fix(A) has dimension 3: 8 points.
  - The other 120 points fall into 24 orbits of length 5.
  - W = Im(I+A) has dimension 4: 16 points.
- **The count:** there are 24·C(5,2) = 240 within-orbit pairs, exactly 16 for each of the 15 nonzero a ∈ W. But each row allows at most |W \ {0}| = 15.
- **Hence no APN permutation of F₂⁷ commutes with A.** Theorem 3 therefore reduces to its items 2 and 3 (n=7 classes 22 and 23).

## Consistency check (`scripts/orbit_pair_capacity.py`, an independent implementation by Vera)
The script parses all BBL class lists for n = 6, 7, 8 (76 classes) and applies the row and summed forms.
- **No false exclusions.** None of BBL's "yes" classes is excluded: n=6 No. 5 (Dillon), and n=7 Nos. 1, 4, 5, 7, 8, 9, 10 (monomials).
- **Exclusions:** every class the lemma excludes is marked "no" (or "?") in BBL Table 1.
  - n=6: 7, 8, 13, 16, 17
  - n=7: 12–16, 20, 21, 24–27
  - n=8: 14–18, 23, 24, 26, 27, 30, 31
- **New and reproved cases:**
  - n=7 class 16 is newly settled.
  - n=8 class 30 is re-proved (already known, via Baudrin et al.).
  - Several classes BBL settled only by computer search, "no (Alg. 1)", get a one-line proof: n=6 No. 7, n=7 Nos. 24, 26, and n=8 Nos. 14, 15, 16, 23, 27, 31.
- **Not excluded:** n=7 classes 22 and 23, and n=8 class 22.
- Codex's dim-7 phase 0 (NOTES, "Dim 7 phase 0") found the same class-16 obstruction independently.

## Novelty check (2026-12-08)
- **Citing papers:** all 17 Semantic Scholar citers of BBL (`literature/bbl2020_citations_semanticscholar_2026-12-08.json`), read by title and abstract.
- **Baudrin et al. 2025, full text** (ePrint 2024/1678, fetched via the Wayback Machine, `literature/baudrin2024_1678.pdf`):
  - its bound uses single steps only;
  - its Remark 1 applies the bound only to n=8 class 30.
- **arXiv:2611.18358:** its Lemmas 4–6 concern quadratic functions with self-equivalences up to an affine term. That is a different setting, and it does not state this bound.
- **Not checked:** Google Scholar full-text search, and the authors' theses.
