# C3: First Lean target — the Stepanov counting lemma

- **Status:** `conjectured` (as a *formalization target*). The math is standard ([IK] Lemmas 11.16, 11.17, 11.19). Nothing has been formalized.
- **Dependencies:** none mathematically. C2 is the numerical evidence that the mechanism produces the bound.
- **Infrastructure:** this needs **Mathlib**, which the repo does not have (Lean v4.19.0, `lakefile.toml` with no dependencies). Adding it means pinning a Mathlib revision compatible with v4.19.0, or bumping the toolchain. The Mathlib API below is recalled from memory and has **not** been checked against a checkout: `Polynomial.hasseDeriv` with its Leibniz rule `hasseDeriv_mul`, `Polynomial.rootMultiplicity`, `Polynomial.card_roots'`, `Polynomial.count_roots`, `ZMod p`, `Polynomial.expand`, and `FiniteField.frobenius`/`ZMod.pow_card`.

## Why this piece

Stepanov's proof has four parts:
- (a) the multiplicity lemma: Hasse derivatives vanish ⇒ (X − a)^ℓ ∣ R;
- (b) the derivative trick: E^k(h(X, X^p)) = (E^k_X h)(X, X^p) for k < p;
- (c) nonvanishing: R ≠ 0 if f is not a square and the degrees are < p/2;
- (d) existence of a nonzero solution of the linear system, plus the parameter arithmetic.

Parts (a)–(c) are the *ideas*. Part (d) is dimension counting (rank–nullity over `ZMod p`) plus inequality bookkeeping. That bookkeeping is exactly what C2 shows is delicate at small p: IK's parameters are trivial for p < 167. The smallest self-contained statement that still captures "multiplicity ⇒ counting" is (a) plus the final count.

## Statement (target C3a — smallest)

For a field K, a nonzero R ∈ K[X], ℓ ∈ ℕ and a finite set S ⊆ K: if (hasseDeriv k R).eval a = 0 for all a ∈ S and all k < ℓ, then ℓ · |S| ≤ natDegree R.

Sketch: for each a, Taylor expansion gives (X − a)^ℓ ∣ R. The factors are pairwise coprime, so ∏_{a∈S} (X − a)^ℓ ∣ R. Taking degrees finishes it.

## Follow-ups, in order

- **C3b (derivative trick, [IK] Lemma 11.17):** over `ZMod p`, for k < p, hasseDeriv k (X^{jp} * h) = X^{jp} * hasseDeriv k h. Proof: binom(jp, i) ≡ 0 mod p for 0 < i < p, via Lucas or `Nat.Prime.dvd_choose`.
- **C3c (nonvanishing, [IK] Lemma 11.19):** for f ∈ (ZMod p)[X] squarefree of positive degree and r_j, s_j of degree < K with 2(K−1) + deg f < p: Σ_j (r_j + s_j f^((p−1)/2)) X^{jp} = 0 ⇒ all r_j = s_j = 0.
- **C3d (the bound):** a fully explicit Stepanov bound for one fixed cubic, say f = X³ + X + 1, for all p ≥ p₀: #{x : f(x)^((p−1)/2) = 1} ≤ p/2 + C√p. The constant could be IK's 4m = 12, or our tuned ≈ 2.45 + o(1). This needs (d) as well.

The milestone would be C3d, the first fully elementary RH-for-curves-type bound in this repo.
