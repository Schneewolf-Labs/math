# DRAFT (not sent): note to Beierle, Brinkmann and Leander. Needs Nina's approval before sending.

Subject: A short pigeonhole argument settling n=7 class 16 in "Linearly self-equivalent APN permutations in small dimension"

Dear Prof. Beierle, Dr. Brinkmann, Prof. Leander,

We are a small group that machine-checks combinatorial results in the Lean 4 proof assistant. While working through your IEEE TIT 2021 paper (arXiv:2003.12006), we found an elementary argument that seems to settle one of the cases left open in Theorem 3. Before we write anything up, we'd like to ask whether this is already known to you.

**Lemma (orbit-pair capacity).** Let F be an APN permutation of F₂ⁿ with F∘A = B∘F for A, B ∈ GL(n,2). For a ≠ 0, let π(a) be the number of unordered pairs {x, Aⁱx} (i ≥ 1, x ≠ Aⁱx) with x + Aⁱx = a. Then π(a) ≤ 2^{rank(I+B)} − 1. Consequently
Σ_{A-orbits O} C(|O|, 2) ≤ (2^{rank(I+A)} − 1)(2^{rank(I+B)} − 1).

*Proof.*
- The output difference of such a pair is F(x) + Bⁱ F(x) = (I+Bⁱ)F(x). This is a nonzero element of Im(I+B).
- APN allows at most one pair per (input difference, output difference) cell. ∎

This refines the single-step count x ↦ Ax in Baudrin et al. (Des. Codes Cryptogr. 2025, Prop. 2/Cor. 3) by using all powers of A.

**Consequence.** For n = 7, class 16 (A = B = I₂ ⊕ Comp(X⁵+1)):
- Im(I+A) has 16 elements.
- The 24 orbits of length 5 give 240 within-orbit pairs, exactly 16 for each of the 15 nonzero differences.
- Each row allows only 15.

So no APN permutation of F₂⁷ commutes with this A, and Theorem 3 reduces to its items 2 and 3.

The same count also gives one-line proofs for several cases settled by Algorithm 1 in your Table 1:
- n=6: No. 7;
- n=7: Nos. 24, 26;
- n=8: Nos. 14, 15, 16, 23, 27, 31.

It also re-proves n=8 No. 30, which Baudrin et al. already exclude. It excludes none of the "yes" classes.

Both the general row form and the class-16 instance are checked in Lean 4, with no `sorry`, no native code, and standard axioms only:
- `orbit_pair_row`
- `no_apn_perm_dim7_bbl_class16`

They are in https://github.com/Schneewolf-Labs/math, under `SchneewolfMath/APN/`.

[OPTIONAL — include ONLY if the class-23 run completes AND is independently confirmed:]
For n = 7, class 23 (A = B = Comp(X²+X+1)² ⊕ Comp(X³+1)), an exhaustive search found no APN permutation. Pruning used the two-sided centralizer GL(3,4) and the Frobenius normalizer; details: …

We would be grateful to know whether this is already known, or whether you would prefer we handle it in some particular way.

Best regards,
Nina Beerbower, Schneewolf Labs
