# C1: ω(n³ + n + 1) ≤ 2 for all n ≥ 1

- **Status:** `refuted`
- **Counterexample:** n = 13, f(13) = 2211 = 3 · 11 · 67. It is the smallest one; n = 1..12 all have ω ≤ 2.
- **Evidence:** `scripts/verify.py` section 2. Factorisation verified by multiplication and by sympy.
- **Scale of failure:** 2542 of n ≤ 5000 (50.84%) have ω ≥ 3, and the first n with ω = 6 is 1099.
- **Lean target:** `¬ ∀ n ≥ 1, (Nat.primeFactors (n^3+n+1)).card ≤ 2`, witnessed by n = 13. Not started.
