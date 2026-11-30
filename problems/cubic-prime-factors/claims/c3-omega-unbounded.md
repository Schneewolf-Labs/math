# C3: ω(n³ + n + 1) is unbounded

**Statement.** For every k there is n ≥ 1 with ω(f(n)) ≥ k.

- **Status:** `informal` (the sketch below is complete in my judgment, but not refereed or formalized).
- **Sketch.**
  1. *(Schur)* Infinitely many primes divide some f(n). Suppose p₁,…,p_r were all of them, and let P = p₁⋯p_r.
     Then f(mP) ≡ f(0) = 1 (mod each p_i), and f(mP) > 1 for m ≥ 1. So f(mP) has a prime factor outside the list, a contradiction.
  2. *(CRT)* Pick distinct primes p₁,…,p_k and roots r_i with p_i ∣ f(r_i). By CRT choose n ≡ r_i (mod p_i).
     Then every p_i divides f(n), so ω(f(n)) ≥ k.
- **Evidence:** `scripts/verify.py` section 7a gives CRT witnesses for k = 3..10 using primes 3, 11, 13, 17, 23, 29, 31, 37, 43, 47.
  For example, k = 10 gives n = 3288007598350, and divisibility was checked directly. Section 7b found the true minima by brute force:
  13, 46, 436, 1099 for k = 3..6, which are far below the CRT witnesses.
- **Lean target:** a moderate formalization exercise (Schur argument + `Nat.chineseRemainder`). Not started.
