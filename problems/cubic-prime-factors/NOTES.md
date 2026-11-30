# NOTES: ω(n³ + n + 1) ≤ 2 ?

## 2026-11-30: computational falsification

Run: `python3 scripts/verify.py 5000` gives exit 0, 3.2 s, Python 3.10.12, and every check PASSes.
Factorisations come from trial division against a prime sieve up to isqrt(f(5000)) + 1 = 353554.
Each one is checked by multiplying it back out, and all 5000 also agree with sympy `factorint`.

- **REFUTED at n = 13:** f(13) = 2211 = 3 · 11 · 67. For n ≤ 12, ω is 1 or 2.
  Hand check: 13³ + 13 + 1 = 2211 = 33 · 67. The multiplication was rechecked by hand on 2026-11-30.
- Smallest n with ω(f(n)) = k (rechecked by hand):
  - k=3: n=13, f = 3·11·67
  - k=4: n=46, f = 97383 = 3·11·13·227
  - k=5: n=436, f = 82882293 = 3·13·17·149·839
  - k=6: n=1099, f = 1327374399 = 3·13·17²·29·31·131
- Distribution of ω over n ≤ 5000: ω=1: 696 · ω=2: 1762 · ω=3: 1712 · ω=4: 680 · ω=5: 138 · ω=6: 12.
  **2542 / 5000 (50.84%) violate the conjecture.** f(n) is prime for 696 n (13.92%) and squarefree for 4326 n (86.52%).
- Mean ω per block of 1000: 2.344, 2.556, 2.605, 2.669, 2.664. It drifts up slowly.
  That fits a log log growth (Erdős–Kac for polynomials, Halberstam; recalled from memory and not re-checked).
  5000 is far too small to test the growth rate itself.

## Local structure (why 3 shows up everywhere)
- n³ + n is always even, so f(n) is always **odd**.
- x³+x+1 has no root mod 2, 5, 7, 19, 41, ... So these primes **never** divide f(n). That is about 1/3 of all primes
  (754/2262 below 20000 have 0 roots, exactly matching the Chebotarev S₃ prediction of 1/3).
- 3 ∣ f(n) ⇔ n ≡ 1 (mod 3). Because f′(1) = 4 ≢ 0 (mod 3), Hensel lifts this to a 3-adic root
  ≡ 1 (mod 3), 7 (mod 9), 7 (mod 27), 61 (mod 81). Checked up to 81 | f(n) ⇔ n ≡ 61 (mod 81).
  So a third of all f(n) are divisible by 3, and 3 appears in most of the small-ω violators.
- disc(x³+x+1) = −31. p = 31 is the only prime with a double root (x ≡ 14 mod 31 is the double root, x ≡ 3 the simple one).
- Fully split primes (3 roots) for p < 20000 are **exactly** the p = a² + ab + 8b² (362 primes, 0 mismatches).
  1 root ⇔ (p/31) = −1, also with 0 mismatches. This is the Hilbert class field of Q(√−31) picture (h = 3).
  The theory is recalled from memory, but the script checked the equivalence numerically.

## Surviving Lemmas
- C2 (local divisibility): proof by checking residues mod 2, 5, 7, 3 and 9. It is a finite check and a good first Lean target (`decide` on `ZMod`).
- C3 (ω unbounded): see claim file. There is an elementary proof: Schur's argument gives infinitely many prime divisors, and CRT finishes.
  Explicit CRT witnesses for k = 3..10 were verified by the script (k=10: n = 3288007598350).

## Dead Ends & Obstructions
- C1 is dead. Don't try to rescue it by excluding the prime 3: n = 35 gives 42911 = 11·47·83 and n = 45 gives 17·31·173,
  so both have 3 distinct primes and no factor 3. Bounding ω by a constant can't work at all, because of C3.
- The natural follow-ups (C5: infinitely many prime values, or infinitely many ω ≤ 2) are open.
  They are Bunyakovsky-type, and sieve theory gets at most "a bounded number of prime factors infinitely often"
  (Richert: P_{g+1} for degree g, so P₄ for this cubic; recalled from memory and not re-checked). Not a Lean target.

## Next
- Lean: (1) `f 13 = 3*11*67` and the negation of C1 (avoid `native_decide`); (2) C2 via `ZMod` `decide`;
  (3) C3 if we want a real formalization exercise.
