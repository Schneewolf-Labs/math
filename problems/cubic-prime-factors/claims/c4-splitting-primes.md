# C4: Root counts of x³ + x + 1 mod p

**Statement.** For primes p ∉ {3, 31}, the number of roots of x³+x+1 mod p is:
- 3 ⇔ p = a² + ab + 8b² for some integers a, b
- 1 ⇔ (p/31) = −1
- 0 otherwise.
The prime 31 is the only one with exactly 2 roots (a double root at 14, a simple root at 3). disc = −31.

- **Status:** `tested`. For 3 < p < 20000, p ≠ 31, both equivalences hold with 0 mismatches (2259 primes, 362 fully split).
  Root-count fractions below 20000: 0.3333 / 0.5062 / 0.1600, against the Chebotarev S₃ prediction of 1/3 / 1/2 / 1/6.
- **Why it should be true (from memory, not re-checked):** −31 is not a square, so the Galois group is S₃.
  By Stickelberger, the discriminant is a nonsquare mod p exactly when Frobenius is a transposition, which is the 1-root case.
  Quadratic reciprocity gives (−31/p) = (p/31). The splitting field is the Hilbert class field of Q(√−31) (class number 3),
  and a prime splits completely there exactly when it is represented by the principal form a² + ab + 8b².
- **Evidence:** `scripts/verify.py` section 6.
- **Lean target:** the 1-root half might be reachable. The class-field half is not realistic in current Mathlib.
