# Problem: Distinct prime factors of n³ + n + 1

- **Status:** `refuted` (computational, hand-checkable). Smallest counterexample: **n = 13, f(13) = 2211 = 3 · 11 · 67**.
- **Lean module:** not started (no Lean files yet).
- **Origin / References:** question from Nick, 2026-11-30.

## Informal Statement

Let f(n) = n³ + n + 1. The conjecture was: for every integer n ≥ 1, ω(f(n)) ≤ 2, where ω counts
*distinct* prime factors.

This fails at n = 13, and badly in general: 50.84% of n ≤ 5000 break it, and ω(f(n)) is unbounded
(CRT argument, claim C3).

- Script: `scripts/verify.py [LIMIT]` (default 5000, pure stdlib, ~3 s, exit 0 iff every check passes)
- Notebook: `NOTES.md`

## Claim Family Summary

| ID | Statement | Status | Artifact |
|----|-----------|--------|----------|
| C1 | ω(f(n)) ≤ 2 for all n ≥ 1 | `refuted` (n = 13) | `claims/c1-at-most-two-primes.md` |
| C2 | Local divisibility: 2, 5, 7 never divide f(n); 3 ∣ f(n) ⇔ n ≡ 1 (mod 3); 9 ∣ f(n) ⇔ n ≡ 7 (mod 9) | `informal` (finite residue check) | `claims/c2-local-divisibility.md` |
| C3 | ω(f(n)) is unbounded | `informal` (CRT + Schur) | `claims/c3-omega-unbounded.md` |
| C4 | Root count of x³+x+1 mod p: 1 root ⇔ (p/31) = −1; 3 roots ⇔ p = a² + ab + 8b² (p ≠ 3, 31) | `tested` (p < 20000) | `claims/c4-splitting-primes.md` |
| C5 | Infinitely many n with f(n) prime (or with ω(f(n)) ≤ 2) | `conjectured` (open, Bunyakovsky-type) | `claims/c5-infinitely-many-small-omega.md` |
