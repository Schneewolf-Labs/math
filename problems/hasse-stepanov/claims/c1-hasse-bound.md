# C1: Hasse bound for y² = x³ + ax + b over F_p

**Statement.** For a prime p ≥ 5 and a, b ∈ F_p with 4a³ + 27b² ≢ 0 (mod p), let
#E(F_p) = 1 + Σ_{x ∈ F_p} (1 + (x³+ax+b | p)) and a_p = p + 1 − #E(F_p). Then |a_p| ≤ 2√p, i.e. a_p² ≤ 4p.

- **Status:** `tested`, for 5 ≤ p ≤ 1999. This is Hasse's theorem (1933), so it is a known result. Our own status is `tested` because nothing here proves it.
- **Dependencies:** none.
- **Evidence:** `scripts/hasse_check.py` with its defaults (PMAX = 2000, SAMPLES = 300, EXHAUSTIVE_MAX = 200, seed 20261201), 2026-12-01.
  - Coverage: 637,815 nonsingular curves were checked. The 560,830 curves with p ≤ 199 are *every* (a, b); above that the script takes 300 random (a, b) per prime, over all 301 primes 5..1999.
  - **0 violations.** The max of |a_p|/(2√p) is **0.999688**, at p = 1601, (a, b) = (254, 0), a_p = 80 (80² = 6400 ≤ 6404). That curve is y² = x³ + 254x, which has CM by Z[i].
  - The bound is sharp: for every p ≤ 199, every integer t with t² ≤ 4p occurs as some a_p. This matches Deuring/Waterhouse; the theory is recalled from memory and only the data was checked.
  - Known values:
    - y² = x³ − x: a_p = 0 for all 154 primes p ≡ 3 (mod 4), and |a_p| = 2|u| where p = u² + v², u odd, for all 147 primes p ≡ 1 (mod 4).
    - 11a1: a_p equals the coefficient of q^p in q∏(1−qⁿ)²(1−q¹¹ⁿ)² for all 300 good p ≤ 1999. This holds on both the long model and the short model y² = x³ − 13392x − 1080432 (c4 = 496, c6 = 20008). The first ten coefficients also match the tabulated values for 11a.
  - Sato–Tate: for 11a1, a_p/(2√p) has χ² = 4.5 (9 dof) against the semicircle. For the CM curve x³ − x, χ² = 543, because 154/301 of its values are exactly 0.
- **Lean target:** Hasse in full is far off (Mathlib has elliptic curves but, as far as I know, no Hasse bound; this is recalled, not checked). The intended route is Stepanov (C2 → C3), which gives the weaker |a_p| ≤ C√p.
