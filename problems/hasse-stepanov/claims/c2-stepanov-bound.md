# C2: Stepanov's auxiliary polynomial exists and gives #{x : f(x)^c = ±1} ≤ p/2 + C√p

**Statement.** Let p be prime, f ∈ F_p[x] a squarefree cubic (m = 3), c = (p−1)/2, and S_a = {x : f(x) ≠ 0, f(x)^c = a} for a = ±1. The construction is that of [IK] §11.6:
- R = f^L · Σ_{j<J} (r_j + s_j f^c) x^{jp}, with deg r_j, s_j ≤ K−1.
- The conditions σ^(k) ≡ 0 for k < ℓ, as in [IK] (11.25).

For the parameter sets below, this homogeneous linear system has a nonzero solution and the resulting R is ≠ 0. R vanishes to order ≥ ℓ on S_a (on S_a ∪ {f = 0} when L = ℓ). Hence |S_a| ≤ ⌊deg R / ℓ⌋, and:
- **tuned** (L = 0): |S_{±1}| ≤ p/2 + C√p with **C = 2.040** (realised maximum over the run), with a-priori parameter bound ≤ p/2 + 2.430√p;
- **IK** (L = ℓ = 1 + ⌊√p/2⌋, K − 1 = c − m, J = ⌈ℓ(c + 2m(ℓ−1))/p⌉): |S_1 ∪ {f = 0}| ≤ p/2 + 5.782√p over the run, which is below [IK]'s own (11.26) value c + 4m√p.

- **Status:** `tested`, for exactly:
  - p ∈ {53, 59, 101, 151, 211, 307, 401, 503, 599};
  - f ∈ {x³ + x + 1, x³ − x, x³ − 16x + 16} (all three are nonsingular at all nine primes, so none were skipped);
  - 81 systems solved: 27 IK (a = +1) and 54 tuned (a = +1 and a = −1).

  This is a numerical check of a construction whose proof is standard ([IK] Prop. 11.18, Lemma 11.19, Thm 11.13). Our own status stays `tested` because we have no proof write-up or formalization of our tuned variant.
- **Dependencies:** none. C3 would make pieces of it `lean-verified`.
- **Evidence:** `python3 scripts/stepanov_toy.py`, run detached via `scripts/run_full_stepanov.sh`. The log is `stepanov_full.log` (2026-12-01, `elapsed 716.3s`, `ALL CHECKS PASSED`, `rc=0`, 459 PASS lines, 0 FAIL). For every case the script checked:
  - (i) a nonzero kernel vector exists, found by banded Gaussian elimination mod p and re-checked against every equation;
  - (ii) R ≠ 0;
  - (iii-a) ∏_{x∈S}(X − x)^ℓ divides R;
  - (iii-b) E^k R(x) = 0 for all k < ℓ. This was checked at every point of S for p < 250, and at about 40 evenly spaced points of S for larger p;
  - (iv) |S| ≤ ⌊deg R/ℓ⌋ ≤ a-priori bound. For the tuned parameters it also checked bound < p;
  - self-tests: E^i(f^e) = f^{e−i}H_i, and 2N₊₁ = p − z − a_p.

## Numbers (from `stepanov_full.log`)

| p | tuned (ℓ,J,K) | unknowns / rank | tuned bound | ratio (bound−p/2)/√p | IK (ℓ,J,K,L) | IK bound | IK ratio |
|---|---|---|---|---|---|---|---|
| 53 | (6,4,25) | 200 / 174 | 40 | 1.854 | (4,4,24,4) | 62 (≥ p, trivial) | 4.876 |
| 59 | (6,4,25) | 200 / 174 | 45 | 2.018 | (4,4,27,4) | 69 (≥ p, trivial) | 5.142 |
| 101 | (8,5,45) | 450 / 400 | 71 | 2.040 | (6,5,48,6) | 95 | 4.428 |
| 151 | (7,4,64) | 512 / 475 | 100 | 1.994 | (7,6,73,7) | 143 | 5.493 |
| 211 | (12,7,103) | 1442 / 1320 | 134 | 1.962 | (8,6,103,8) | 174–175 | 4.716–4.785 |
| 307 | (14,8,141) | 2256 / 2086 | 189 | 2.026 | (9,6,151,9) | 225 | 4.081 |
| 401 | (16,9,185) | 3330 / 3104 | 241 | 2.022 | (11,8,198,11) | 313 | 5.618 |
| 503 | (18,10,235) | 4700 / 4410 | 297 | 2.029 | (12,8,249,12) | 360 | 4.838 |
| 599 | (20,11,291) | 6402 / 6040 | 349 | 2.023 | (13,9,297,13) | 441 | 5.782 |

Notes on the table:
- The tuned bound is the same for all three f and for a = ±1, because deg R depends only on the parameters in every case. The IK bound varies by at most 1.
- **Two-sided a_p bound.** Combine N₊₁ ≤ B₊₁, N₊₁ = p − z − N₋₁ ≥ p − z − B₋₁, and a_p = p − z − 2N₊₁. This gives an interval containing the true a_p in all 27 (p, f) cases. Its worst constant is |a_p| ≤ **2.213** · 2√p (p = 59, f = x³ − x, interval [−34, 34]). Hasse's constant is 1.
- **IK's parameters versus their stated bound.** IK's hypotheses (p > 8m, m < ℓ ≤ p/8, p > 4m²) first hold at p = 37 for m = 3. Their **a-priori** degree bound is ≥ p for every prime p < 167. The **realised** bound ⌊deg R/ℓ⌋ was trivial at p = 53 and 59 only; at 101 and 151 the realised deg R came in under the a-priori one. [IK]'s Theorem 11.13 (|N − q| < 24√q) is vacuous for q ≤ 576 when m = 3.

## Asymptotic note (parameter arithmetic only, NOT a solved system)

For p = 1009, 10007, 100003, 1000003 the script only *chooses* tuned parameters and evaluates the a-priori ratio. It gives 2.408, 2.464, 2.446, 2.449. That is consistent with the back-of-envelope optimum √(m(m−1)) = √6 ≈ 2.449 for m = 3, derived as follows:
- Take ℓ ≈ √(2p/3), J ≈ ℓ/2 + mℓ²/(2p), K ≈ p/2.
- Then the error term ≈ mℓ/2 + (m−1)p/(2ℓ), and minimising over ℓ gives √(m(m−1)p).

The systems there have 1.4·10⁴ to 4·10⁸ unknowns and were **not** solved. With IK's parameters the a-priori ratio drifts toward about 7 by p ≈ 10⁵ (6.968 at p = 100003; computed during the session, not in the log). That is below their stated 4m = 12.
