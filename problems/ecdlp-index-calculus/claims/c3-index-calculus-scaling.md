# C3: m = 2 index calculus over F_p does not beat rho on toy curves (exponents ≈ 1 and ≈ 2/3 vs 1/2)

**Scope: m = 2 decompositions only** (R = ±F1 ± F2, using S3). Larger m (S4 and up), Gröbner-basis or other algebraic decomposition, and alternative factor bases (Petit–Kosters–Messeng rational maps, etc.) are **not tested here**. This claim is about our two concrete m = 2 algorithms at sizes up to 2^32. It says nothing about asymptotics beyond what the cost model explains.

**Statement.** On random prime-order curves over F_p (n ≈ p), with factor base F = {(x, y) ∈ E : 0 ≤ x < B} (one point per abscissa, |F| ≈ B/2):

1. **Yield.** The expected number of decompositions R = ±F_i ± F_j per random R is λ = 2|F|²/(n−1), and P(≥ 1) ≈ 1 − e^{−λ}.
2. **Semaev variant** (`--decomp semaev`: for every x1 ∈ F solve the quadratic S3(x1, X, x_R) = 0 by Tonelli–Shanks, keep roots X < B in F). Total cost is Θ(n), independent of B. Fitted op-count exponent **0.999**.
3. **Table variant** (`--decomp table`: precompute x(F_i ± F_j) for all i ≤ j, then hash-look up x_R). Total cost is Θ(n^{2/3}) at the optimum |F| ≈ n^{1/3}. Fitted op-count exponent **0.664**.
4. Both lose to Pollard rho (exponent ≈ 0.5) on the same curves and targets, and the ratio grows with n.

- **Status:** `tested`, for 2^16 ≤ n ≤ 2^24 (Semaev variant) and 2^16 ≤ n ≤ 2^32 (table variant).
- **Dependencies:** C2 (S3 correct), `ec.py` (prime-order curves), C1's rho implementation (the comparison baseline).

## Heuristic for the yield (what we compare against)

- Reachable abscissae: pairs i < j contribute two values each, x(F_i + F_j) and x(F_i − F_j). Doublings contribute one each, x(2F_i). That gives |F|(|F| − 1) + |F| = |F|².
- A uniformly random R ≠ O has one of (n − 1)/2 abscissae (n is odd and prime, so there is no 2-torsion).
- So the expected number of decompositions per trial is λ = |F|² / ((n−1)/2) = 2|F|²/(n−1) ≈ B²/(2n). Assuming Poisson behaviour, the hit fraction is ≈ 1 − e^{−λ}.

**Measured vs predicted:**
- **Semaev runs:** 20 (size, B) cells, with λ from 2·10⁻³ to 2.3. The ratio of measured to predicted yield per trial ranges over **0.94–1.15, mean 1.004**.
- **Table runs:** 23 cells, with λ from 6·10⁻⁶ to 3·10⁻². The ratio ranges over **0.85–1.05, mean 0.998**.
- The hit fraction tracks 1 − e^{−λ} in every cell. For example, at 2^24 with B = 8192: hit fraction 0.844 against 0.846 predicted.
- The deviations are consistent with sampling noise. The smallest-λ cells have the fewest hits; e.g. 2^16, B = 16 (table) has λ ≈ 2.5·10⁻³ and only ~11 relations per instance.

## Cost model

**Relations needed.** Online sparse elimination stops when the k column is determined. Measured relations/|F| = **1.18–1.66** across all cells, so take c ≈ 1.5.

**Semaev variant.**
- Each trial costs |F| ≈ B/2 quadratic solves (one modular square root each, plus one inversion when the discriminant is a square).
- Trials needed ≈ c|F| / λ = c n / (2|F|), i.e. ∝ n/B² trials per relation times ∝ B relations.
- Total ≈ |F| · c n/(2|F|) = **c n / 2 quadratic solves, independent of B.**
- Measured: total quadratic solves / n = **0.61–0.76** at the best B. The cost is flat across a 2^4–2^6 range of B within each size; e.g. at 2^24, 12.2M–14.3M solves for B from 128 to 8192.
- A larger factor base buys a higher yield per trial at an exactly proportional cost per trial. Over F_p there is no way to test "does R decompose" faster than scanning x1.

**Table variant.**
- Precomputation costs ≈ |F|² group ops. Each trial is one group op plus one hash lookup.
- Trials ≈ c n / (2|F|).
- Total ≈ |F|² + c n/(2|F|). This is minimized at |F| ≈ (c n / 4)^{1/3}, giving **Θ(n^{2/3})**.
- Measured best |F| (by wall time):

  | n | 2^16 | 2^20 | 2^24 | 2^28 | 2^32 |
  |---|------|------|------|------|------|
  | best \|F\| | 32 | 33 | 252 | 510 | 1028 |
  | n^{1/3} | ≈ 40 | ≈ 100 | ≈ 256 | ≈ 645 | ≈ 1625 |

  Only power-of-2 B values were scanned, so this is coarse. At 2^16 and 2^20 the B grid was coarse and the minimum is shallow.
- (This variant does not use Semaev's polynomial at all. It is the "generic" form of an m = 2 decomposition and the best m = 2 strategy we know.)

## Evidence

Runs from 2026-12-03, seed 20261203, 6 curves × 2 targets per size. Every IC solve and every rho solve was verified with k·P = Q, and k matched the planted value.

### `python3 scripts/index_calculus.py --bits 16 18 20 22 24 --curves 6 --targets 2 --bexp 0.3 0.375 0.45 0.55 --jobs 16` → `logs/ic_semaev.log`

1197 s; **240 IC + 60 rho solves verified**.

| bits | best B | IC cost (quad solves + grp ops) | cost / n | IC s | rho s | rho ops | IC s / rho s |
|------|--------|---------------------------------|----------|------|-------|---------|--------------|
| 16 | 64 | 48,556 | 0.762 | 0.383 | 0.002 | 332 | 237 |
| 18 | 32 | 161,834 | 0.637 | 1.371 | 0.002 | 576 | 611 |
| 20 | 256 | 650,337 | 0.609 | 8.702 | 0.004 | 1,339 | 2,393 |
| 22 | 1024 | 2,608,534 | 0.717 | 20.98 | 0.005 | 2,101 | 4,526 |
| 24 | 512 | 12,535,019 | 0.715 | 63.38 | 0.007 | 5,258 | 8,816 |

Fitted exponents vs n: **IC op-count 0.999, IC wall 0.931**; rho ops 0.492, rho wall 0.267.

The rho wall-time exponent is meaningless at these sizes: it is millisecond timings dominated by fixed overhead. The IC wall exponent below 1 reflects the same fixed-overhead effect at 2^16.

### `python3 scripts/index_calculus.py --decomp table --bits 16 20 24 28 32 --curves 6 --targets 2 --bexp 0.25 0.3 0.333 0.375 0.42 --jobs 8` → `logs/ic_table.log`

353 s; **276 IC + 60 rho solves verified**.

| bits | best B | \|F\| | IC grp ops | cost / n | IC s | rho s | rho ops | IC s / rho s |
|------|--------|------|------------|----------|------|-------|---------|--------------|
| 16 | 64 | 32 | 2,477 | 0.039 | 0.006 | 0.002 | 332 | 3.4 |
| 20 | 64 | 33 | 19,438 | 0.018 | 0.047 | 0.005 | 1,339 | 8.8 |
| 24 | 512 | 252 | 111,990 | 0.006 | 0.250 | 0.012 | 5,320 | 21.5 |
| 28 | 1024 | 510 | 696,812 | 0.003 | 1.843 | 0.049 | 21,305 | 37.5 |
| 32 | 2048 | 1028 | 3,967,269 | 0.001 | 8.955 | 0.135 | 82,429 | 66.1 |

Fitted exponents vs n: **IC op-count 0.664, IC wall 0.669**; rho ops 0.500, rho wall 0.402.

In group operations the table variant needs 7.5× (2^16) to 48× (2^32) more than rho. Extrapolating the fits, the gap grows like n^{1/6}.

## Interpretation (honest)

The heuristic yield is exactly right, so the factor base {x < B} is "smooth enough" in the probabilistic sense. The failure is entirely in **finding** decompositions:
- per-x1 root solving makes each trial cost Θ(B), so the B-dependence cancels and the total is Θ(n);
- precomputing all pair sums is a time–memory trade that only reaches n^{2/3}.

We found no setting in which m = 2 index calculus beats rho, and the measured exponents (0.999 and 0.664 vs 0.50) say the gap widens with n. This agrees with the literature's expectation for prime fields (Galbraith–Gaudry survey; Petit–Kosters–Messeng 2016, cited from memory).

**Not tested:** m ≥ 3 with S4 and up, Gröbner or other algebraic decomposition, the "first fall degree" heuristics, and large-prime or double-large-prime relation variants. Large-prime variants would change constants and, in Gaudry's extension-field setting, exponents; we have not measured them over F_p.
