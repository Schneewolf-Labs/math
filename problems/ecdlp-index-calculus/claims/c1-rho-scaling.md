# C1: Pollard rho (r = 20 adding walk) costs ≈ 1.34 √n group operations on toy prime-order curves

**Statement.** On random prime-order curves y² = x³ + ax + b over F_p with n ≈ p ∈ [2^20, 2^44], our Pollard rho (Teske r-adding walk, r = 20, distinguished points, no negation map) solves Q = kP with mean cost c·n^e group operations, where the fitted e ≈ 0.5 and c is a little above the random-mapping value √(π/2) ≈ 1.253.

- **Status:** `tested`.
- **Dependencies:** `scripts/ec.py` (prime-order curve generation, checked against brute-force counts).
- **Evidence:** `python3 scripts/baselines.py --curves 8 --targets 4 --bsgs-max 40` → `logs/baselines_full.log` (2026-12-03, 57.6 s on 24 cores, seed 20261203).
  - 7 sizes (2^20, 2^24, …, 2^44) × 8 curves × 4 targets = **224 solves, all verified k·P = Q and k equal to the planted value**.
  - Fit of log2(mean ops) against mean log2 n: **e = 0.4968**.
  - Pooled mean ops/√n = **1.341 ± 0.046** (s.e.). The per-size mean ranges 1.18–1.68; the 2^20 value (1.68) is inflated by the distinguished-point overhead (≈ 2^4 steps past the collision plus restarts), which is a large fraction at √n = 2^10. Excluding 2^20, the per-size means are 1.18–1.43.
  - The excess over 1.253 (≈ 7%) is consistent with the known small penalty of r-adding walks (from memory: Teske 2001; Bailey et al. estimate a factor ≈ 1/√(1 − 1/r) ≈ 1.026 for r = 20) plus the DP overhead; we did not separate these two effects.
  - Per-solve sd/mean ≈ 0.5, as expected for a Rayleigh-like distribution (theory: √(4/π − 1) ≈ 0.52).
  - BSGS (full table, m = ⌈√n⌉) over 2^20 … 2^40: fitted e = 0.4967, mean ops/√n 1.43–1.56 (theory 1.5).
- **Not claimed:** anything about real-world sizes or the negation map (which would give a √2 speed-up).
