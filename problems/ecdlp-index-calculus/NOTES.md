# Lab Notebook: ECDLP over prime fields vs index calculus (toy curves)

## 2026-12-03: computational phase (Python 3.10.12, stdlib; sympy 1.14 only for the S4 cross-check; 24 cores)

### Runs (logs committed in `logs/`)

| Command | Log | Wall time | Result |
|---|---|---|---|
| `python3 scripts/selftest.py` | `logs/selftest.log` | ~13 s | 0 failures, rc=0 |
| `python3 scripts/semaev.py --sympy` | `logs/semaev.log` | 6 s | PASS |
| `python3 scripts/baselines.py --curves 8 --targets 4 --bsgs-max 40` | `logs/baselines_full.log` | 57.6 s | 224/224 verified |
| `python3 scripts/index_calculus.py --bits 16 18 20 22 24 --curves 6 --targets 2 --bexp 0.3 0.375 0.45 0.55 --jobs 16` | `logs/ic_semaev.log` | 1197 s | 240 IC + 60 rho verified |
| `python3 scripts/index_calculus.py --decomp table --bits 16 20 24 28 32 --curves 6 --targets 2 --bexp 0.25 0.3 0.333 0.375 0.42 --jobs 8` | `logs/ic_table.log` | 353 s | 276 IC + 60 rho verified |

All runs use seed 20261203.

### Curves (`ec.py`)

- We generate random prime-order curves with p ∈ [0.75, 1.25]·2^bits.
- The order comes from BSGS on one point over the Hasse interval (O(p^{1/4}) ops).
  - If the unique candidate M is prime and M·P = O, then ord P = M > 4√p + 4, so #E = M.
  - A non-prime or non-unique candidate means #E is not prime, and the curve is rejected.
  - So the method can reject a curve but never returns a wrong order.
- It agreed with the brute-force point count on all 18 prime-order curves it accepted out of 300 random curves with p ∈ [1000, 5000]. It also never rejected a curve whose brute-force order was prime.
- n·R = O and the group-law identities hold on random points at 16 to 48 bits.

### C1: rho and BSGS (`logs/baselines_full.log`)

Rho uses an r = 20 adding walk, DP bits = bitlen(n)//4 − 1, serial vOW restarts S ← S + T, and no negation map. There are 32 solves per size.

| bits | mean log2 n | rho mean ops | rho ops/√n | sd | rho s | BSGS ops | BSGS ops/√n |
|------|-------------|--------------|------------|----|-------|----------|-------------|
| 20 | 20.00 | 1,728 | 1.678 | 0.795 | 0.00 | 1,573 | 1.531 |
| 24 | 23.98 | 4,756 | 1.177 | 0.554 | 0.01 | 5,949 | 1.455 |
| 28 | 28.06 | 22,063 | 1.313 | 0.662 | 0.05 | 24,592 | 1.467 |
| 32 | 31.94 | 80,088 | 1.236 | 0.620 | 0.20 | 100,456 | 1.561 |
| 36 | 36.01 | 317,110 | 1.195 | 0.693 | 0.83 | 379,049 | 1.433 |
| 40 | 39.87 | 1,377,053 | 1.354 | 0.652 | 3.04 | 1,437,216 | 1.439 |
| 44 | 44.01 | 6,041,083 | 1.431 | 0.774 | 11.52 | — | — |

- Rho: the fitted exponent of log2(mean ops) is **0.4968**. Pooled mean ops/√n is **1.341 ± 0.046** (s.e., 224 solves); √(π/2) = 1.253.
- BSGS: the fitted exponent is **0.4967**, with ops/√n of 1.43–1.56 against a theoretical 1.5. BSGS was not run at 2^44 because the table memory would be several GB per process.

### C2: Semaev polynomials (`logs/semaev.log`)

At p ≈ 2^20, 2^32 and 2^48:
- S3 vanishes 2000/2000 and S4 vanishes 4000/4000.
- The roots of S3(x1, x2, ·) are {x(P1 ± P2)} in 2000/2000 cases.
- Zeros: 0/2000 on random tuples for S3, 0/2000 for S4, and 0/2000 for S3 on non-summing points.

sympy check of S4 = Res_X(S3, S3):
- 540 monomials, degree 4 in each x_i, total degree 12.
- Symmetric under x1 ↔ x3.
- Equals our closed form for the resultant of two quadratics at 50/50 points mod 1000003.

### C3: m = 2 index calculus

Full tables are in `claims/c3-index-calculus-scaling.md` and the logs. Summary:

| | Semaev variant (per-x1 quadratic solve), 2^16–2^24 | Table variant (precomputed x(F_i ± F_j)), 2^16–2^32 |
|---|---|---|
| Fitted op-count exponent | **0.999** | **0.664** |
| Fitted wall exponent | 0.931 | 0.669 |
| Cost / n at best B | 0.61–0.76 | 0.039 → 0.001 |
| IC s / rho s | 237 (2^16) → 8,816 (2^24) | 3.4 (2^16) → 66.1 (2^32) |
| Best B | not stable; cost is flat in B | |F| ≈ n^{1/3} |

**Yield vs heuristic.** The heuristic is λ = 2|F|²/(n−1).
- The measured/predicted ratio is 0.94–1.15 (mean 1.004, 20 cells) for the Semaev runs and 0.85–1.05 (mean 0.998, 23 cells) for the table runs.
- The hit fraction matches 1 − e^{−λ}.

**Relations needed before k is determined** (online elimination): 1.18–1.66 · |F|.

### Surprises

- **The yield heuristic is essentially exact.** Over three orders of magnitude of λ it is within sampling noise. Decomposition probability is *not* the obstacle over F_p. The obstacle is the cost of testing for a decomposition.
- **The Semaev variant's cost is flat in B.** Across B = 128 … 8192 at 2^24, total quadratic solves stay at 12.2–14.3M (≈ 0.75n).
  - I had expected a B-optimum. In fact the per-trial cost (|F|) and the number of trials per relation (∝ 1/|F|²) times the number of relations (∝ |F|) cancel exactly.
  - So "best B" by wall time in the Semaev table is noise (64, 32, 256, 1024, 512).
- **Linear algebra was negligible.** Every relation row has ≤ 2 factor-base entries plus the k column, and eliminating a pivot preserves that shape. So online sparse elimination never fills in, and k is often determined after about 1.2–1.7·|F| relations. In one selftest instance it took *fewer* than |F| relations (35 vs |F| = 61), because a sign-balanced cycle in the relation graph pins k directly.
- **The rho constant at 2^20 is 1.68.** This is distinguished-point overhead: 1/θ = 2^4 steps after the collision, plus restarts, against √n ≈ 2^10. It is a fixed cost that vanishes at larger n (1.18–1.43 from 2^24 on).

### Dead ends / limits

- We did not run the Semaev variant above 2^24, because it is Θ(n) quadratic solves in pure Python: about 65 s per solve at 2^24, so 2^26 would be about 4 min per solve × 48 runs. The exponent is already pinned at 0.999 by the cost model.
- The table variant is memory-bound beyond 2^32: |F| ≈ 4000 means a table of about 16M entries per process.
- Not attempted: m ≥ 3 (S4-based decompositions need roots of a degree-4-per-variable polynomial with *two* small unknowns, which makes enumeration worse), Gröbner bases, large-prime variants, and the negation map in rho.
- The rho wall-time exponents printed in the IC logs (0.27, 0.40) are meaningless: they are millisecond timings. Use the op-count exponents.

## 2026-12-06: C5 — m = 3 and the point-decomposition wall

Folded in from internal exploratory work (`ecc-attack`, 2026-12-05/06); figures re-derived
and re-checked here. No attack code imported; generic toy curves only.

- A full **m = 3** index calculus (factor base {x < p^{1/3}}, relations via
  S_3(x_a, x_b, x(R − P_c)) = 0, sparse lin-alg mod n, descent) solves ECDLP end to end,
  9/9 verified on 10–14-bit curves, and is 300–3000× slower than rho (Python-dominated).
  Same predicate gotcha we hit in C3: you need S_3(·,·, x(R − P_c)), not S_3(·,·, x_R).
- Exponent re-derivation (re-checked with `calculate`): m = 3 total = p^{2/3} = 2^170.67 at
  256 bits; rho ≈ 2^127.8; gap ≈ 43 bits; factor base ≈ 2^85.3 points (~1.6e27 B, unstorable).
- m = 6: brute decomposition → p^{5/6} = 2^213.3 (worse); MITM → 2^170.67 (no gain); only a
  p^{1/m} "engine" reaches 2^85.3. So raising m buys nothing by itself.
- Sieving + Montgomery batch inversion (cross-checked 15/15 vs the verified predicate):
  ~1.5–3× on the constant, i.e. ~3 bits against a 43-bit deficit. Exponent is untouched.
- Reduction: over F_p the whole family rests on cheap point decomposition, the known wall
  (Joux–Vitse 2012: efficient only over non-prime fields of small extension degree). This
  sharpens C4 and matches C3's measured ≈ p^{2/3}. The Dec-2026 "2^85" rumor figure already
  presupposes the wall is breached; we make no such claim.
