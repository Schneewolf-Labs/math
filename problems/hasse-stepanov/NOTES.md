# Lab Notebook: Hasse bound / Stepanov's method

## 2026-12-01: computational phase (Python 3.10.12, stdlib only, no Lean)

### Runs (logs committed as receipts)
- `python3 scripts/hasse_check.py`, which produces `hasse_full.log`: `elapsed 13.4s`, `ALL CHECKS PASSED`, `rc=0`.
- `scripts/run_full_stepanov.sh` runs `python3 scripts/stepanov_toy.py` and writes `stepanov_full.log`: `elapsed 716.3s`, `ALL CHECKS PASSED`, `wall_seconds=717`, `rc=0`.
  An earlier attempt was killed when the agent session ended partway through p = 599. The committed log is a clean re-run under `setsid nohup`.
- `python3 scripts/stepanov_toy.py --quick` (p = 53, 101, 211) takes about 15 s.

### Hasse (C1)
- 637,815 nonsingular curves, p = 5..1999 (301 primes):
  - exhaustive for p ≤ 199 (560,830 curves);
  - 300 random (a, b) per prime above that (seed 20261201).
- **0 violations.** The max of |a_p|/(2√p) is 0.999688, at p = 1601, y² = x³ + 254x, a_p = 80. This is a CM (j = 1728) curve. The extreme cases tend to be CM curves, which makes sense: a_p = 2u with p = u² + v² can get very close to 2√p.
- For every p ≤ 199 every t with t² ≤ 4p occurs as an a_p. The Hasse interval is filled completely, with no gaps.
- y² = x³ − x: a_p = 0 for all 154 primes p ≡ 3 (mod 4), and |a_p| = 2|u| (p = u² + v², u odd) for all 147 primes p ≡ 1 (mod 4). The first values are a_5 = −2, a_13 = 6, a_17 = 2, a_29 = −10, a_37 = −2.
- 11a1: point counts on both the long model and the short model (c4 = 496, c6 = 20008) equal the coefficients of q∏(1−qⁿ)²(1−q¹¹ⁿ)² for all 300 good p ≤ 1999. This is a strong independent check of the point counter. a_p for p = 5..47 is 1, −2, 4, −2, 0, −1, 0, 7, 3, −8, −6, 8.
- Sato–Tate χ² values:
  - 11a1 over 300 primes, against the semicircle: χ² = 4.5 (9 dof). That is a good fit.
  - x³ − x: χ² = 543.3, because 154/301 of the values are exactly 0. CM curves follow a different law.

### Surprise: the fixed-p ("vertical") histogram
- Across all 39,402 curves over F_199, the first attempt with 10 bins gave χ² = 591.7 against the semicircle. The bin [−0.2, 0) was far too low and [0, 0.2) too high.
- Cause: a_p is an integer, and a 10-bin edge sits at t = 0, so the very common a_p = 0 class lands entirely on one side. Over F_149 the low bin covered 4 integers and the high one 5.
- Fix: 11 bins, so that 0 is mid-bin. χ² then drops to 173.8 (10 dof). The histogram is symmetric and semicircle-shaped by eye, but it is still a "bad" fit at this sample size.
- That is expected. For fixed p the distribution is a finite lattice with Hurwitz-class-number weights, and Birch's theorem gives the semicircle only as p → ∞ (recalled, not re-checked). Don't read χ² at fixed p as evidence against Sato–Tate.

### Stepanov (C2)
- Implemented [IK] §11.6 literally ("IK" parameter set, prefactor f^ℓ, S_a includes the zeros of f), together with a tuned variant (L = 0, parameters optimised). We solve the real linear system mod p and build R explicitly.
- The checks are R ≠ 0, divisibility by ∏(X − x)^ℓ, pointwise Hasse derivatives, and the bound. All passed in 81/81 systems:
  - 9 primes, 53..599;
  - 3 cubics, x³ + x + 1, x³ − x, x³ − 16x + 16;
  - for each: IK with a = +1, and tuned with a = ±1.
- **Tuned results:** realised (bound − p/2)/√p lies between 1.854 and 2.040. The a-priori ratio lies between 2.266 and 2.430.
  - Two-sided: the a_p interval always contains the true a_p, with worst constant 2.213 × 2√p (p = 59, f = x³ − x).
  - At p = 599 the run gives |S| ≤ 349 against p/2 = 299.5. The true |S| values are 298–301.
- **IK results:** realised ratio 4.081–5.782, always below their (11.26) c + 4m√q. Their hypotheses already hold at p = 37, but the bound is useless until p is moderately large:
  - the a-priori bound is ≥ p for all primes p < 167;
  - the realised bound is ≥ p at p = 53 and 59;
  - their stated Theorem 11.13 is vacuous for q ≤ 576 when m = 3.

  So the "textbook parameters only work for large p" worry is real, but mild here: the construction itself works at every tested p, and only the conclusion is trivial at small p.
- **Surprise: the equations are dependent.** The rank is well below the number of equations:
  - p = 599 tuned: 6402 unknowns, 6400 equations, rank 6040, so the kernel has dimension 362;
  - p = 53 IK: 120 equations, rank 112.

  The count "2JK > #equations" is therefore wasteful. A sharper count, using the real rank, would allow smaller J or larger ℓ and a better constant. I have not explained the dependency yet. Plausibly the top-degree coefficients of σ^(k) for different k are linked.
- **Surprise: the multiplicity is usually exactly ℓ.** R vanishes to order exactly ℓ (not more) at nearly every point of S, for example 43/43 at p = 599. A few points have order > ℓ. There is no slack to exploit there.
- **Performance:**
  - A dense pure-Python Gauss–Jordan took about 10 s already at n = 600, which would be hopeless at n = 6400.
  - Ordering the columns by j + t makes the matrix banded. Elimination with a "shortest pivot row" rule, restricted to the band, solves n = 6402 in about 35 s at p = 599. This is why numpy wasn't needed.
  - Polynomial products use Kronecker substitution into Python big ints.

### Dead ends
- An unbounded parameter search (ℓ up to p/2) hung the first quick run, at p ~ 10⁶. It is now capped at ℓ ≤ 3√p + 10 and J ≤ ℓ + 2. The optimum is at ℓ ≈ √(2p/3), well inside.
- Capping the unknowns at 1200 gave noticeably worse constants (about 3.2 at p = 599). The banded solver made the cap unnecessary, so it was dropped. `--nmax` remains as an option.
- Fetching IK through a web-summarising tool failed (binary PDF). I extracted the text locally with `pdftotext` and checked all theorem numbers against it. For Schmidt's LNM 536, only the chapter title could be verified.

## Current frontier / next
- Explain the rank deficiency, and see whether exploiting it improves C from about 2.45 toward 2 (not toward Hasse's 1; that needs Bombieri/Weil-style ideas or the zeta-function amplification over F_{p^n}).
- Lean: C3a (multiplicity ⇒ ℓ|S| ≤ deg R) as soon as Mathlib is added. Then C3b (Lemma 11.17), C3c (Lemma 11.19), and C3d (an explicit bound for x³ + x + 1).
