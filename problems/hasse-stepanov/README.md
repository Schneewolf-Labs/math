# Problem: Hasse bound and Stepanov's method (RH for curves over F_p, toy model)

- **Status:** `tested` (computational phase only; nothing here is beyond `tested`).
- **Lean module:** not started. This phase adds no Lean files. A first Lean target is proposed in C3. It needs Mathlib, which this repo does not have yet (Lean v4.19.0, no Mathlib).
- **Origin / References:**
  - **[IK]** H. Iwaniec, E. Kowalski, *Analytic Number Theory*, AMS Colloquium Publ. 53 (2004), Ch. 11 "Sums over finite fields", **§11.6 "Stepanov's method for hyperelliptic curves"** (pp. 281–287). Specifically:
    - Theorem 11.13 (q > 4m² ⇒ |N − q| < 8m√q);
    - Lemmas 11.14–11.17 and Cor. 11.15 (Hasse derivatives);
    - Prop. 11.18 (the auxiliary polynomial, form (11.23));
    - Lemma 11.19 (nonvanishing);
    - Lemma 11.20 (Hasse derivatives of the auxiliary polynomial);
    - (11.25) (the linear system) and (11.26)–(11.28) (the bounds).

    I checked these numbers against the chapter PDF on Kowalski's homepage (people.math.ethz.ch/~kowalski/ik-ant-exp-sums.pdf). Our `stepanov_toy.py` follows this section.
  - W. M. Schmidt, *Equations over Finite Fields: An Elementary Approach*, LNM 536 (1976), Ch. I "Equations y^d = f(x) and y^q − y = f(x)". [IK] cite it as [Sch]. I verified the chapter title only; I could not check internal theorem numbers.
  - T. Tao, "The Bombieri–Stepanov proof of the Hasse–Weil bound", blog post, 2 May 2014 (terrytao.wordpress.com/2014/05/02/the-bombieri-stepanov-proof-of-the-hasse-weil-bound/). This is Bombieri's Riemann–Roch version for general curves, not the polynomial version used here.
  - S. Kopparty, "The Weil bounds", lecture notes (Rutgers, 2013), §2 (Stepanov's proof for multiplicative character sums; Lemma 3 is the nonvanishing lemma).
  - L. Alpöge, remark, alpo.ge/remark.pdf (Nov 2026).

## Informal statement

Take a prime p and a cubic f(x) = x³ + ax + b over F_p with nonzero discriminant. Then E: y² = f(x) is an elliptic curve. Count its points: every x with f(x) a nonzero square gives two points (x, ±y), every root of f gives one, and there is one more point at infinity. "Heuristically" f(x) is a square half the time, so #E(F_p) ≈ p + 1.

**Hasse's theorem (1933)** says the error is at most 2√p:

  |a_p| ≤ 2√p,  where a_p = p + 1 − #E(F_p).

This is the Riemann Hypothesis for the curve E. The zeta function of E over F_p has its zeros on Re s = 1/2 exactly when the two Frobenius eigenvalues α, β (with α + β = a_p and αβ = p) have |α| = |β| = √p. Weil (1948) extended this to all curves (|#C − p − 1| ≤ 2g√p), and Deligne extended it to all varieties.

**Why cryptographers care.** Elliptic-curve cryptography works in the group E(F_p). Hasse says its order lies in [p + 1 − 2√p, p + 1 + 2√p]. So for a 256-bit p the group has about p elements; whether its order has a large prime factor still has to be checked separately. The uncertainty is a window of width only 4√p, so point-counting algorithms (Schoof, SEA) need to find a_p only modulo enough small primes ℓ to cover that window. This is how curve orders are computed in practice.

**Stepanov's method (1969).** This is an elementary proof of a weaker bound #E = p + O(√p) for y² = f(x). It uses polynomials only: no zeta functions, no Riemann–Roch. It proceeds in four steps:

1. Build an auxiliary polynomial R(x) = Σ_j (r_j(x) + s_j(x) f(x)^c) x^{jp} with c = (p−1)/2.
2. Choose the unknown coefficients by linear algebra so that R vanishes to order ≥ ℓ at every x with f(x)^c = 1. The *derivative trick* (Lemma 11.17) makes the required conditions independent of the point. On that set x^p = x and f^c = 1, so the conditions become "a fixed polynomial σ^(k) is identically zero".
3. Show that R ≠ 0 (Lemma 11.19). This is where "f is not a square" is used.
4. Conclude ℓ · #{x : f(x)^c = 1} ≤ deg R. The parameters can be chosen so that this gives p/2 + O(√p). Running the same argument on f^c = −1 gives the lower bound.

**Link to Alpöge (2026).** Alpöge's note on his Lean-formalized proof of RH (alpo.ge/remark.pdf) says: *"In Stepanov's argument resolving Riemann over function fields one uses a divisor involving multiplicity. This argument is a descendant of Stepanov's, but multiplicity is hard to find over the integers, corresponding to something like differentiating whole numbers."* It also calls the key idea "Stepanov without multiplicity". This directory is a concrete version of the multiplicity mechanism he refers to: Hasse derivatives force order-ℓ vanishing, and that is what converts "deg R ≈ ℓp/2 + O(ℓ√p)" into "#S ≤ p/2 + O(√p)". We have not checked anything in Alpöge's work itself.

## Current status (2026-12-01)

- `hasse_check.py` (`hasse_full.log`, 13 s, rc=0):
  - Hasse holds for **637,815** curves, 5 ≤ p ≤ 1999 (exhaustive for p ≤ 199), with **0 violations**.
  - The max of |a_p|/(2√p) is **0.999688**, at p = 1601, y² = x³ + 254x.
  - y² = x³ − x has a_p = 0 for all 154 primes p ≡ 3 mod 4.
  - 11a1 matches its η-product at all 300 good p.
  - Sato–Tate χ² is 4.5 (9 dof) for non-CM 11a1, against 543 for CM x³ − x.
- `stepanov_toy.py` (`stepanov_full.log`, 717 s, rc=0): we solve the actual linear system mod p and build R. Checks (i)–(iv) pass in **81/81** systems:
  - p ∈ {53, 59, 101, 151, 211, 307, 401, 503, 599};
  - f ∈ {x³+x+1, x³−x, x³−16x+16};
  - up to 6402 unknowns.

  Two parameter sets were run:
  - **IK's own parameters** work as soon as their hypotheses hold (p ≥ 37 for m = 3). But the a-priori bound is trivial (≥ p) for every p < 167, and the realised bound was trivial at p = 53 and 59. Realised (bound − p/2)/√p is 4.08–5.78.
  - **Tuned parameters** give #{f^c = ±1} ≤ p/2 + C√p with realised C ≤ **2.040**. The parameter-only asymptotic value is about √6 ≈ 2.45 (not solved). The ±1 pair gives a two-sided |a_p| ≤ 2.213 · 2√p. That is Hasse's shape with a worse constant, proved by linear algebra alone.

  See `NOTES.md` and `claims/c2-stepanov-bound.md`.

## How to run

```bash
cd problems/hasse-stepanov
python3 scripts/hasse_check.py              # ~15 s; args: [PMAX=2000] [SAMPLES=300] [EXHAUSTIVE_MAX=200]
python3 scripts/stepanov_toy.py --quick     # ~15 s; p = 53, 101, 211
python3 scripts/stepanov_toy.py             # full: 9 primes up to 599, ~12 min
setsid nohup scripts/run_full_stepanov.sh > stepanov_full.log 2>&1 < /dev/null &   # same, detached, appends rc=
python3 scripts/stepanov_toy.py --nmax 2000 # skip systems with more than 2000 unknowns
```

Both scripts use only the standard library, are deterministic, print a summary, and exit nonzero if any check fails.

## The two facts behind the construction (proof sketches; status `informal` at best, not claimed here)

- **Lemma A (derivative trick, [IK] Lemma 11.17 + Cor. 11.15).** For k < p, E^k(h · x^{jp}) = x^{jp} E^k h, because binom(jp, i) ≡ 0 (mod p) for 0 < i < p. Also E^i(f^e) = f^{e−i} H_i with deg H_i ≤ i(m−1). So on S = {f^c = a} (where x^p = x), E^k R(x) = f(x)^{L−k} σ^(k)(x) for a polynomial σ^(k) that does not depend on x.
- **Lemma B (nonvanishing, [IK] Lemma 11.19).** Suppose 2(K−1) + m < p, f is not a constant times a square, and not all r_j, s_j are 0. Then R ≠ 0. Proof: drop the leading zero blocks and write h₀ + h₁ f^c = 0. Squaring and multiplying by f gives h₀² f = h₁² f(x^p). Reduce mod x^p; the degree bound turns the congruence into the equality r_k² f = s_k² f(0), so f is a square, which is a contradiction.

## Claim family summary

| ID | Statement | Status | Artifact |
|----|-----------|--------|----------|
| C1 | Hasse: \|a_p\| ≤ 2√p for y² = x³+ax+b over F_p | `tested` (5 ≤ p ≤ 1999: exhaustive p ≤ 199, 300 random curves per larger p) | `claims/c1-hasse-bound.md` |
| C2 | Stepanov's auxiliary polynomial exists with the stated parameters and gives #{f^c = ±1} ≤ p/2 + C√p, with realised C = 2.040 (tuned) and ≤ 5.782 (IK params, below IK's (11.26)) | `tested` (p ∈ {53,59,101,151,211,307,401,503,599} × 3 cubics, 81 systems) | `claims/c2-stepanov-bound.md` |
| C3 | First Lean target: the Stepanov counting lemma (vanishing to order ℓ on S + R ≠ 0 ⇒ ℓ·#S ≤ deg R, with Lemma A for R of the form h(x, x^p)) | `conjectured` (not started; needs Mathlib) | `claims/c3-lean-target.md` |
