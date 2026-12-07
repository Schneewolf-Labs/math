# C5: fixed-m Semaev index calculus over F_p reduces to the point-decomposition wall; m alone buys nothing

**Scope.** Extends C3 (which measured **m = 2** decompositions) to general fixed m, as a
cost/exponent analysis plus a verified **m = 3** toy implementation. The m = 3 solver and
the 256-bit extrapolation come from internal exploratory notes (`ecc-attack`,
2026-12-05/06); the arithmetic below was re-derived and the headline figures
re-checked here. No attack code is imported into this repo, and this concerns only
generic prime-field curves at toy sizes — nothing touches deployed curves.

**Statement.**
1. **Toy m = 3 works and loses to rho (tested).** A full m = 3 index calculus over F_p —
   factor base F = {x < p^{1/3}}, relations from R = P_a + P_b + P_c via
   S_3(x_a, x_b, x(R − P_c)) = 0 solved as a quadratic in x_b, sparse linear algebra mod n,
   then descent — solves the ECDLP end to end (verified x·G = T, 9/9 on 10–14-bit curves).
   It is slower than Pollard rho at every size tested (300–3000×, Python-dominated).
2. **The exponent, not the constant, decides it (informal).** With the cheapest known
   prime-field decomposition, fixed-m index calculus costs about **p^{2/3}** (the m = 3
   optimum: p^{1/3} relations × p^{1/3} work each). Pollard rho is p^{1/2}. Since
   2/3 > 1/2, index calculus never crosses rho, at any size. At 256 bits:
   p^{2/3} = 2^170.67 vs rho ≈ 2^127.8 — a **~43-bit gap** — plus a factor base of
   ≈ 2^85.3 points (≈ 1.6×10^27 bytes, unstorable).
3. **Raising m buys nothing by itself (informal).** Larger m needs a cheaper
   per-decomposition subroutine. With brute force or meet-in-the-middle decomposition,
   m = 6 lands back at p^{5/6} = 2^213 (worse) or p^{2/3} = 2^170.67 (no gain). The only
   way to total p^{1/3} = 2^85.3 ("the prize") is a decomposition engine running in
   **p^{1/m}** — i.e. the gain is entirely in the decomposition, not in m.
4. **Constant-factor work cannot rescue it (tested, toy).** Plane sieving and Montgomery
   batch inversion were measured (cross-checked 15/15 against the verified predicate):
   they improve the per-candidate constant by ~1.5–3×. Three orders of magnitude is
   three bits against a 43-bit deficit. The exponent owns the result.

**Conclusion — the wall.** For generic prime-field curves the whole question reduces to one
subproblem: *can a point be written as a sum of m factor-base points in better than the
trivial time?* Over extension fields F_{p^k} (k ≥ 2) Weil descent makes this tractable
(Gaudry 2009; Diem 2011; Joux–Vitse, EUROCRYPT 2012 — the last states plainly that
decomposition index calculus is "currently efficient only for elliptic curves … over
non-prime finite fields of very small extension degree"). Over a prime field there is no
subfield to descend to, and no such decomposition is known. This is exactly the C4 open
problem, now sharpened: index calculus does **not** threaten prime-field ECDLP unless this
one wall falls.

- **Status:** item 1 and item 4 are `tested` (toy curves, verified); items 2–3 and the
  reduction are `informal` (standard complexity arithmetic, re-derived here, consistent
  with C3's measured ≈ p^{2/3} for the m = 2 table variant).
- **Relation to the rumor (Dec 2026).** The "p^{1/3} = 2^85" figure that circulated is the
  *total* for an engine achieving p^{1/m} decomposition. It is not reachable by the
  algorithm as implemented; it presupposes the wall has already been breached. We make no
  claim it has.
- **Citations** (Joux–Vitse 2012 verified by title/venue; Gaudry 2009, Diem 2011 from
  memory): see C4.
