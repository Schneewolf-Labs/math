# C2: Semaev's S3 and S4 are correct for y² = x³ + ax + b

**Statement.** With S3(x1,x2,x3) = (x1−x2)²x3² − 2((x1+x2)(x1x2+a)+2b)x3 + (x1x2−a)² − 4b(x1+x2) and S4 = Res_X(S3(x1,x2,X), S3(x3,x4,X)) (Semaev 2004, IACR ePrint 2004/031):
(i) S3(x(P1), x(P2), x(P3)) = 0 whenever P1 + P2 + P3 = O; the two roots in x3 of S3(x1, x2, ·) are exactly x(P1 + P2) and x(P1 − P2);
(ii) S4 vanishes on x-coordinates of any P1 + P2 + P3 + P4 = O;
(iii) on random x-tuples, and on abscissae of points with no sign combination summing to O, they are nonzero (up to probability ~1/p).

- **Status:** `tested`. This is a known theorem (Semaev 2004). Our status is `tested` because we only check it numerically.
- **Dependencies:** `scripts/ec.py`.
- **Evidence:** `python3 scripts/semaev.py --sympy` → `logs/semaev.log` (2026-12-03, 6 s, PASS). On three prime-order curves (p ≈ 2^20, 2^32, 2^48), 2000 trials each:
  - S3 vanishes 2000/2000; S4 vanishes 4000/4000 (two argument orders); the Vieta check that S3's roots in x3 are {x(P1+P2), x(P1−P2)} holds 2000/2000.
  - Zeros on random tuples: S3 0/2000 and S4 0/2000; S3 on points with no signed sum equal to O: 0/2000.
  - sympy cross-check: `sympy.resultant` gives S4 with 540 monomials, degree 4 in each x_i (total degree 12, matching Semaev's deg_{x_i} S_m = 2^{m−2}), symmetric under x1 ↔ x3. It agrees with our closed-form resultant of two quadratics, (u2v0 − u0v2)² − (u2v1 − u1v2)(u1v0 − u0v1), at 50/50 random points mod 1000003.
