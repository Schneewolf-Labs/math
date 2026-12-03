"""Semaev summation polynomials S2, S3, S4 for y^2 = x^3 + a x + b.

I. Semaev, "Summation polynomials and the discrete logarithm problem on
elliptic curves", IACR ePrint 2004/031.

  S2(x1,x2)    = x1 - x2
  S3(x1,x2,x3) = (x1-x2)^2 x3^2 - 2((x1+x2)(x1 x2 + a) + 2b) x3
                 + (x1 x2 - a)^2 - 4b(x1+x2)
  S4(x1..x4)   = Res_X(S3(x1,x2,X), S3(x3,x4,X))

S_m(x1..xm) = 0 iff there are signs / y-coordinates with P1 + ... + Pm = O
(for x's that are abscissae of points over the algebraic closure).

S4 is evaluated numerically with the closed form for the resultant of two
quadratics  u2 X^2 + u1 X + u0  and  v2 X^2 + v1 X + v0:
  Res = (u2 v0 - u0 v2)^2 - (u2 v1 - u1 v2)(u1 v0 - u0 v1).
`python3 semaev.py --sympy` cross-checks this against sympy.resultant and
prints the symbolic S4 degree / term count (offline, once).
"""
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ec import gen_curve  # noqa: E402


def s3_coeffs(x1, x2, a, b, p):
    """S3(x1,x2,X) = c2 X^2 + c1 X + c0 (mod p)."""
    c2 = (x1 - x2) ** 2 % p
    c1 = -2 * ((x1 + x2) * (x1 * x2 + a) + 2 * b) % p
    c0 = ((x1 * x2 - a) ** 2 - 4 * b * (x1 + x2)) % p
    return c2, c1, c0


def S3(x1, x2, x3, a, b, p):
    c2, c1, c0 = s3_coeffs(x1, x2, a, b, p)
    return (c2 * x3 * x3 + c1 * x3 + c0) % p


def res_quadratics(u, v, p):
    u2, u1, u0 = u
    v2, v1, v0 = v
    return ((u2 * v0 - u0 * v2) ** 2 - (u2 * v1 - u1 * v2) * (u1 * v0 - u0 * v1)) % p


def S4(x1, x2, x3, x4, a, b, p):
    return res_quadratics(s3_coeffs(x1, x2, a, b, p), s3_coeffs(x3, x4, a, b, p), p)


def verify(seed=7, bits_list=(20, 32, 48), trials=2000, verbose=True):
    """Return True iff all checks pass."""
    rng = random.Random(seed)
    ok = True
    for bits in bits_list:
        E, n, P = gen_curve(bits, rng)
        p, a, b = E.p, E.a, E.b
        z3 = z4 = 0
        conv = 0
        for _ in range(trials):
            P1, P2, P3 = (E.random_point(rng) for _ in range(3))
            R3 = E.neg(E.add(P1, P2))
            if R3 is None:
                continue
            z3 += S3(P1[0], P2[0], R3[0], a, b, p) == 0
            # all sign choices of the same x's must also vanish (S3 sees only x)
            R4 = E.neg(E.add(E.add(P1, P2), P3))
            if R4 is None:
                continue
            z4 += S4(P1[0], P2[0], P3[0], R4[0], a, b, p) == 0
            z4 += S4(P1[0], R4[0], P2[0], P3[0], a, b, p) == 0  # symmetry
            # converse for S3: roots in X of S3(x1,x2,X) are exactly x(P1+P2), x(P1-P2)
            c2, c1, c0 = s3_coeffs(P1[0], P2[0], a, b, p)
            if c2:
                s, d = E.add(P1, P2), E.sub(P1, P2)
                if s is not None and d is not None:
                    # Vieta: sum and product of roots
                    conv += ((s[0] + d[0]) * c2 + c1) % p == 0 and (s[0] * d[0] * c2 - c0) % p == 0
        # random x-tuples (generic, not from P1+P2+P3=O): should be nonzero w.p. ~1-1/p
        nz3 = sum(S3(rng.randrange(p), rng.randrange(p), rng.randrange(p), a, b, p) == 0
                  for _ in range(trials))
        nz4 = sum(S4(*(rng.randrange(p) for _ in range(4)), a, b, p) == 0 for _ in range(trials))
        # random abscissae of actual points that do NOT sum to O
        bad = 0
        for _ in range(trials):
            Q1, Q2, Q3 = (E.random_point(rng) for _ in range(3))
            if E.add(E.add(Q1, Q2), Q3) is None or E.add(E.sub(Q1, Q2), Q3) is None \
                    or E.sub(E.add(Q1, Q2), Q3) is None or E.sub(E.sub(Q1, Q2), Q3) is None:
                continue
            bad += S3(Q1[0], Q2[0], Q3[0], a, b, p) == 0
        good = (z3 == trials and z4 == 2 * trials and conv == trials
                and nz3 <= 3 and nz4 <= 3 and bad <= 3)
        ok &= good
        if verbose:
            print(f"  {E} n={n}: S3 vanishes {z3}/{trials}, S4 vanishes {z4}/{2 * trials}, "
                  f"S3 roots = x(P1+-P2) {conv}/{trials}; zeros on random tuples: "
                  f"S3 {nz3}/{trials}, S4 {nz4}/{trials}, S3 on non-summing points {bad}/{trials}"
                  f" -> {'ok' if good else 'FAIL'}")
    return ok


def sympy_check(seed=3):
    import sympy as sp
    x1, x2, x3, x4, X, a, b = sp.symbols("x1 x2 x3 x4 X a b")
    s3 = lambda u, v, w: (u - v) ** 2 * w ** 2 - 2 * ((u + v) * (u * v + a) + 2 * b) * w \
        + (u * v - a) ** 2 - 4 * b * (u + v)
    S4sym = sp.Poly(sp.resultant(s3(x1, x2, X), s3(x3, x4, X), X), x1, x2, x3, x4, a, b)
    degs = [S4sym.degree(v) for v in (x1, x2, x3, x4)]
    print(f"  sympy S4: {len(S4sym.terms())} terms, degree in each x_i = {degs}, total degree "
          f"{S4sym.total_degree()}")
    sym = all(sp.expand(S4sym.as_expr() - S4sym.as_expr().subs({x1: x3, x3: x1}, simultaneous=True)) == 0
              for _ in [0])
    print(f"  symmetric under x1<->x3: {sym}")
    rng = random.Random(seed)
    p = 1000003
    agree = 0
    for _ in range(50):
        vals = [rng.randrange(p) for _ in range(6)]
        num = S4(*vals[:4], vals[4], vals[5], p)
        symv = int(S4sym.eval(dict(zip((x1, x2, x3, x4, a, b), vals)))) % p
        agree += num == symv
    print(f"  closed-form resultant == sympy.resultant at {agree}/50 random points mod {p}")
    return agree == 50 and degs == [4, 4, 4, 4] and sym


if __name__ == "__main__":
    ok = verify()
    if "--sympy" in sys.argv:
        ok &= sympy_check()
    print("semaev.py:", "PASS" if ok else "FAIL")
    sys.exit(0 if ok else 1)
