#!/usr/bin/env python3
"""Cross-check for SchneewolfMath/MatMul.lean (stdlib only, deterministic).

Prints Strassen's <2,2,2> rank-7 scheme in the same (U, V, W) layout that the
Lean file uses, then checks:

  1. the Brent equations, with exactly the Lean index convention
       sum_t U_t[i][k] * V_t[k'][j] * W_t[i'][j'] == [k == k' and i == i' and j == j']
     for all i, i' < n; k, k' < m; j, j' < p;
  2. the scheme against naive multiplication on random integer matrices;
  3. the corrupted scheme from the Lean file (one sign flipped) fails (1)
     over the integers but passes mod 2 (a sign flip is invisible mod 2).

Exits nonzero if any check fails.
"""

import itertools
import random
import sys

# Scheme format: list of (U, V, W); U is n x m, V is m x p, W is n x p.
# M_t = (sum_{i,k} U[i][k] A[i][k]) * (sum_{k,j} V[k][j] B[k][j])
# C[i][j] = sum_t W[i][j] * M_t
STRASSEN = [
    # M1 = (A11 + A22)(B11 + B22)
    ([[1, 0], [0, 1]], [[1, 0], [0, 1]], [[1, 0], [0, 1]]),
    # M2 = (A21 + A22) B11
    ([[0, 0], [1, 1]], [[1, 0], [0, 0]], [[0, 0], [1, -1]]),
    # M3 = A11 (B12 - B22)
    ([[1, 0], [0, 0]], [[0, 1], [0, -1]], [[0, 1], [0, 1]]),
    # M4 = A22 (B21 - B11)
    ([[0, 0], [0, 1]], [[-1, 0], [1, 0]], [[1, 0], [1, 0]]),
    # M5 = (A11 + A12) B22
    ([[1, 1], [0, 0]], [[0, 0], [0, 1]], [[-1, 1], [0, 0]]),
    # M6 = (A21 - A11)(B11 + B12)
    ([[-1, 0], [1, 0]], [[1, 1], [0, 0]], [[0, 0], [0, 1]]),
    # M7 = (A12 - A22)(B21 + B22)
    ([[0, 1], [0, -1]], [[0, 0], [1, 1]], [[1, 0], [0, 0]]),
]

# Same as STRASSEN except W_1[0][0] = -1 instead of +1 (matches strassenBad in Lean).
STRASSEN_BAD = [(U, V, [row[:] for row in W]) for (U, V, W) in STRASSEN]
STRASSEN_BAD[0][2][0][0] = -1


def brent_failures(scheme, n, m, p, modulus=None):
    bad = []
    for i, k, k2, j, i2, j2 in itertools.product(
        range(n), range(m), range(m), range(p), range(n), range(p)
    ):
        lhs = sum(U[i][k] * V[k2][j] * W[i2][j2] for U, V, W in scheme)
        rhs = 1 if (k == k2 and i == i2 and j == j2) else 0
        if modulus is None:
            ok = lhs == rhs
        else:
            ok = (lhs - rhs) % modulus == 0
        if not ok:
            bad.append(((i, k, k2, j, i2, j2), lhs, rhs))
    return bad


def run_scheme(scheme, A, B, n, m, p):
    ms = []
    for U, V, _ in scheme:
        a = sum(U[i][k] * A[i][k] for i in range(n) for k in range(m))
        b = sum(V[k][j] * B[k][j] for k in range(m) for j in range(p))
        ms.append(a * b)
    return [[sum(W[i][j] * mt for (_, _, W), mt in zip(scheme, ms)) for j in range(p)]
            for i in range(n)]


def mat_mul(A, B, n, m, p):
    return [[sum(A[i][k] * B[k][j] for k in range(m)) for j in range(p)] for i in range(n)]


def main() -> int:
    n = m = p = 2
    ok = True

    print(f"Strassen <2,2,2>, rank {len(STRASSEN)} (rows listed top to bottom)")
    for t, (U, V, W) in enumerate(STRASSEN, 1):
        print(f"  M{t}: U={U}  V={V}  W={W}")

    fails = brent_failures(STRASSEN, n, m, p)
    print(f"[1] Brent equations over Z: {n*m*m*p*n*p} checked, {len(fails)} failures")
    ok &= not fails

    rng = random.Random(20261201)
    trials = 2000
    mism = 0
    for _ in range(trials):
        A = [[rng.randint(-10**6, 10**6) for _ in range(m)] for _ in range(n)]
        B = [[rng.randint(-10**6, 10**6) for _ in range(p)] for _ in range(m)]
        if run_scheme(STRASSEN, A, B, n, m, p) != mat_mul(A, B, n, m, p):
            mism += 1
    print(f"[2] random integer products: {trials} trials, {mism} mismatches")
    ok &= mism == 0

    fails_bad = brent_failures(STRASSEN_BAD, n, m, p)
    fails_bad2 = brent_failures(STRASSEN_BAD, n, m, p, modulus=2)
    print(f"[3] corrupted Strassen (W_1[0][0] = -1): {len(fails_bad)} Brent failures over Z "
          f"(expected > 0), {len(fails_bad2)} mod 2 (expected 0)")
    for idx, lhs, rhs in fails_bad[:4]:
        print(f"      (i,k,k',j,i',j') = {idx}: lhs = {lhs}, rhs = {rhs}")
    ok &= bool(fails_bad) and not fails_bad2

    print("ALL CHECKS PASSED" if ok else "SOME CHECK FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
