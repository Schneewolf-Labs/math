#!/usr/bin/env python3
"""
stepanov_toy.py -- Stepanov's auxiliary-polynomial method, run for real at small p.

Goal.  For a prime p, a squarefree cubic f in F_p[x] (m = deg f = 3), c = (p-1)/2, g = f^c,
and a in {+1, -1}, bound
        N_a = #{ x in F_p : f(x)^c = a }
(N_{+1} = #{x : f(x) is a nonzero square}) by p/2 + C sqrt(p). Write z = #roots of f.
For E: y^2 = f(x) we have #E(F_p) = 1 + z + 2 N_{+1}, and z + N_{+1} + N_{-1} = p. So an
upper bound for N_{+1} together with one for N_{-1} gives a two-sided bound on
a_p = p + 1 - #E, using no algebraic geometry. This is the lower-bound trick of [IK].

Primary reference, followed line by line:
  [IK] H. Iwaniec, E. Kowalski, "Analytic Number Theory", AMS Colloquium Publ. 53 (2004),
       Ch. 11 "Sums over finite fields", Sec. 11.6 "Stepanov's method for hyperelliptic
       curves" (pp. 281-287):
       Theorem 11.13       (q > 4m^2  =>  |N - q| < 8m sqrt(q))
       Lemma 11.14 / Cor. 11.15 / Lemma 11.16   (Hasse derivatives; vanishing order)
       Lemma 11.17         (E^k h(X, X^q) = (E^k_X h)(X, X^q) for k < q)
       Proposition 11.18   (the auxiliary polynomial; form (11.23))
       Lemma 11.19         (nonvanishing: r = 0 iff all r_j = s_j = 0)
       Lemma 11.20         (E^k r = f^{l-k} sum (r_j^(k) + s_j^(k) g) X^{jq})
       (11.25)             (the linear system sigma^(k) = 0, k < l)
       (11.26)-(11.28)     (|S_a| < c + 4m sqrt(q), and the upper and lower bounds)
  See also W. M. Schmidt, "Equations over Finite Fields: An Elementary Approach", LNM 536
  (1976), Ch. I "Equations y^d = f(x) and y^q - y = f(x)", which [IK] cites, and
  B. Hanson's note "Stepanov's method for hyperelliptic curves", which follows [IK].

Construction, in [IK]'s notation (l = multiplicity, L = exponent of the prefactor f^L):
    R = f^L * sum_{0<=j<J} (r_j + s_j g) X^{jp},   deg r_j, deg s_j <= K - 1
    S_a = { x : f(x) = 0 } u { x : g(x) = a }      if L >= l   ([IK] (11.21); L = l there)
    S_a = { x : f(x) != 0, g(x) = a }              if L = 0    (our "tuned" variant)
  By Lemma 11.17 and Cor. 11.15 (the "derivative trick"), for k < l:
    E^k R = f^{L-k} sum_j (r_j^(k) + s_j^(k) g) X^{jp},
    r_j^(k) = E^k(f^L r_j) / f^{L-k},   s_j^(k) = E^k(f^{L+c} s_j) / f^{L+c-k}.
  (When L = 0, read f^{L-k} as f^{-k}, i.e. we multiply through by f^k.) At x in S_a with
  f(x) != 0 we have x^p = x and g(x) = a, so E^k R(x) = f(x)^{L-k} sigma^(k)(x), where
    sigma^(k) = sum_j X^j (r_j^(k) + a s_j^(k)),   deg sigma^(k) <= J-1 + K-1 + k(m-1),
  and this polynomial does not depend on x. Imposing sigma^(k) == 0 for k < l gives
  l(J+K-1) + (m-1) l(l-1)/2 linear equations in 2JK unknowns ((11.25)). If 2(K-1) + m < p,
  then Lemma 11.19's proof gives R != 0 for any nonzero solution. So, by Lemma 11.16,
        l * |S_a| <= deg R <= Lm + (J-1)p + (K-1) + cm.
  We compute E^i(f^e) = f^{e-i} H_i through u_0 = 1, u_{i+1} = (e-i) f' u_i + f u_i',
  H_i = u_i / i!  (valid for i < p), and test this against a direct Hasse derivative.

Two parameter sets per p:
  "IK"    : [IK]'s own choice. L = l = 1 + floor(sqrt(p)/2), K - 1 = c - m,
            J = ceil(l (c + 2m(l-1)) / p) (Prop. 11.18 proof, with the ceiling added by us),
            a = +1 only. Hypotheses: p > 8m, m < l <= p/8, and p > 4m^2 for Thm 11.13.
  "tuned" : L = 0, and (l, J, K) chosen to minimise floor(((J-1)p + K-1 + cm)/l) subject to
            2JK > #equations and 2(K-1)+m < p. Run for a = +1 and a = -1. The optimum is
            l ~ sqrt(2p/3), J ~ l/2, K ~ p/2, and it gives |S_a| <= p/2 + ~sqrt(6) sqrt(p).

Usage:  python3 stepanov_toy.py [--quick] [--nmax N]
        --quick   : primes 53, 101, 211 only
        --nmax N  : skip solving any system with more than N unknowns (default: no cap)

Checks for each (p, f, parameter set, a):
  (i)   the linear system has a nonzero solution (Gaussian elimination mod p; the solution
        is then re-checked against every equation)
  (ii)  R is not identically zero
  (iii) R vanishes to order >= l on S_a, checked two independent ways:
        (a) prod_{x in S_a} (X - x)^l divides R (polynomial remainder);
        (b) E^k R(x) = 0 for all k < l via Taylor expansion (synthetic division) at every
            x in S_a when p < 250, and at an evenly spaced sample of 40 points otherwise
  (iv)  |S_a| <= floor(deg R / l) <= a-priori bound, and (tuned only) bound < p. For the [IK]
        parameters, a bound >= p is printed as a NOTE, since it is a genuine finding
        (IK's parameters give a trivial bound at small p), not a bug.
  plus  self-tests (E^i(f^e) formula; 2 N_{+1} = p - z - a_p with a_p from a Legendre sum)
  and   the tuned +1/-1 pair: the true a_p lies in the interval it implies.

Pure Python 3 stdlib. Deterministic (no randomness). Exit code 0 iff every check passes.
"""
import math
import sys
import time
from math import comb, isqrt

FAILURES = []


def check(cond, label, quiet=False):
    if not cond:
        FAILURES.append(label)
    if not quiet or not cond:
        print(f"    [{'PASS' if cond else 'FAIL'}] {label}")
    return cond


# ---------------------------------------------------------------------------
# polynomials over F_p: lists of ints in [0,p), index = degree, trimmed (zero poly = [])
# ---------------------------------------------------------------------------
def trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def padd(a, b, p):
    if len(a) < len(b):
        a, b = b, a
    r = a[:]
    for i, v in enumerate(b):
        r[i] = (r[i] + v) % p
    return trim(r)


def pscale(a, s, p):
    s %= p
    return trim([v * s % p for v in a]) if s else []


def pshift(a, e):
    return [0] * e + a if a else []


def pmul_school(a, b, p):
    if not a or not b:
        return []
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] += x * y
    return trim([v % p for v in r])


def pmul(a, b, p):
    """Kronecker substitution: pack into big ints, let CPython's Karatsuba multiply."""
    if not a or not b:
        return []
    if min(len(a), len(b)) < 32:
        return pmul_school(a, b, p)
    n = min(len(a), len(b))
    bits = (n * (p - 1) ** 2).bit_length() + 1
    digs = (bits + 3) // 4  # hex digits per slot
    fmt = f"0{digs}x"
    A = int("".join(format(v, fmt) for v in reversed(a)), 16)
    B = int("".join(format(v, fmt) for v in reversed(b)), 16)
    h = format(A * B, "x")
    L = len(a) + len(b) - 1
    h = h.rjust(L * digs, "0")
    r = [int(h[len(h) - (i + 1) * digs: len(h) - i * digs], 16) % p for i in range(L)]
    return trim(r)


def ppow(a, e, p):
    r = [1]
    while e:
        if e & 1:
            r = pmul(r, a, p)
        e >>= 1
        if e:
            a = pmul(a, a, p)
    return r


def pderiv(a, p):
    return trim([i * a[i] % p for i in range(1, len(a))])


def phasse(a, k, p):
    """k-th Hasse derivative: sum binom(n,k) a_n x^{n-k}."""
    if k == 0:
        return a[:]
    return trim([comb(n, k) * a[n] % p for n in range(k, len(a))])


def prem(a, b, p):
    """Remainder of a mod b (b monic)."""
    a = a[:]
    db = len(b) - 1
    assert b[-1] == 1
    for i in range(len(a) - 1, db - 1, -1):
        q = a[i]
        if q:
            off = i - db
            for j in range(db + 1):
                a[off + j] = (a[off + j] - q * b[j]) % p
    return trim(a[:db])


def peval(a, x, p):
    r = 0
    for v in reversed(a):
        r = (r * x + v) % p
    return r


def prod_tree(polys, p):
    while len(polys) > 1:
        polys = [pmul(polys[i], polys[i + 1], p) if i + 1 < len(polys) else polys[i]
                 for i in range(0, len(polys), 2)]
    return polys[0] if polys else [1]


# ---------------------------------------------------------------------------
# linear algebra mod p: one nonzero kernel vector of a (banded) matrix
# ---------------------------------------------------------------------------
def kernel_vector(rows, ncols, p):
    """Forward elimination with 'shortest pivot row' choice (keeps the band), then
    back-substitution with the first free column set to 1. Rows are dense lists.
    Returns (vector, rank)."""
    rows = [r[:] for r in rows]
    last = []
    for r in rows:
        l = len(r) - 1
        while l >= 0 and r[l] == 0:
            l -= 1
        last.append(l)
    active = list(range(len(rows)))
    pivots = []  # (col, row-list)
    for col in range(ncols):
        cand = [i for i in active if rows[i][col]]
        if not cand:
            continue
        pi = min(cand, key=lambda i: (last[i], i))
        pr = rows[pi]
        inv = pow(pr[col], p - 2, p)
        end = last[pi] + 1
        pr[col:end] = [v * inv % p for v in pr[col:end]]
        seg = pr[col:end]
        for i in cand:
            if i == pi:
                continue
            ri = rows[i]
            f = ri[col]
            ri[col:end] = [(a - f * b) % p for a, b in zip(ri[col:end], seg)]
            if end - 1 > last[i]:
                last[i] = end - 1
        active.remove(pi)
        pivots.append((col, pi, end))
    pivcols = {c for c, _, _ in pivots}
    free = [c for c in range(ncols) if c not in pivcols]
    if not free:
        return None, len(pivots)
    x = [0] * ncols
    x[free[0]] = 1
    for col, pi, end in reversed(pivots):
        r = rows[pi]
        s = 0
        for j in range(col + 1, end):
            if r[j] and x[j]:
                s += r[j] * x[j]
        x[col] = (-s) % p
    return x, len(pivots)


# ---------------------------------------------------------------------------
# Stepanov


# ---------------------------------------------------------------------------
# Stepanov / [IK] Sec. 11.6
# ---------------------------------------------------------------------------
def n_equations(l, J, K, m):
    """sum_{k<l} (J + K - 1 + k(m-1)) = number of coefficients of all sigma^(k)."""
    return l * (J + K - 1) + (m - 1) * l * (l - 1) // 2


def deg_bound(p, m, l, J, K, L):
    c = (p - 1) // 2
    return L * m + (J - 1) * p + (K - 1) + c * m


def a_priori_bound(p, m, l, J, K, L):
    return deg_bound(p, m, l, J, K, L) // l


def ik_params(p, m):
    """[IK] Prop. 11.18 / proof of Thm 11.13: l = 1 + [sqrt(q)/2], deg r_j, s_j <= c - m,
    J = l (c + 2m(l-1)) / q (rounded up), prefactor f^l."""
    c = (p - 1) // 2
    l = 1 + isqrt(p) // 2  # floor(sqrt(p)/2) = floor(isqrt(p)/2)
    K = c - m + 1
    J = -(-l * (c + 2 * m * (l - 1)) // p)
    hyp = dict(q_gt_8m=p > 8 * m, m_lt_l=m < l, l_le_q8=8 * l <= p, q_gt_4m2=p > 4 * m * m,
               A_gt_B=2 * J * K > n_equations(l, J, K, m))
    return (l, J, K, l), hyp


def tuned_params(p, m):
    """Minimise floor(deg_bound / l) with L = 0; ties -> fewer unknowns.
    The optimum has l ~ sqrt(p), J ~ l/2, so search l <= 3 sqrt(p) + 10, J <= l + 2."""
    c = (p - 1) // 2
    Kmax = (p - m + 1) // 2
    while 2 * (Kmax - 1) + m >= p:
        Kmax -= 1
    best = None
    for l in range(1, min(c, p - 1, 3 * isqrt(p) + 10) + 1):
        for J in range(l // 2 + 1, l + 3):
            # 2JK > l(J+K-1) + (m-1)l(l-1)/2   <=>   K(2J - l) > l(J-1) + (m-1)l(l-1)/2
            rhs = l * (J - 1) + (m - 1) * l * (l - 1) // 2
            K = max(1, rhs // (2 * J - l) + 1)
            if K > Kmax:
                continue
            assert 2 * J * K > n_equations(l, J, K, m)
            key = (a_priori_bound(p, m, l, J, K, 0), 2 * J * K)
            if best is None or key < best[0]:
                best = (key, (l, J, K, 0))
    return best[1]


def hasse_of_power(f, e, n, p):
    """H_0..H_{n-1} with E^i(f^e) = f^{e-i} H_i (as polynomials; for i > e, H_i = 0)."""
    fp = pderiv(f, p)
    u = [[1]]
    for i in range(n - 1):
        ui = u[-1]
        u.append(padd(pscale(pmul(fp, ui, p), e - i, p), pmul(f, pderiv(ui, p), p), p))
    H, fact = [], 1
    for i in range(n):
        if i:
            fact = fact * i % p
        H.append(pscale(u[i], pow(fact, p - 2, p), p))
    return H


def build_system(p, f, l, J, K, L, a):
    m = len(f) - 1
    c = (p - 1) // 2
    Hr = hasse_of_power(f, L, l, p)
    Hs = hasse_of_power(f, L + c, l, p)
    fpow = [[1]]
    for _ in range(l):
        fpow.append(pmul(fpow[-1], f, p))
    row_of = {}
    for k in range(l):
        for d in range(J + K - 1 + k * (m - 1)):
            row_of[(k, d)] = len(row_of)
    # columns ordered by e = j + t: this keeps the matrix banded
    cols = sorted((j + t, j, typ, t) for j in range(J) for t in range(K) for typ in (0, 1))
    col_of = {(j, typ, t): ci for ci, (_, j, typ, t) in enumerate(cols)}
    ncols = len(cols)
    rows = [[0] * ncols for _ in range(len(row_of))]
    for t in range(K):
        xt = [0] * t + [1]
        for k in range(l):
            # r^(k) and s^(k) of the monomial x^t (Lemma 11.20), via Leibniz (Lemma 11.14)
            Pr, Ps = [], []
            for i in range(k + 1):
                d = phasse(xt, k - i, p)
                if not d:
                    continue
                Pr = padd(Pr, pmul(pmul(Hr[i], fpow[k - i], p), d, p), p)
                Ps = padd(Ps, pmul(pmul(Hs[i], fpow[k - i], p), d, p), p)
            Ps = pscale(Ps, a, p)
            for j in range(J):
                cr, cs = col_of[(j, 0, t)], col_of[(j, 1, t)]
                for e, v in enumerate(Pr):
                    if v:
                        rows[row_of[(k, e + j)]][cr] = v
                for e, v in enumerate(Ps):
                    if v:
                        rows[row_of[(k, e + j)]][cs] = v
    return rows, ncols, col_of, Hr, Hs


def taylor_low(R, x0, n, p):
    """Taylor coefficients E^k R(x0), k < n, by repeated synthetic division by (X - x0)."""
    out, cur = [], R[:]
    for _ in range(n):
        if not cur:
            out.append(0)
            continue
        q = [0] * (len(cur) - 1)
        acc = 0
        for i in range(len(cur) - 1, -1, -1):
            acc = (acc * x0 + cur[i]) % p
            if i:
                q[i - 1] = acc
        out.append(acc)
        cur = q
    return out


def point_data(p, f):
    c = (p - 1) // 2
    vals = [peval(f, x, p) for x in range(p)]
    zeros = [x for x in range(p) if vals[x] == 0]
    plus = [x for x in range(p) if vals[x] and pow(vals[x], c, p) == 1]
    minus = [x for x in range(p) if vals[x] and pow(vals[x], c, p) == p - 1]
    ap = -(len(plus) - len(minus))  # a_p = -sum chi(f(x))
    return zeros, plus, minus, ap


def run_case(p, f, l, J, K, L, a, pts_data, verbose=True, require_nontrivial=True):
    m = len(f) - 1
    c = (p - 1) // 2
    t0 = time.time()
    zeros, plus, minus, ap = pts_data
    S = sorted((plus if a == 1 else minus) + (zeros if L >= l else []))
    nS = len(S)

    rows, ncols, col_of, Hr, Hs = build_system(p, f, l, J, K, L, a)
    fc = ppow(f, c, p)
    ok = all(phasse(ppow(f, e, p), i, p) == pmul(ppow(f, e - i, p), H[i], p)
             for e, H in ((L, Hr), (L + c, Hs)) for i in range(min(l, e + 1)))
    check(ok, "E^i(f^e) == f^(e-i) H_i  (e = L, L+c; i < l)", quiet=True)

    vec, rank = kernel_vector(rows, ncols, p)
    t_solve = time.time() - t0
    ok_i = vec is not None and any(vec)
    check(ok_i, f"(i) nonzero solution: {ncols} unknowns, {len(rows)} equations, rank {rank}",
          quiet=not verbose)
    if not ok_i:
        return None
    resid = all(sum(r[j] * vec[j] for j in range(ncols) if r[j]) % p == 0 for r in rows)
    check(resid, "(i) solution satisfies every equation", quiet=True)

    size = (J - 1) * p + K
    A, B = [0] * size, [0] * size
    for (j, typ, t), ci in col_of.items():
        if vec[ci]:
            (A if typ == 0 else B)[j * p + t] = vec[ci]
    R = padd(trim(A), pmul(trim(B), fc, p), p)
    if L:
        R = pmul(R, ppow(f, L, p), p)
    ok_ii = bool(R)
    check(ok_ii, "(ii) R is not identically zero", quiet=not verbose)
    if not ok_ii:
        return None
    degR = len(R) - 1
    apri = a_priori_bound(p, m, l, J, K, L)

    PS = ppow(prod_tree([[(-x) % p, 1] for x in S], p), l, p)
    ok_a = len(PS) - 1 <= degR and prem(R, PS, p) == []
    check(ok_a, f"(iii-a) prod_(x in S) (X-x)^{l} divides R  (deg {len(PS) - 1} vs deg R = {degR})",
          quiet=not verbose)
    pts = S if p < 250 else S[:: max(1, len(S) // 40)]
    ok_b, exact = True, 0
    for x0 in pts:
        tay = taylor_low(R, x0, l + 1, p)
        if any(tay[:l]):
            ok_b = False
        if tay[l]:
            exact += 1
    check(ok_b, f"(iii-b) E^k R(x) = 0 for k < {l} at {len(pts)}/{nS} points of S"
          f"  (order exactly {l} at {exact})", quiet=not verbose)
    bound = degR // l
    ok_iv = nS <= bound <= apri
    check(ok_iv, f"(iv) |S| = {nS} <= floor(deg R / l) = {bound} <= a-priori {apri}", quiet=not verbose)
    if require_nontrivial:
        check(bound < p, f"(iv) bound {bound} < p = {p} (nontrivial)", quiet=not verbose)
    elif bound >= p:
        print(f"    [NOTE] bound {bound} >= p = {p}: the bound is TRIVIAL at this p (expected for [IK] params at small p)")
    return dict(nS=nS, ap=ap, degR=degR, bound=bound, apri=apri, rank=rank, ncols=ncols,
                neq=len(rows), exact=exact, npts=len(pts), secs=time.time() - t0, solve=t_solve)


def main():
    sys.stdout.reconfigure(line_buffering=True)
    argv = sys.argv[1:]
    quick = "--quick" in argv
    NMAX = int(argv[argv.index("--nmax") + 1]) if "--nmax" in argv else None
    t0 = time.time()
    m = 3
    CUBICS = {
        "x^3 + x + 1": [1, 1, 0, 1],
        "x^3 - x": [0, -1, 0, 1],  # CM curve (j = 1728)
        "x^3 - 16x + 16": [16, -16, 0, 1],  # a short model of the curve 37a
    }
    PRIMES = [53, 101, 211] if quick else [53, 59, 101, 151, 211, 307, 401, 503, 599]
    print(f"stepanov_toy.py  primes={PRIMES}  nmax={NMAX}")
    print("  ratio = (bound - p/2)/sqrt(p);  true = (|S| - p/2)/sqrt(p)")

    print()
    print("Parameter table, m = 3. 'unk' = 2JK unknowns, 'eq' = equations. Bound = a-priori floor(deg/l).")
    print(f"  {'p':>4} | {'IK (l,J,K,L)':>17} {'unk':>5} {'eq':>5} {'bound':>5} {'ratio':>6} {'IK(11.26)':>9} hyp"
          f" | {'tuned (l,J,K)':>14} {'unk':>5} {'eq':>5} {'bound':>5} {'ratio':>6}")
    plan = {}
    for p in PRIMES:
        ikp, hyp = ik_params(p, m)
        tp = tuned_params(p, m)
        l, J, K, L = ikp
        bi = a_priori_bound(p, m, *ikp)
        ik1126 = (p - 1) / 2 + 4 * m * math.sqrt(p)
        bt = a_priori_bound(p, m, *tp)
        hyp_ok = all(hyp.values())
        print(f"  {p:>4} | {str(ikp):>17} {2 * J * K:>5} {n_equations(l, J, K, m):>5} {bi:>5} "
              f"{(bi - p / 2) / math.sqrt(p):>6.3f} {ik1126:>9.1f} {'ok' if hyp_ok else 'FAIL:' + ','.join(k for k, v in hyp.items() if not v)}"
              f" | {str(tp[:3]):>14} {2 * tp[1] * tp[2]:>5} {n_equations(*tp[:3], m):>5} {bt:>5} "
              f"{(bt - p / 2) / math.sqrt(p):>6.3f}")
        if p > 4 * m * m:
            check(hyp_ok, f"[IK] hypotheses hold at p={p}: {hyp}", quiet=True)
        plan[p] = (ikp, hyp_ok, tp)
    print("  where [IK]'s hypotheses first hold for m = 3:", next(
        q for q in range(5, 1000) if all(q % d for d in range(2, isqrt(q) + 1)) and all(ik_params(q, m)[1].values())))
    print("  tuned optimum, parameters only (not solved):")
    for p in [1009, 10007, 100003, 1000003]:
        tp = tuned_params(p, m)
        bt = a_priori_bound(p, m, *tp)
        print(f"    p={p:>7}  (l,J,K)={tp[:3]}  unknowns={2 * tp[1] * tp[2]}  ratio={(bt - p / 2) / math.sqrt(p):.3f}"
              f"  (sqrt 6 = {math.sqrt(6):.3f})")

    results = []
    for p in PRIMES:
        ikp, hyp_ok, tp = plan[p]
        for name, coeffs in CUBICS.items():
            f = [v % p for v in coeffs]
            if (-4 * f[1] ** 3 - 27 * f[0] ** 2) % p == 0:
                print(f"\n  p={p} f={name}: discriminant 0 mod p, skipped")
                continue
            pdata = point_data(p, f)
            zeros, plus, minus, ap = pdata
            check(2 * len(plus) == p - len(zeros) - ap, "2 N_{+1} = p - z - a_p", quiet=True)
            got = {}
            for label, prm, a in (("IK", ikp, 1), ("tuned", tp, 1), ("tuned", tp, -1)):
                l, J, K, L = prm
                if NMAX is not None and 2 * J * K > NMAX:
                    print(f"\n  p={p} f={name} {label} a={a:+d}: {2 * J * K} unknowns > nmax, not solved")
                    continue
                if label == "IK" and not hyp_ok:
                    print(f"\n  p={p} f={name} IK: hypotheses fail, not run")
                    continue
                print(f"\n  p={p}  f={name}  [{label}] a={a:+d}  l={l} J={J} K={K} L={L}")
                res = run_case(p, f, l, J, K, L, a, pdata, require_nontrivial=(label == "tuned"))
                if res is None:
                    continue
                ratio = (res["bound"] - p / 2) / math.sqrt(p)
                true = (res["nS"] - p / 2) / math.sqrt(p)
                print(f"    |S|={res['nS']}  bound={res['bound']}  a-priori={res['apri']}  ratio={ratio:.3f}  "
                      f"true={true:+.3f}  deg R={res['degR']}  [{res['secs']:.1f}s, solve {res['solve']:.1f}s]")
                results.append((p, name, label, a, prm, res, ratio, true))
                got[(label, a)] = res
            if ("tuned", 1) in got and ("tuned", -1) in got:
                z = len(zeros)
                B1, Bm = got[("tuned", 1)]["bound"], got[("tuned", -1)]["bound"]
                # N_{+1} <= B1 ;  N_{+1} = p - z - N_{-1} >= p - z - Bm ;  #E = 1 + z + 2 N_{+1}
                lo = p - z - 2 * B1  # a_p = p - z - 2 N_{+1}
                hi = p - z - 2 * (p - z - Bm)
                C = max(abs(lo), abs(hi)) / (2 * math.sqrt(p))
                print(f"    => Stepanov interval for a_p: [{lo}, {hi}] contains the true a_p = {ap};  "
                      f"max|endpoint|/(2 sqrt p) = {C:.3f}  (Hasse: 1)")
                check(lo <= ap <= hi, f"true a_p in the Stepanov interval (p={p}, f={name})", quiet=True)
                results.append((p, name, "a_p", 0, (lo, hi), dict(ap=ap), C, None))

    print()
    print("=" * 104)
    print("SUMMARY")
    print("=" * 104)
    print(f"  {'p':>4} {'f':<15} {'set':<6} {'a':>2} {'(l,J,K,L)':>17} {'unk':>5} {'rank':>5} {'|S|':>4} "
          f"{'bound':>5} {'p/2':>6} {'ratio':>6} {'true':>6} {'ord=l':>8}")
    for p, name, label, a, prm, res, ratio, true in results:
        if label == "a_p":
            continue
        print(f"  {p:>4} {name:<15} {label:<6} {a:+d} {str(prm):>17} {res['ncols']:>5} {res['rank']:>5} "
              f"{res['nS']:>4} {res['bound']:>5} {p / 2:>6.1f} {ratio:>6.3f} {true:>+6.3f} {res['exact']:>4}/{res['npts']}")
    for lab in ("IK", "tuned"):
        rs = [r[6] for r in results if r[2] == lab]
        if rs:
            print(f"  [{lab}] cases: {len(rs)}   max ratio (bound - p/2)/sqrt(p) = {max(rs):.3f}   min = {min(rs):.3f}")
    ivs = [r for r in results if r[2] == "a_p"]
    if ivs:
        print("  two-sided a_p intervals (tuned, a = +1 and -1):")
        for p, name, _, _, (lo, hi), res, C, _ in ivs:
            print(f"    p={p:>4} {name:<15} a_p={res['ap']:>4} in [{lo:>4}, {hi:>4}]   "
                  f"max|end|/(2 sqrt p) = {C:.3f}")
        print(f"  worst constant in |a_p| <= C * 2 sqrt(p) from Stepanov: {max(r[6] for r in ivs):.3f}")
    print(f"elapsed {time.time() - t0:.1f}s")
    if FAILURES:
        print(f"FAILED {len(FAILURES)} check(s):")
        for f in FAILURES:
            print("  -", f)
        sys.exit(1)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
