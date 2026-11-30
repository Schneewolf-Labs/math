#!/usr/bin/env python3
"""
verify.py -- empirical study of the conjecture

    "for every n >= 1, f(n) = n^3 + n + 1 has at most 2 distinct prime factors"
    (i.e. omega(f(n)) <= 2)

Usage:  python3 verify.py [LIMIT]        (default LIMIT = 5000)

Pure Python 3 standard library; sympy is used only as an optional cross-check.
Deterministic. Exit code 0 iff every check passes.

Sections
  1. Full factorisation of f(n), 1 <= n <= LIMIT, by trial division (+ sympy cross-check)
  2. Smallest counterexample / smallest n with omega = k
  3. Distribution of omega and Omega, primes, squarefree, violators
  4. omega distribution in blocks of 1000 (drift)
  5. Local structure: roots of x^3+x+1 mod p, p < 200; 2,5,7 / 3 / 9 / 27 checks
  6. Class-field check: 3 roots mod p  <=>  p = a^2 + ab + 8b^2   (3 < p < 20000, p != 31)
  7. Unboundedness: CRT witnesses for k = 3..10, brute-force smallest n with omega >= k, k = 3..6
"""
import sys
import time
from math import gcd, isqrt

# ---------------------------------------------------------------------------
# bookkeeping
# ---------------------------------------------------------------------------
FAILURES = []


def check(cond, label):
    """Record a PASS/FAIL line; any FAIL forces a non-zero exit code."""
    if not cond:
        FAILURES.append(label)
    print(f"  [{'PASS' if cond else 'FAIL'}] {label}")
    return cond


def section(title):
    print()
    print("=" * 78)
    print(title)
    print("=" * 78)


def f(n):
    return n * n * n + n + 1


def fmt_fac(fac):
    return " * ".join(f"{p}^{e}" if e > 1 else f"{p}" for p, e in sorted(fac.items()))


def prod_fac(fac):
    r = 1
    for p, e in fac.items():
        r *= p ** e
    return r


# ---------------------------------------------------------------------------
# primes, trial division, Miller-Rabin, Pollard-Brent
# ---------------------------------------------------------------------------
def primes_upto(n):
    if n < 2:
        return []
    s = bytearray([1]) * (n + 1)
    s[0] = s[1] = 0
    for i in range(2, isqrt(n) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(range(i * i, n + 1, i)))
    return [i for i in range(n + 1) if s[i]]


def factor_td(m, primes):
    """Trial division by `primes`; caller guarantees primes cover isqrt(m)+1,
    so a leftover cofactor > 1 is prime."""
    fac = {}
    for p in primes:
        if p * p > m:
            break
        if m % p == 0:
            e = 0
            while m % p == 0:
                m //= p
                e += 1
            fac[p] = e
    if m > 1:
        fac[m] = fac.get(m, 0) + 1
    return fac


_MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)  # deterministic for n < 3.3e24


def is_prime(n):
    if n < 2:
        return False
    for p in _MR_BASES:
        if n % p == 0:
            return n == p
    if n >= 3317044064679887385961981:
        raise ValueError("is_prime: n outside deterministic MR range")
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in _MR_BASES:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def iroot(n, k):
    """floor(n^(1/k)) for n >= 0."""
    if n < 2:
        return n
    x = int(round(n ** (1.0 / k)))
    while x ** k > n:
        x -= 1
    while (x + 1) ** k <= n:
        x += 1
    return x


def pollard_brent(n):
    if n % 2 == 0:
        return 2
    for c in range(1, 200):
        y, m, g, r, q = 2, 128, 1, 1, 1
        x = ys = 2
        while g == 1:
            x = y
            for _ in range(r):
                y = (y * y + c) % n
            k = 0
            while k < r and g == 1:
                ys = y
                for _ in range(min(m, r - k)):
                    y = (y * y + c) % n
                    q = q * abs(x - y) % n
                g = gcd(q, n)
                k += m
            r <<= 1
        if g == n:
            g = 1
            while g == 1:
                ys = (ys * ys + c) % n
                g = gcd(abs(x - ys), n)
        if g != n:
            return g
    raise RuntimeError(f"pollard_brent failed on {n}")


def distinct_primes_big(n, out):
    """Add the distinct prime factors of n (n has no tiny factors needed) to set out."""
    if n == 1:
        return
    if is_prime(n):
        out.add(n)
        return
    for k in (2, 3, 5, 7):
        r = iroot(n, k)
        if r ** k == n:
            distinct_primes_big(r, out)
            return
    d = pollard_brent(n)
    distinct_primes_big(d, out)
    distinct_primes_big(n // d, out)


# ---------------------------------------------------------------------------
# polynomial arithmetic over F_p (coeff lists, low -> high) and root finding
# ---------------------------------------------------------------------------
F_POLY = [1, 1, 0, 1]  # 1 + x + x^3


def ptrim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def pdivmod(a, b, p):
    a = ptrim([c % p for c in a])
    b = ptrim([c % p for c in b])
    db = len(b) - 1
    inv = pow(b[-1], -1, p)
    q = [0] * max(len(a) - db, 1)
    while len(a) - 1 >= db and a:
        c = a[-1] * inv % p
        sh = len(a) - 1 - db
        q[sh] = c
        for i in range(len(b)):
            a[sh + i] = (a[sh + i] - c * b[i]) % p
        ptrim(a)
    return ptrim(q), a


def pmul(a, b, p):
    if not a or not b:
        return []
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] = (r[i + j] + x * y) % p
    return ptrim(r)


def ppowmod(base, e, m, p):
    result = [1]
    base = pdivmod(base, m, p)[1]
    while e:
        if e & 1:
            result = pdivmod(pmul(result, base, p), m, p)[1]
        base = pdivmod(pmul(base, base, p), m, p)[1]
        e >>= 1
    return result


def psub(a, b, p):
    n = max(len(a), len(b))
    a = a + [0] * (n - len(a))
    b = b + [0] * (n - len(b))
    return ptrim([(x - y) % p for x, y in zip(a, b)])


def pgcd(a, b, p):
    a = ptrim([c % p for c in a])
    b = ptrim([c % p for c in b])
    while b:
        a, b = b, pdivmod(a, b, p)[1]
    if a:
        inv = pow(a[-1], -1, p)
        a = [c * inv % p for c in a]
    return a


def roots_brute(p):
    return [r for r in range(p) if (r * r * r + r + 1) % p == 0]


def roots_cz(p):
    """Distinct roots of x^3+x+1 mod odd prime p via gcd(x^p - x, f) + Cantor-Zassenhaus
    (deterministic shift sequence a = 0, 1, 2, ...)."""
    xp = ppowmod([0, 1], p, F_POLY, p)
    g = pgcd(F_POLY, psub(xp, [0, 1], p), p)
    roots = []

    def split(h):
        d = len(h) - 1
        if d <= 0:
            return
        if d == 1:
            roots.append((-h[0]) * pow(h[1], -1, p) % p)
            return
        for a in range(p):
            t = ppowmod([a, 1], (p - 1) // 2, h, p)
            t = psub(t, [1], p)
            g2 = pgcd(h, t, p)
            if 0 < len(g2) - 1 < d:
                split(g2)
                split(pdivmod(h, g2, p)[0])
                return
        raise RuntimeError(f"CZ split failed mod {p}")

    split(g)
    return sorted(roots)


def roots_mod_p(p):
    if p < 200:
        return roots_brute(p)
    return roots_cz(p)


def rep_form(p):
    """Return (a, b) with p = a^2 + a b + 8 b^2, or None.  (4p = (2a+b)^2 + 31 b^2)"""
    for b in range(0, isqrt(4 * p // 31) + 1):
        t = 4 * p - 31 * b * b
        u = isqrt(t)
        if u * u == t and (u - b) % 2 == 0:
            a = (u - b) // 2
            assert a * a + a * b + 8 * b * b == p
            return (a, b)
    return None


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


# ---------------------------------------------------------------------------
# main
# ---------------------------------------------------------------------------
def main():
    t_start = time.time()
    LIMIT = int(sys.argv[1]) if len(sys.argv) > 1 else 5000
    if LIMIT < 30:
        print("LIMIT must be >= 30")
        return 2
    print(f"verify.py: f(n) = n^3 + n + 1, LIMIT = {LIMIT}, Python {sys.version.split()[0]}")
    print("Conjecture under test: omega(f(n)) <= 2 for all n >= 1")

    # ------------------------------------------------------------------ 1
    section("1. Factorisation of f(n) for 1 <= n <= LIMIT (trial division)")
    B1 = isqrt(f(LIMIT)) + 1
    primes1 = primes_upto(B1)
    print(f"  sieve bound isqrt(f(LIMIT))+1 = {B1}, {len(primes1)} primes")
    facs = {}
    bad_prod = 0
    for n in range(1, LIMIT + 1):
        fac = factor_td(f(n), primes1)
        if prod_fac(fac) != f(n):
            bad_prod += 1
        facs[n] = fac
    check(bad_prod == 0, f"product of p^e equals f(n) for all {LIMIT} values")
    try:
        from sympy import factorint  # optional
        mism = [n for n in range(1, LIMIT + 1) if dict(factorint(f(n))) != facs[n]]
        if mism:
            print(f"  sympy cross-check: MISMATCH at n = {mism[:20]}")
        else:
            print(f"  sympy cross-check: OK ({LIMIT} values)")
        check(not mism, "sympy factorint agrees with trial division")
    except ImportError:
        print("  sympy not available")

    omega = {n: len(facs[n]) for n in facs}
    Omega = {n: sum(facs[n].values()) for n in facs}

    # ------------------------------------------------------------------ 2
    section("2. Smallest counterexample and smallest n with omega = k")
    first3 = next((n for n in range(1, LIMIT + 1) if omega[n] >= 3), None)
    if first3 is None:
        print(f"  No n <= {LIMIT} with omega(f(n)) >= 3: conjecture holds in range.")
    else:
        print(f"  Smallest n with omega(f(n)) >= 3:  n = {first3},  "
              f"f(n) = {f(first3)} = {fmt_fac(facs[first3])}  (omega = {omega[first3]})")
        print("  Small n for context:")
        for n in range(1, first3 + 1):
            print(f"    n = {n:3d}  f(n) = {f(n):6d} = {fmt_fac(facs[n]):<18} omega = {omega[n]}")
    print("  Smallest n with omega(f(n)) = k exactly:")
    for k in sorted(set(omega.values())):
        n = min(m for m in omega if omega[m] == k)
        print(f"    k = {k}: n = {n:5d}, f(n) = {f(n)} = {fmt_fac(facs[n])}")

    # ------------------------------------------------------------------ 3
    section(f"3. Distribution over 1 <= n <= {LIMIT}")
    print("  omega (distinct primes):")
    for k in sorted(set(omega.values())):
        c = sum(1 for v in omega.values() if v == k)
        print(f"    omega = {k}: {c:6d}  ({100.0 * c / LIMIT:6.2f}%)")
    print("  Omega (with multiplicity):")
    for k in sorted(set(Omega.values())):
        c = sum(1 for v in Omega.values() if v == k)
        print(f"    Omega = {k}: {c:6d}  ({100.0 * c / LIMIT:6.2f}%)")
    n_prime = sum(1 for n in facs if Omega[n] == 1)
    n_sqfree = sum(1 for n in facs if omega[n] == Omega[n])
    print(f"  f(n) prime:       {n_prime:6d}  ({100.0 * n_prime / LIMIT:6.2f}%)")
    print(f"  f(n) squarefree:  {n_sqfree:6d}  ({100.0 * n_sqfree / LIMIT:6.2f}%)")
    viol = [n for n in range(1, LIMIT + 1) if omega[n] >= 3]
    print(f"  Violators (omega >= 3), n <= {LIMIT}: {len(viol)}  ({100.0 * len(viol) / LIMIT:6.2f}%)")
    print("  First 20 violators:")
    for n in viol[:20]:
        print(f"    n = {n:4d}  f(n) = {f(n):>12d} = {fmt_fac(facs[n])}")

    # ------------------------------------------------------------------ 4
    section("4. omega distribution in blocks of 1000")
    kmax = max(omega.values())
    hdr = "  block          " + "".join(f"  w={k:<4d}" for k in range(1, kmax + 1)) + "   mean omega"
    print(hdr)
    for lo in range(1, LIMIT + 1, 1000):
        hi = min(lo + 999, LIMIT)
        vals = [omega[n] for n in range(lo, hi + 1)]
        row = "".join(f"  {sum(1 for v in vals if v == k):6d}" for k in range(1, kmax + 1))
        print(f"  {lo:5d}-{hi:<5d}    {row}   {sum(vals) / len(vals):.4f}")

    # ------------------------------------------------------------------ 5
    section("5. Local structure: roots of x^3 + x + 1 mod p, p < 200")
    print("  disc(x^3 + x + 1) = -4*1^3 - 27*1^2 = -31")
    small = primes_upto(199)
    rt = {p: roots_brute(p) for p in small}
    by = {k: [p for p in small if len(rt[p]) == k] for k in range(4)}
    print(f"  0 roots (never divide f(n)): {by[0]}")
    print(f"  1 root : {[(p, rt[p][0]) for p in by[1]]}")
    print(f"  2 roots: {[(p, rt[p]) for p in by[2]]}")
    print(f"  3 roots: {[(p, rt[p]) for p in by[3]]}")
    check(by[2] == [31], "only p = 31 has exactly 2 roots (ramified prime)")
    for r in rt[31]:
        fp = (3 * r * r + 1) % 31
        print(f"    mod 31: root {r}, f'({r}) = {fp} mod 31 -> "
              f"{'double root' if fp == 0 else 'simple root'}")
    # cross-validate CZ root finder against brute force
    cz_bad = [p for p in primes_upto(2000) if p > 3 and roots_cz(p) != roots_brute(p)]
    check(not cz_bad, "Cantor-Zassenhaus roots == brute-force roots for 3 < p < 2000")

    ns = range(1, LIMIT + 1)
    check(all(f(n) % p for n in ns for p in (2, 5, 7)),
          f"(a) 2, 5, 7 never divide f(n), n <= {LIMIT}")
    check(all((f(n) % 3 == 0) == (n % 3 == 1) for n in ns),
          f"(b) 3 | f(n)  <=>  n = 1 (mod 3), n <= {LIMIT}")
    check(all((f(n) % 9 == 0) == (n % 9 == 7) for n in ns),
          f"(c) 9 | f(n)  <=>  n = 7 (mod 9), n <= {LIMIT}")
    res27 = sorted({n % 27 for n in ns if f(n) % 27 == 0})
    ok27 = len(res27) == 1 and all((f(n) % 27 == 0) == (n % 27 == res27[0]) for n in ns)
    print(f"    residues r mod 27 with 27 | f(n): {res27}")
    check(ok27, f"(d) 27 | f(n)  <=>  n = {res27[0] if res27 else '?'} (mod 27), n <= {LIMIT}")
    res81 = sorted({n % 81 for n in ns if f(n) % 81 == 0})
    print(f"    (info) residues mod 81 with 81 | f(n): {res81}")

    # ------------------------------------------------------------------ 6
    section("6. Class-field check: 3 roots mod p  <=>  p = a^2 + ab + 8b^2  (3 < p < 20000, p != 31)")
    P6 = primes_upto(19999)
    rt6 = {p: roots_mod_p(p) for p in P6}
    mism6 = []
    n3 = 0
    for p in P6:
        if p <= 3 or p == 31:
            continue
        three = len(rt6[p]) == 3
        rep = rep_form(p)
        n3 += three
        if three != (rep is not None):
            mism6.append((p, len(rt6[p]), rep))
    tested = sum(1 for p in P6 if p > 3 and p != 31)
    print(f"  primes tested: {tested}; with 3 roots: {n3}; mismatches: {len(mism6)}")
    if mism6:
        print(f"  mismatches: {mism6[:50]}")
    check(not mism6, "3 roots  <=>  p = a^2 + ab + 8b^2")
    ex = [(p, rep_form(p), rt6[p]) for p in P6 if len(rt6[p]) == 3][:6]
    print("  first fully split primes (p, (a,b), roots):")
    for e in ex:
        print(f"    {e}")
    # extra: 1 root <=> (p/31) = -1 (i.e. -31 is a non-residue mod p)
    bad1 = [p for p in P6 if p > 3 and p != 31 and (len(rt6[p]) == 1) != (legendre(p, 31) == -1)]
    check(not bad1, "(extra) 1 root  <=>  (p/31) = -1, 3 < p < 20000, p != 31")
    total = len(P6)
    print(f"  Root-count fractions over all {total} primes p < 20000 (Chebotarev S3: 1/3, 1/2, 0, 1/6):")
    for k, pred in ((0, 1 / 3), (1, 1 / 2), (2, 0.0), (3, 1 / 6)):
        c = sum(1 for p in P6 if len(rt6[p]) == k)
        print(f"    {k} roots: {c:5d}  fraction {c / total:.4f}  (predicted {pred:.4f})")

    # ------------------------------------------------------------------ 7
    section("7. Unboundedness of omega(f(n))")
    print("  7a. CRT witnesses (first k primes with a root, smallest root each)")
    split_primes = [p for p in P6 if rt6[p]]
    crt = {}
    for k in range(3, 11):
        ps = split_primes[:k]
        n, M = 0, 1
        for p in ps:
            r = rt6[p][0]
            # solve n + M t = r (mod p)
            t = (r - n) * pow(M, -1, p) % p
            n, M = n + M * t, M * p
        if n == 0:
            n = M
        ok = all(f(n) % p == 0 for p in ps)
        check(ok, f"k = {k:2d}: primes {ps}, roots {[rt6[p][0] for p in ps]} -> n = {n}; "
                  f"all p_i | f(n), so omega(f(n)) >= {k}")
        crt[k] = n

    print()
    CAP = 2_000_000
    KS = [3, 4, 5, 6]
    FCAP = f(CAP)
    SB = 100_000  # sieve primes up to SB using their roots mod p
    tb = time.time()
    sieve_table = [(p, rt) for p in primes_upto(SB)
                   for rt in [rt6[p] if p < 20000 else roots_cz(p)] if rt]
    maxL = 0
    while SB ** (maxL + 1) <= FCAP:
        maxL += 1  # max number of prime factors > SB of any f(n), n <= CAP
    print(f"  7b. Brute-force smallest n with omega(f(n)) >= k, k = {KS}, cap n <= {CAP}")
    print(f"      method: root-sieve over primes <= {SB} ({len(sieve_table)} primes with roots),")
    print(f"      cofactor (all factors > {SB}, at most {maxL} of them) via MR / perfect-power /"
          f" Pollard-Brent; root table built in {time.time() - tb:.1f}s")

    found = {}
    remaining = sorted(KS)
    cross_bad = []
    cross_n = 0
    BLOCK = 50_000
    lo = 1
    while lo <= CAP and (remaining or lo <= LIMIT):
        hi = min(CAP, lo + BLOCK - 1)
        divs = [[] for _ in range(hi - lo + 1)]
        for p, rs in sieve_table:
            for r in rs:
                for n in range(lo + (r - lo) % p, hi + 1, p):
                    divs[n - lo].append(p)
        for n in range(lo, hi + 1):
            d = divs[n - lo]
            s = len(d)
            need_exact = n <= LIMIT
            kmin = remaining[0] if remaining else None
            if not need_exact and (kmin is None or s + maxL < kmin):
                continue
            c = f(n)
            for p in d:
                while c % p == 0:
                    c //= p
            if c == 1:
                L = 0
            elif c < SB * SB or is_prime(c):
                L = 1
            else:
                big = set()
                distinct_primes_big(c, big)
                L = len(big)
            om = s + L
            if n <= LIMIT:
                cross_n += 1
                if om != omega[n]:
                    cross_bad.append(n)
            while remaining and om >= remaining[0]:
                found[remaining.pop(0)] = n
        lo = hi + 1
    searched_to = lo - 1
    check(not cross_bad, f"sieve-based omega == trial-division omega for all {cross_n} n <= {LIMIT}")
    for k in KS:
        if k in found:
            n = found[k]
            # independent re-factorisation: trial division by all primes <= SB, then
            # MR / Pollard-Brent on the cofactor
            m, fac = f(n), {}
            for p in primes_upto(SB):
                if m % p == 0:
                    e = 0
                    while m % p == 0:
                        m //= p
                        e += 1
                    fac[p] = e
            if m > 1:
                bs = set()
                distinct_primes_big(m, bs)
                for q in bs:
                    e = 0
                    while m % q == 0:
                        m //= q
                        e += 1
                    fac[q] = e
            ok = prod_fac(fac) == f(n) and len(fac) >= k and all(is_prime(q) for q in fac)
            print(f"      k = {k}: smallest n = {n}, f(n) = {f(n)} = {fmt_fac(fac)} (omega = {len(fac)})")
            check(ok, f"k = {k}: factorisation verified, omega >= {k}")
            check(n <= crt[k], f"k = {k}: brute-force n = {n} <= CRT witness {crt[k]}")
        else:
            print(f"      k = {k}: not found below cap {CAP}")
    print(f"      searched n = 1..{searched_to} (stopped once all k found or cap reached)")

    # ------------------------------------------------------------------ summary
    section("Summary")
    if first3 is not None:
        print(f"  Conjecture REFUTED: smallest counterexample n = {first3}, "
              f"f({first3}) = {f(first3)} = {fmt_fac(facs[first3])}")
    else:
        print(f"  No counterexample for n <= {LIMIT}")
    print(f"  Checks failed: {len(FAILURES)}")
    for fl in FAILURES:
        print(f"    FAIL: {fl}")
    print(f"  Total runtime: {time.time() - t_start:.1f}s")
    return 0 if not FAILURES else 1


if __name__ == "__main__":
    sys.exit(main())
