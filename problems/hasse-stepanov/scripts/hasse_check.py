#!/usr/bin/env python3
"""
hasse_check.py -- numerical check of the Hasse bound for elliptic curves over F_p.

    E : y^2 = x^3 + a x + b,   4a^3 + 27b^2 != 0 (mod p),   p >= 5 prime
    #E(F_p) = 1 + sum_{x in F_p} (1 + chi(x^3 + a x + b))       (chi = Legendre symbol)
    a_p     = p + 1 - #E(F_p)
    Hasse:   |a_p| <= 2 sqrt(p)          (checked exactly as a_p^2 <= 4p)

Usage:  python3 hasse_check.py [PMAX] [SAMPLES] [EXHAUSTIVE_MAX]
        defaults: PMAX = 2000, SAMPLES = 300 random curves per prime,
                  EXHAUSTIVE_MAX = 200 (every (a,b) for p <= this).

Pure Python 3 standard library. Deterministic (random.Random(20261201)).
Exit code 0 iff every check passes.

Sections
  1. Hasse bound: exhaustive for small p, fixed-seed random sample for larger p
  2. Every integer t with |t| <= 2 sqrt(p) occurs as a_p (exhaustive range; Deuring/Waterhouse)
  3. Known example: y^2 = x^3 - x (CM by Z[i]): a_p = 0 for p = 3 mod 4,
     and |a_p| = 2|u| where p = u^2 + v^2 with u odd, for p = 1 mod 4
  4. Known example: 11a1 (y^2 + y = x^3 - x^2 - 10x - 20). The a_p are the
     coefficients of q * prod_{n>=1} (1 - q^n)^2 (1 - q^{11n})^2 (Eichler-Shimura).
     Checked on the long model, and on the short model y^2 = x^3 - 27 c4 x - 54 c6
     with c4 = 496, c6 = 20008.
  5. Sato-Tate histograms of a_p / (2 sqrt p): 11a1 (non-CM) and x^3 - x (CM) over
     varying p, and all curves over one fixed p.
"""
import math
import random
import sys
import time
from math import isqrt

FAILURES = []


def check(cond, label):
    if not cond:
        FAILURES.append(label)
    print(f"  [{'PASS' if cond else 'FAIL'}] {label}")
    return cond


def section(title):
    print()
    print("=" * 78)
    print(title)
    print("=" * 78)


def primes_upto(n):
    sieve = bytearray([1]) * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, isqrt(n) + 1):
        if sieve[i]:
            sieve[i * i :: i] = bytearray(len(range(i * i, n + 1, i)))
    return [i for i in range(n + 1) if sieve[i]]


def legendre_table(p):
    """chi[v] for v in 0..p-1: 0, +1 (nonzero square) or -1."""
    chi = [-1] * p
    chi[0] = 0
    for x in range(1, (p - 1) // 2 + 1):
        chi[x * x % p] = 1
    return chi


class Field:
    """Per-prime precomputation so that each curve costs one O(p) pass."""

    def __init__(self, p):
        self.p = p
        self.chi = legendre_table(p)
        self.xs = range(p)
        self.cubes = [x * x * x % p for x in range(p)]

    def ap_short(self, a, b):
        """a_p of y^2 = x^3 + a x + b. #E = 1 + p + sum chi(f(x)), so a_p = -sum chi."""
        p, chi, cubes = self.p, self.chi, self.cubes
        s = 0
        for x in self.xs:
            s += chi[(cubes[x] + a * x + b) % p]
        return -s

    def npoints_short(self, a, b):
        return self.p + 1 - self.ap_short(a, b)


def hasse_ok(ap, p):
    return ap * ap <= 4 * p


def semicircle_hist(values, nbins=10):
    """Histogram of values in [-1,1] vs the Sato-Tate density (2/pi) sqrt(1 - t^2)."""
    counts = [0] * nbins
    for v in values:
        i = min(nbins - 1, int((v + 1) / 2 * nbins))
        counts[i] += 1
    tot = len(values)

    def F(t):  # CDF of the semicircle law on [-1,1]
        return 0.5 + (t * math.sqrt(1 - t * t) + math.asin(t)) / math.pi

    lines = []
    for i in range(nbins):
        lo = -1 + 2 * i / nbins
        hi = lo + 2 / nbins
        exp = tot * (F(hi) - F(lo))
        bar = "#" * round(40 * counts[i] / max(counts)) if max(counts) else ""
        lines.append(f"    [{lo:+.2f},{hi:+.2f})  obs {counts[i]:6d}  ST-exp {exp:8.1f}  {bar}")
    chi2 = sum((counts[i] - tot * (F(-1 + 2 * (i + 1) / nbins) - F(-1 + 2 * i / nbins))) ** 2
               / (tot * (F(-1 + 2 * (i + 1) / nbins) - F(-1 + 2 * i / nbins))) for i in range(nbins))
    return lines, chi2


def eta_11a_coeffs(N):
    """Coefficients c_1..c_N of q * prod (1-q^n)^2 (1-q^{11n})^2."""
    s = [0] * N  # s[i] = coeff of q^i in the product, i < N
    s[0] = 1

    def mul_one_minus(step):
        # multiply s by (1 - q^step) in place
        for i in range(N - 1, step - 1, -1):
            s[i] -= s[i - step]

    for n in range(1, N):
        mul_one_minus(n)
        mul_one_minus(n)
        if 11 * n < N:
            mul_one_minus(11 * n)
            mul_one_minus(11 * n)
    return {i + 1: s[i] for i in range(N)}  # coeff of q^(i+1)


def main():
    PMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
    SAMPLES = int(sys.argv[2]) if len(sys.argv) > 2 else 300
    EXMAX = int(sys.argv[3]) if len(sys.argv) > 3 else 200
    rng = random.Random(20261201)
    t0 = time.time()
    primes = [p for p in primes_upto(PMAX) if p >= 5]
    print(f"hasse_check.py  PMAX={PMAX}  SAMPLES={SAMPLES}  EXHAUSTIVE_MAX={EXMAX}  "
          f"primes 5..{primes[-1]} ({len(primes)} primes)")

    # ------------------------------------------------------------------ 1
    section("1. Hasse bound |a_p| <= 2 sqrt(p) for y^2 = x^3 + a x + b")
    fields = {}
    n_curves = 0
    n_exh = 0
    violations = []
    worst = (0.0, None)
    all_values_by_p = {}
    exhaustive_aps = {}
    for p in primes:
        F = Field(p)
        fields[p] = F
        if p <= EXMAX:
            pairs = [(a, b) for a in range(p) for b in range(p)]
        else:
            pairs = [(rng.randrange(p), rng.randrange(p)) for _ in range(SAMPLES)]
        aps = []
        for a, b in pairs:
            if (4 * a ** 3 + 27 * b * b) % p == 0:
                continue
            ap = F.ap_short(a, b)
            n_curves += 1
            aps.append(ap)
            r = abs(ap) / (2 * math.sqrt(p))
            if r > worst[0]:
                worst = (r, (p, a, b, ap))
            if not hasse_ok(ap, p):
                violations.append((p, a, b, ap))
        if p <= EXMAX:
            n_exh += len(aps)
            exhaustive_aps[p] = aps
        all_values_by_p[p] = aps
    print(f"  curves checked: {n_curves}  ({n_exh} exhaustive over p <= {EXMAX}, "
          f"rest = {SAMPLES} random (a,b) per prime, singular ones skipped)")
    print(f"  violations: {len(violations)}")
    for v in violations[:10]:
        print(f"    VIOLATION p={v[0]} a={v[1]} b={v[2]} a_p={v[3]}")
    r, (wp, wa, wb, wap) = worst
    print(f"  max |a_p|/(2 sqrt p) = {r:.6f}  at p={wp}, (a,b)=({wa},{wb}), a_p={wap}")
    check(not violations, f"no Hasse violations among {n_curves} curves, 5 <= p <= {primes[-1]}")
    check(r <= 1.0, "max |a_p|/(2 sqrt p) <= 1")

    # ------------------------------------------------------------------ 2
    section("2. Every t with |t| <= 2 sqrt(p) is some a_p (exhaustive range)")
    missing_any = []
    for p, aps in exhaustive_aps.items():
        got = set(aps)
        T = isqrt(4 * p)  # largest t with t^2 <= 4p
        missing = [t for t in range(-T, T + 1) if t not in got]
        if missing:
            missing_any.append((p, missing))
    print(f"  primes checked: {len(exhaustive_aps)} (5..{max(exhaustive_aps)})")
    check(not missing_any, "every |t| <= 2 sqrt(p) occurs (no gaps)"
          + ("" if not missing_any else f"; gaps: {missing_any[:3]}"))

    # ------------------------------------------------------------------ 3
    section("3. Known example y^2 = x^3 - x  (CM, j = 1728)")
    bad3 = []
    bad1 = []
    cm_vals = []
    for p in primes:
        ap = fields[p].ap_short(p - 1, 0)
        cm_vals.append(ap / (2 * math.sqrt(p)))
        if p % 4 == 3:
            if ap != 0:
                bad3.append((p, ap))
        else:
            # p = u^2 + v^2 with u odd
            u = next(u for u in range(1, isqrt(p) + 1, 2) if isqrt(p - u * u) ** 2 == p - u * u)
            if abs(ap) != 2 * u:
                bad1.append((p, ap, u))
    n3 = sum(1 for p in primes if p % 4 == 3)
    print(f"  p = 3 mod 4: {n3} primes, a_p != 0 for {len(bad3)}")
    print(f"  p = 1 mod 4: {len(primes) - n3} primes, |a_p| != 2|u| for {len(bad1)}")
    print("  first few: " + ", ".join(f"a_{p}={fields[p].ap_short(p - 1, 0)}" for p in primes[:10]))
    check(not bad3, "a_p(x^3 - x) = 0 for every p = 3 mod 4")
    check(not bad1, "|a_p(x^3 - x)| = 2|u| where p = u^2 + v^2, u odd, for every p = 1 mod 4")

    # ------------------------------------------------------------------ 4
    section("4. Known example 11a1 vs the eta-product q prod (1-q^n)^2 (1-q^11n)^2")
    coeff = eta_11a_coeffs(primes[-1] + 1)
    published = {2: -2, 3: -1, 5: 1, 7: -2, 13: 4, 17: -2, 19: 0, 23: -1, 29: 0, 31: 7}
    # the first q-expansion coefficients as printed in LMFDB/Cremona tables for 11.a
    check(all(coeff[p] == v for p, v in published.items()),
          "eta-product coefficients match the tabulated a_p of 11a for p <= 31")
    mism_long = []
    mism_short = []
    st_vals = []
    for p in primes:
        if p == 11:
            continue
        F = fields[p]
        chi = F.chi
        # long model: y^2 + y = x^3 - x^2 - 10x - 20  <=>  (2y+1)^2 = 4x^3 - 4x^2 - 40x - 79
        s = 0
        for x in range(p):
            s += chi[(4 * x ** 3 - 4 * x * x - 40 * x - 79) % p]
        ap_long = -s
        ap_short = F.ap_short((-27 * 496) % p, (-54 * 20008) % p)
        if ap_long != coeff[p]:
            mism_long.append((p, ap_long, coeff[p]))
        if ap_short != coeff[p]:
            mism_short.append((p, ap_short, coeff[p]))
        st_vals.append(coeff[p] / (2 * math.sqrt(p)))
    print(f"  good primes 5 <= p <= {primes[-1]}, p != 11: {len(st_vals)}")
    print("  a_p(11a1) for p = 5..47: " + ", ".join(f"{coeff[p]}" for p in primes if p <= 47 and p != 11))
    check(not mism_long, f"long model point count = eta coefficient for all good p (mismatches: {mism_long[:3]})")
    check(not mism_short, f"short model y^2 = x^3 - 13392x - 1080432 agrees too (mismatches: {mism_short[:3]})")

    # ------------------------------------------------------------------ 5
    section("5. Sato-Tate: histograms of a_p / (2 sqrt p)")
    lines, chi2 = semicircle_hist(st_vals)
    print(f"  (a) 11a1, non-CM, {len(st_vals)} primes 5..{primes[-1]}:  chi^2 vs semicircle = {chi2:.1f} (9 dof)")
    print("\n".join(lines))
    lines, chi2cm = semicircle_hist(cm_vals)
    nz = sum(1 for v in cm_vals if v == 0)
    print(f"  (b) y^2 = x^3 - x, CM, {len(cm_vals)} primes: {nz} exact zeros; chi^2 vs semicircle = {chi2cm:.1f}"
          " (CM curves follow a different law: half zeros, the rest 1/(pi sqrt(1-t^2)))")
    print("\n".join(lines))
    pfix = max(exhaustive_aps)
    vals = [ap / (2 * math.sqrt(pfix)) for ap in exhaustive_aps[pfix]]
    lines, chi2fix = semicircle_hist(vals, nbins=11)
    print(f"  (c) all {len(vals)} nonsingular curves over F_{pfix}, 11 bins so t = 0 is mid-bin:"
          f"  chi^2 vs semicircle = {chi2fix:.1f} (10 dof)")
    print("      Fixed p, varying curve: Birch's 'vertical' Sato-Tate holds only as p -> oo. At fixed p the")
    print("      a_p sit on ~4 sqrt(p) integers with class-number weights, and 39k samples resolve that lattice.")
    print("\n".join(lines))
    # Loose sanity: 11a1 histogram should be much closer to the semicircle than the CM one.
    check(chi2 < chi2cm, "non-CM 11a1 is closer to the semicircle than CM x^3 - x")

    # ------------------------------------------------------------------ summary
    print()
    print(f"elapsed {time.time() - t0:.1f}s")
    if FAILURES:
        print(f"FAILED {len(FAILURES)} check(s):")
        for f in FAILURES:
            print("  -", f)
        sys.exit(1)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
