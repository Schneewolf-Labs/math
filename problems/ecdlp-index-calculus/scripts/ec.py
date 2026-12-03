"""Toy elliptic curves y^2 = x^3 + a x + b over F_p, p prime <= 2^48.

Stdlib only. Points are affine tuples (x, y); the point at infinity is None.

Point counting: we only ever need curves of PRIME order, and for those a
rigorous shortcut exists (Mestre-style baby-step giant-step on one point):

  pick a random point P, find t in [-2sqrt(p), 2sqrt(p)] with (p+1-t)P = O by
  BSGS (O(p^{1/4}) group ops).  If M = p+1-t is prime then ord(P) = M, and #E is
  a multiple of M inside the Hasse interval, whose width 4sqrt(p)+1 is < M, so
  #E = M exactly.  If #E is prime, every candidate M must equal #E, so a
  non-prime candidate proves #E is not prime and we reject the curve.

This never returns a wrong order; it can only reject curves.
"""
import math
import random

MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)  # deterministic < 3.3e24


def is_prime(n):
    if n < 2:
        return False
    for q in MR_BASES:
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in MR_BASES:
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


def sqrt_mod(a, p):
    """Tonelli-Shanks. Returns some y with y^2 = a mod p, or None."""
    a %= p
    if a == 0:
        return 0
    if p % 4 == 3:
        y = pow(a, (p + 1) // 4, p)
        return y if y * y % p == a else None
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, t2 = 0, t
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, b * b % p, t * b * b % p, r * b % p
    return r


class Curve:
    def __init__(self, p, a, b):
        assert is_prime(p) and p > 3
        a %= p
        b %= p
        assert (4 * a * a * a + 27 * b * b) % p != 0, "singular"
        self.p, self.a, self.b = p, a, b

    def __repr__(self):
        return f"E(p={self.p}, a={self.a}, b={self.b})"

    def rhs(self, x):
        p = self.p
        return (x * x * x + self.a * x + self.b) % p

    def on_curve(self, P):
        if P is None:
            return True
        x, y = P
        return (y * y - self.rhs(x)) % self.p == 0

    def lift_x(self, x):
        """Return (x, y) with y = sqrt_mod(...) or None if x is not an abscissa."""
        y = sqrt_mod(self.rhs(x), self.p)
        return None if y is None else (x % self.p, y)

    def neg(self, P):
        return None if P is None else (P[0], (-P[1]) % self.p)

    def add(self, P, Q):
        if P is None:
            return Q
        if Q is None:
            return P
        p = self.p
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            lam = (3 * x1 * x1 + self.a) * pow(2 * y1, -1, p) % p
        else:
            lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
        x3 = (lam * lam - x1 - x2) % p
        return (x3, (lam * (x1 - x3) - y1) % p)

    def sub(self, P, Q):
        return self.add(P, self.neg(Q))

    # Jacobian coordinates for scalar multiplication (no inversions inside).
    def _jdbl(self, X, Y, Z):
        p = self.p
        if Y == 0 or Z == 0:
            return (1, 1, 0)
        YY = Y * Y % p
        S = 4 * X * YY % p
        ZZ = Z * Z % p
        M = (3 * X * X + self.a * ZZ * ZZ) % p
        X3 = (M * M - 2 * S) % p
        Y3 = (M * (S - X3) - 8 * YY * YY) % p
        Z3 = 2 * Y * Z % p
        return (X3, Y3, Z3)

    def _jadd_affine(self, X1, Y1, Z1, x2, y2):
        p = self.p
        if Z1 == 0:
            return (x2, y2, 1)
        Z1Z1 = Z1 * Z1 % p
        U2 = x2 * Z1Z1 % p
        S2 = y2 * Z1 * Z1Z1 % p
        H = (U2 - X1) % p
        r = (S2 - Y1) % p
        if H == 0:
            if r == 0:
                return self._jdbl(X1, Y1, Z1)
            return (1, 1, 0)
        HH = H * H % p
        HHH = H * HH % p
        V = X1 * HH % p
        X3 = (r * r - HHH - 2 * V) % p
        Y3 = (r * (V - X3) - Y1 * HHH) % p
        Z3 = Z1 * H % p
        return (X3, Y3, Z3)

    def mul(self, k, P):
        if P is None:
            return None
        if k < 0:
            k, P = -k, self.neg(P)
        if k == 0:
            return None
        x, y = P
        X, Y, Z = 1, 1, 0
        for bit in bin(k)[2:]:
            X, Y, Z = self._jdbl(X, Y, Z)
            if bit == "1":
                X, Y, Z = self._jadd_affine(X, Y, Z, x, y)
        if Z == 0:
            return None
        p = self.p
        zi = pow(Z, -1, p)
        zi2 = zi * zi % p
        return (X * zi2 % p, Y * zi2 * zi % p)

    def random_point(self, rng):
        while True:
            P = self.lift_x(rng.randrange(self.p))
            if P is not None:
                if rng.random() < 0.5:
                    P = self.neg(P)
                return P


def prime_order(E, rng):
    """Return #E if it is prime (rigorous, see module docstring), else None."""
    p = E.p
    P = E.random_point(rng)
    W = math.isqrt(4 * p)  # |t| <= W
    m = math.isqrt(2 * W + 1) + 1
    baby = {}
    R = None
    for j in range(m):
        baby.setdefault(R, j)
        R = E.add(R, P)
    step = E.neg(E.mul(m, P))
    G = E.add(E.mul(p + 1, P), E.mul(W, P))  # Q - (-W)P
    cands = set()
    for i in range(2 * W // m + 2):
        j = baby.get(G)
        if j is not None:
            t = -W + i * m + j
            if -W <= t <= W:
                cands.add(p + 1 - t)
        G = E.add(G, step)
    if len(cands) != 1:
        return None
    M = cands.pop()
    if not is_prime(M) or E.mul(M, P) is not None:
        return None
    assert M > 4 * math.isqrt(p) + 4
    return M


def random_prime(lo, hi, rng):
    while True:
        q = rng.randrange(lo, hi) | 1
        if is_prime(q):
            return q


def gen_curve(bits, rng):
    """Curve with prime group order n, p ~ 2^bits (p in [0.75, 1.25]*2^bits).

    Returns (E, n, P) with P a generator (any non-identity point)."""
    lo = (1 << bits) - (1 << (bits - 2))
    hi = (1 << bits) + (1 << (bits - 2))
    while True:
        p = random_prime(lo, hi, rng)
        for _ in range(200):
            a, b = rng.randrange(p), rng.randrange(p)
            if (4 * a ** 3 + 27 * b * b) % p == 0:
                continue
            E = Curve(p, a, b)
            n = prime_order(E, rng)
            if n is not None:
                return E, n, E.random_point(rng)


def brute_order(E):
    """Naive count, for tiny p only (self-check of prime_order)."""
    p = E.p
    cnt = 1
    for x in range(p):
        v = E.rhs(x)
        if v == 0:
            cnt += 1
        elif pow(v, (p - 1) // 2, p) == 1:
            cnt += 2
    return cnt


def self_check(seed=1, verbose=True):
    rng = random.Random(seed)
    ok = True
    # 1. prime_order vs brute force on small primes
    agree = 0
    for _ in range(300):
        p = random_prime(1000, 5000, rng)
        a, b = rng.randrange(p), rng.randrange(p)
        if (4 * a ** 3 + 27 * b * b) % p == 0:
            continue
        E = Curve(p, a, b)
        N = brute_order(E)
        M = prime_order(E, rng)
        if M is not None:
            ok &= (M == N)
            agree += 1
        elif is_prime(N):
            # allowed only if the random point happened to be ... never for prime N
            ok = False
    # 2. group law sanity + n*R = O on generated curves of several sizes
    sizes = (16, 24, 32, 40, 48)
    for bits in sizes:
        E, n, P = gen_curve(bits, rng)
        for _ in range(5):
            R = E.random_point(rng)
            S = E.random_point(rng)
            ok &= E.on_curve(R) and E.mul(n, R) is None and E.mul(n + 1, R) == R
            ok &= E.add(R, S) == E.add(S, R) and E.on_curve(E.add(R, S))
            k1, k2 = rng.randrange(n), rng.randrange(n)
            ok &= E.add(E.mul(k1, R), E.mul(k2, R)) == E.mul(k1 + k2, R)
        if verbose:
            print(f"  bits={bits}: {E}, n={n} (prime), n*R=O for 5 random R")
    if verbose:
        print(f"  prime_order agreed with brute-force count on {agree} prime-order curves")
    return ok


if __name__ == "__main__":
    import sys
    r = self_check()
    print("ec.py self-check:", "PASS" if r else "FAIL")
    sys.exit(0 if r else 1)
