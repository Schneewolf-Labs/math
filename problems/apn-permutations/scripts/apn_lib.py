#!/usr/bin/env python3
"""Deterministic, stdlib-only primitives for vectorial Boolean functions F_2^n -> F_2^n.

Encoding: a vector of F_2^n is an int 0 .. 2^n - 1 (bit i = coordinate i).
Vector addition is XOR. A function F is a list `F` of length 2^n with F[x] in range.

Field arithmetic: GF(2^n) elements use the same bit encoding, read as polynomials
over F_2 in a formal variable X (bit i = coefficient of X^i), reduced modulo the
explicitly stated irreducible polynomial in IRREDUCIBLE below.
"""

from __future__ import annotations

# Irreducible polynomials used throughout (int bit-encoding, includes the leading term).
IRREDUCIBLE = {
    3: 0b1011,        # X^3 + X + 1
    4: 0b10011,       # X^4 + X + 1
    6: 0b1000011,     # X^6 + X + 1
    8: 0b100011011,   # X^8 + X^4 + X^3 + X + 1  (AES / FIPS-197 field)
}


# ---------------------------------------------------------------- field GF(2^n)

def gf_mul(a: int, b: int, n: int, poly: int | None = None) -> int:
    """Product in GF(2^n) = F_2[X]/(poly)."""
    if poly is None:
        poly = IRREDUCIBLE[n]
    r = 0
    top = 1 << n
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if a & top:
            a ^= poly
    return r


def gf_pow(a: int, e: int, n: int, poly: int | None = None) -> int:
    r = 1
    while e:
        if e & 1:
            r = gf_mul(r, a, n, poly)
        a = gf_mul(a, a, n, poly)
        e >>= 1
    return r


def is_irreducible(poly: int) -> bool:
    """Trial division over F_2[X] (fine for degree <= 16)."""
    d = poly.bit_length() - 1
    if d < 1:
        return False

    def pmod(a: int, b: int) -> int:
        db = b.bit_length() - 1
        while a and a.bit_length() - 1 >= db:
            a ^= b << (a.bit_length() - 1 - db)
        return a

    for q in range(2, 1 << (d // 2 + 1)):
        if 0 < q.bit_length() - 1 <= d // 2 and pmod(poly, q) == 0:
            return False
    return True


def power_map(e: int, n: int, poly: int | None = None) -> list[int]:
    return [gf_pow(x, e, n, poly) for x in range(1 << n)]


# ---------------------------------------------------------------- differential

def ddt(F: list[int]) -> list[list[int]]:
    N = len(F)
    T = [[0] * N for _ in range(N)]
    for a in range(N):
        row = T[a]
        for x in range(N):
            row[F[x ^ a] ^ F[x]] += 1
    return T


def differential_uniformity(F: list[int]) -> int:
    T = ddt(F)
    return max(max(T[a]) for a in range(1, len(F)))


def is_apn(F: list[int]) -> bool:
    return differential_uniformity(F) == 2


def is_perm(F: list[int]) -> bool:
    return sorted(F) == list(range(len(F)))


# ---------------------------------------------------------------- linear / Walsh

def parity(v: int) -> int:
    return bin(v).count("1") & 1


def walsh_spectrum(F: list[int]) -> list[list[int]]:
    """W[b][a] = sum_x (-1)^(b.F(x) + a.x), via fast Walsh-Hadamard per component b."""
    N = len(F)
    W = []
    for b in range(N):
        f = [1 - 2 * parity(b & F[x]) for x in range(N)]
        h = 1
        while h < N:
            for i in range(0, N, 2 * h):
                for j in range(i, i + h):
                    u, v = f[j], f[j + h]
                    f[j], f[j + h] = u + v, u - v
            h *= 2
        W.append(f)
    return W


def nonlinearity(F: list[int]) -> int:
    N = len(F)
    W = walsh_spectrum(F)
    m = max(abs(W[b][a]) for b in range(1, N) for a in range(N))
    return N // 2 - m // 2


# ---------------------------------------------------------------- AES S-box

def aes_affine(x: int) -> int:
    """FIPS-197 Sec. 5.1.1 affine map: b'_i = b_i ^ b_{i+4} ^ b_{i+5} ^ b_{i+6} ^ b_{i+7} ^ c_i, c=0x63."""
    r = 0
    for i in range(8):
        bit = ((x >> i) ^ (x >> ((i + 4) % 8)) ^ (x >> ((i + 5) % 8))
               ^ (x >> ((i + 6) % 8)) ^ (x >> ((i + 7) % 8)) ^ (0x63 >> i)) & 1
        r |= bit << i
    return r


def aes_sbox() -> list[int]:
    inv = [0] + [gf_pow(x, 254, 8) for x in range(1, 256)]  # 0 -> 0 convention
    return [aes_affine(inv[x]) for x in range(256)]
