#!/usr/bin/env python3
"""Sanity anchors for apn-permutations (stdlib only, deterministic, < 60 s).

Asserts:
  * X^3 + X + 1, X^4 + X + 1, X^6 + X + 1, X^8 + X^4 + X^3 + X + 1 irreducible.
  * x^3 over F_8 is an APN permutation; x^3 over F_16 is APN and NOT a permutation.
  * inversion x^14 over F_16 has DU = 4.
  * AES S-box (inverse mod X^8+X^4+X^3+X+1, FIPS-197 affine map, c=0x63): first 16
    entries match FIPS-197; permutation; DU = 4; nonlinearity 112.
  * PRESENT S-box c56b90ad3ef84712 is a permutation with DU = 4.
  * DIM6_APN_PERM (literal 64-entry table) is a permutation and APN, and equals the
    open-butterfly construction H_alpha (alpha = X in F_8 = F_2[X]/(X^3+X+1)) below.
  * Route-B search agrees with known facts on tiny cases: n=3 has APN permutations,
    n=4 at levels L2+ and L4 has none (complete, 602,777 / 15,537 nodes).
"""

from __future__ import annotations

import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import apn_lib as L  # noqa: E402
import dim4_backtrack as B  # noqa: E402

FIPS197_FIRST16 = [0x63, 0x7c, 0x77, 0x7b, 0xf2, 0x6b, 0x6f, 0xc5,
                   0x30, 0x01, 0x67, 0x2b, 0xfe, 0xd7, 0xab, 0x76]
PRESENT = [int(c, 16) for c in "c56b90ad3ef84712"]

# Encoding: input v = x + 8*y, output = first + 8*second, x,y in F_8 (bit-encoded mod X^3+X+1).
DIM6_APN_PERM = [
    0, 10, 60, 22, 27, 33, 47, 53, 30, 21, 1, 46, 48, 13, 38, 63,
    49, 25, 42, 36, 20, 9, 3, 56, 45, 17, 26, 4, 50, 61, 8, 37,
    59, 5, 40, 51, 19, 31, 14, 39, 34, 58, 18, 43, 52, 24, 11, 6,
    12, 16, 28, 35, 44, 7, 54, 62, 23, 57, 41, 32, 2, 29, 55, 15,
]


def open_butterfly(alpha: int) -> list[int]:
    """H(x,y) = (R_z(y), z) with z = R_y^{-1}(x), R_k(t) = (t + alpha*k)^3 + k^3 over F_8."""
    m = lambda a, b: L.gf_mul(a, b, 3)  # noqa: E731
    cube = lambda t: m(m(t, t), t)  # noqa: E731
    R = lambda k, t: cube(t ^ m(alpha, k)) ^ cube(k)  # noqa: E731
    T = []
    for v in range(64):
        x, y = v & 7, v >> 3
        z = next(t for t in range(8) if R(y, t) == x)
        T.append(R(z, y) | (z << 3))
    return T


def main() -> None:
    t0 = time.time()
    for n, p in L.IRREDUCIBLE.items():
        assert L.is_irreducible(p), n
    c8 = L.power_map(3, 3)
    assert L.is_perm(c8) and L.is_apn(c8)
    c16 = L.power_map(3, 4)
    assert L.is_apn(c16) and not L.is_perm(c16)
    inv16 = L.power_map(14, 4)
    assert L.is_perm(inv16) and L.differential_uniformity(inv16) == 4
    S = L.aes_sbox()
    assert S[:16] == FIPS197_FIRST16, [hex(v) for v in S[:16]]
    assert L.is_perm(S)
    assert L.differential_uniformity(S) == 4
    assert L.nonlinearity(S) == 112
    assert L.is_perm(PRESENT) and L.differential_uniformity(PRESENT) == 4
    assert L.is_perm(DIM6_APN_PERM) and L.is_apn(DIM6_APN_PERM)
    assert open_butterfly(2) == DIM6_APN_PERM
    r3 = B.search(3, 2, "L0", None, None, None)
    assert r3["complete"] and r3["solutions"] == 10752 and r3["nodes"] == 39377, r3
    r4 = B.search(4, 2, "L2+", None, None, None)
    assert r4["complete"] and r4["solutions"] == 0 and r4["nodes"] == 602777, r4
    r4l4 = B.search(4, 2, "L4", None, None, None)
    assert r4l4["complete"] and r4l4["solutions"] == 0 and r4l4["nodes"] == 15537, r4l4
    r4s = B.search(4, 4, "L2b", 1, None, None)
    assert r4s["solutions"] == 1
    print(f"apn-permutations: all sanity anchors pass ({time.time() - t0:.1f} s)")
    print(f"  AES DU=4 NL=112; dim-6 APN permutation OK; n=4 L2+ search: 0 solutions / "
          f"{r4['nodes']:,} nodes; DU<=4 first hit {r4s['first_solution']}")


if __name__ == "__main__":
    main()
