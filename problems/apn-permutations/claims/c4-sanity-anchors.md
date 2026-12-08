# C4 — Sanity anchors

- **Status:** `tested`
- **Statement / evidence** (`scripts/verify.py`, ~2.5 s, run in CI):
  - The polynomials used are irreducible: X^3+X+1, X^4+X+1, X^6+X+1, X^8+X^4+X^3+X+1.
  - x^3 over F_8 is an APN permutation.
  - x^3 over F_16 is APN and not a permutation.
  - x^14 (inversion) over F_16 is a permutation with DU = 4.
  - AES S-box: the inverse in F_256 mod X^8+X^4+X^3+X+1, then the FIPS-197 affine map with c = 0x63. Its first 16 entries are `63 7c 77 7b f2 6b 6f c5 30 01 67 2b fe d7 ab 76`. It is a permutation with DU = 4 and nonlinearity 112.
  - The PRESENT S-box `c56b90ad3ef84712` is a permutation with DU = 4.
  - Search regression checks: n=3 L0 gives 10,752 solutions in 39,377 nodes. n=4 L2+ gives 0 solutions in 602,777 nodes. n=4 DU ≤ 4 has a solution.
