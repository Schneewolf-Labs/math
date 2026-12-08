# C3 — Big APN problem (even n ≥ 8)

- **Status:** `open`. **This is NOT claimed** by this project.
- **Statement:** does an APN permutation of F_2^n exist for some even n ≥ 8? It has been open since the early 1990s.
- **Why exhaustive search is hopeless here:**
  - n = 8 has 256! ≈ 10^507 permutations.
  - Our normalizations (output affine, plus a few input-side choices) divide that by at most |AGL(8,2)|² ≈ 10^39.
  - Even the n = 4 tree without normalization already has 5.4·10^10 nodes. Pruning does not bridge a gap of hundreds of orders of magnitude.
  - Progress on this problem comes from structure: CCZ-classes, butterflies, quadratic/known-family classifications. It does not come from brute force.
