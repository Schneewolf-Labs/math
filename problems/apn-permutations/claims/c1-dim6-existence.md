# C1 — An APN permutation of F_2^6 exists

- **Status:** `tested`
- **Dependencies:** none (apn_lib DDT/is_perm).
- **Statement:** the 64-entry table `DIM6_APN_PERM` in `scripts/verify.py` (input/output packed as x + 8y over F_8 = F_2[X]/(X^3+X+1)) is a bijection with DU = 2.
- **Evidence:** `python3 scripts/verify.py` asserts `is_perm` and `is_apn`, and that the table equals the open butterfly H_α with α = X.
- **Provenance caveat:** the construction follows Perrin–Udovenko–Biryukov (CRYPTO 2016, ePrint 2016/539), recalled from memory. The paper could not be fetched (HTTP 403), and no printed table was copied. The check certifies the APN-permutation property. The identification with Dillon's permutation (Browning et al. 2010) is not verified here; see README.
- **Lean plan:** literal table + `decide +kernel` on bijectivity and DU (64·64 DDT cells). Expected to be small.
