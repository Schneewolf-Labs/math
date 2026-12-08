# C1 — An APN permutation of F_2^6 exists

- **Status:** `lean-verified` (2026-12-08). Theorem `SchneewolfMath.APN.apn_perm_dim6 : ∃ F : Nat → Nat, IsPermOn 6 F ∧ IsAPN 6 F` in `SchneewolfMath/APN/Dim6.lean`. Axioms `[propext, Quot.sound]`; kernel-only (sound bounded checkers + `decide +kernel`). Vacuity guards: `cube3_perm_apn` (x³ over F_8 is an APN perm) and `present_not_apn` (PRESENT S-box, DU = 4, rejected).
- **Dependencies:** none (apn_lib DDT/is_perm).
- **Statement:** the 64-entry table `DIM6_APN_PERM` in `scripts/verify.py` (input/output packed as x + 8y over F_8 = F_2[X]/(X^3+X+1)) is a bijection with DU = 2.
- **Evidence:** `python3 scripts/verify.py` asserts `is_perm` and `is_apn`, and that the table equals the open butterfly H_α with α = X.
- **Provenance caveat:** the construction follows Perrin–Udovenko–Biryukov (CRYPTO 2016, ePrint 2016/539), recalled from memory. The paper could not be fetched (HTTP 403), and no printed table was copied. The check certifies the APN-permutation property. The identification with Dillon's permutation (Browning et al. 2010) is not verified here; see README.
- **Lean:** done as planned: literal table, sound `checkPermOn`/`checkAPN`, `decide +kernel`.
