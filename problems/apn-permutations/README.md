# Problem: APN permutations (the "Big APN problem")

- **Status (2026-12-08):** C1 (dim-6 existence) and C2 (dim-4 nonexistence) are **`lean-verified`**, kernel-only, no Mathlib. C4 is `tested`. C3 (Big APN, n ≥ 8) is `open` and **not claimed**. We have not proved anything new about n ≥ 8.
- **Lean modules:** [`SchneewolfMath/APN/`](../../SchneewolfMath/APN/).
  - Headlines: `no_apn_perm_dim4 : ¬ ∃ F, IsPermOn 4 F ∧ IsAPN 4 F` and `apn_perm_dim6 : ∃ F, IsPermOn 6 F ∧ IsAPN 6 F`.
  - Trusted definitions: [`Defs.lean`](../../SchneewolfMath/APN/Defs.lean). `IsAPN` is stated pair-wise: equal derivatives force `y ∈ {x, x⊕a}`, which is equivalent to DU ≤ 2.
  - Both headline results are **known mathematics**. The contribution is the machine-checked proofs, plus reusable transport lemmas for every n (APN and bijectivity are preserved by output translation and by additive bijections on either side).
- **Phase 0 result (2026-12-08):** n = 4 nonexistence re-checked by two routes, with 0 solutions at every normalization level L0–L4. With the strongest level (L4: output affine + input linear normalization), backtracking needs **15,537 nodes**, and the SAT certificate is **1.98 MB of RUP-only LRAT (0 RAT)**. That is about 2.4× the W(3,3) certificate already kernel-checked in this repo, so a kernel proof looks feasible. Recommended route: SAT at L4.
- **Goal:** a **kernel-only** Lean proof of (i) no APN permutation of F_2^4 exists and (ii) an explicit APN permutation of F_2^6 exists. Phase 0 measures whether (i) is feasible and by which route; see [NOTES.md](NOTES.md#kernel-cost-estimate).

## The problem in plain words

Write vectors of F_2^n as integers 0 … 2^n − 1, with addition = XOR. For a map F : F_2^n → F_2^n and an input difference a ≠ 0, count how many x give each output difference b:

DDT[a][b] = #{x : F(x ⊕ a) ⊕ F(x) = b}.

The **differential uniformity** DU(F) = max over a ≠ 0 and b of DDT[a][b] (Nyberg, EUROCRYPT '93). It is always even and at least 2, because x and x ⊕ a give the same difference. F is **APN** (almost perfect nonlinear) if DU(F) = 2: every pair of inputs at distance a has its own output difference.

**Tiny example.** Over F_8 = F_2[X]/(X^3+X+1), the map x ↦ x^3 is the table `0 1 3 4 5 6 7 2` (`apn_lib.power_map(3, 3)`). It is a permutation with DU = 2, so APN permutations exist for n = 3. Over F_16 = F_2[X]/(X^4+X+1), x^3 is still APN, but it is not a permutation: 1, 6 and 7 all map to 1.

**Big APN problem** (open since the early 1990s): does an APN *permutation* of F_2^n exist for some even n ≥ 8?
- n = 2, 4: none. For n = 4, Hou (2006) proved this with computer assistance. The first theoretical proof is Calderini–Sala–Villa, *Finite Fields Appl.* 46 (2017).
- n = 6: yes. Browning–Dillon–McQuistan–Wolfe (2010) found one, up to CCZ-equivalence the only one known.
- n ≥ 8 even: open.

## Claim Family Summary

| ID | Statement | Status | Artifact |
|----|-----------|--------|----------|
| C1 | An explicit 64-entry table is an APN permutation of F_2^6 | `lean-verified` | [`claims/c1-dim6-existence.md`](claims/c1-dim6-existence.md) |
| C2 | No permutation of F_2^4 has DU = 2 | `lean-verified` | [`claims/c2-dim4-nonexistence.md`](claims/c2-dim4-nonexistence.md) |
| C3 | Big APN problem, even n ≥ 8 | `open` (NOT claimed) | [`claims/c3-big-apn.md`](claims/c3-big-apn.md) |
| C4 | Sanity anchors (x^3, inversion, AES, PRESENT) | `tested` | [`claims/c4-sanity-anchors.md`](claims/c4-sanity-anchors.md) |
| C5 | Orbit-pair capacity lemma; BBL n=7 class 16 impossible (new to our knowledge) | `informal` | [`claims/c5-orbit-pair-capacity.md`](claims/c5-orbit-pair-capacity.md) |

## How to run

```bash
python3 problems/apn-permutations/scripts/verify.py            # all anchors, ~2.5 s (CI)
python3 problems/apn-permutations/scripts/dim4_backtrack.py --level L2+   # Route B reference, ~2 s
cc -O2 -o /tmp/apn_bt problems/apn-permutations/scripts/dim4_backtrack.c
/tmp/apn_bt 2 L1                                                # Route B L1, ~330 s
python3 problems/apn-permutations/scripts/dim4_backtrack.py --level L4    # Route B L4, 15,537 nodes, <0.1 s
python3 problems/apn-permutations/scripts/dim4_sat.py --level L4 --out /tmp/apn_sat   # Route S, ~0.1 s, 1.98 MB LRAT
```

## Dimension-6 table: source and provenance (read this)

`DIM6_APN_PERM` in `scripts/verify.py` is the open-butterfly map H_α with α = X, over F_8 = F_2[X]/(X^3+X+1):
R_k(t) = (t + αk)^3 + k^3, and H(x, y) = (R_z(y), z) with z = R_y^{-1}(x). Input and output pairs are packed as x + 8y.
The butterfly structure comes from Perrin–Udovenko–Biryukov, "Cryptanalysis of a Theorem: Decomposing the Only Known Solution to the Big APN Problem", CRYPTO 2016, LNCS 9815, pp. 93–122; ePrint https://eprint.iacr.org/2016/539. They show that Dillon's permutation is affine-equivalent to an open butterfly.

**Honest caveat.** We could **not** fetch the paper: eprint.iacr.org returned HTTP 403. We also found no verbatim 64-integer table in sboxU's sources, which store the 6-bit APN functions in a binary `apn6.db`. So:
- the table was **not copied from a printed source**;
- the butterfly formula above was written from memory of the paper, then checked by computation for all α ∈ F_8. Only α ∈ {X, X^2, X^2+X} (the nonzero trace-0 elements) give DU = 2;
- we have **not** checked our α / packing conventions against the paper's text.

As the brief notes, this does not affect correctness. `verify.py` asserts that the table is a permutation with DU = 2, and that check is the certificate. Only the attribution "this is Dillon's permutation, up to affine equivalence" is unverified here. Before C1 is cited as "the Dillon permutation", someone should compare it against a printed table, or check the equivalence computationally against sboxU's `apn6.db`.

## Prior work (dated 2026-12-08)

- Nyberg, "Differentially uniform mappings for cryptography", EUROCRYPT '93: defines DU.
- Hou, "Affinity of permutations of F_2^n", Discrete Appl. Math. 154 (2006): n = 4 has no APN permutation (computer-assisted).
- Calderini, Sala, Villa, "A note on APN permutations in even dimension", Finite Fields Appl. 46 (2017): first theoretical proof for n = 4.
- Browning, Dillon, McQuistan, Wolfe, "An APN permutation in dimension six", Contemp. Math. 518 (2010).
- Perrin, Udovenko, Biryukov, CRYPTO 2016 / ePrint 2016/539: butterfly decomposition.
- **Formal work (searched by Vera, 2026-12-08, SearxNG web search):**
  - Search terms: APN formalization in Lean, Coq, or Isabelle; "differential uniformity" with "proof assistant"; nonexistence of APN in dimension 4 by SAT or exhaustive search.
  - Results: **no proof-assistant formalization of APN existence or nonexistence results turned up.** This is a "not found in our search" statement, not a proof of absence. Repeat a focused search (Mathlib, Archive of Formal Proofs, Rocq) before any public "first" claim.
  - The search did turn up the boolean.wiki.uib.no "APN Permutations" page, Calderini–Sala–Villa (FFA 46, 2017: "first theoretical proof of the non-existence of APN permutations in dimension 4"), and Perrin–Udovenko–Biryukov (ePrint 2016/539).
  - The n=4 nonexistence result is **known** (Hou 2006, computer-assisted; Calderini–Sala–Villa 2017, theoretical). Our contribution would be a kernel-checked proof, not new mathematics.
