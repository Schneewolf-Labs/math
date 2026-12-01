# Problem: Matrix multiplication with few multiplications (tensor rank of small formats)

- **Status:**
  - C1 `lean-verified`: Strassen's scheme is correct over Int.
  - C2 `tested`: the flip-graph search reproduces ⟨2,2,2⟩ = 7, ⟨2,2,3⟩ = 11, ⟨2,3,3⟩ = 15, ⟨3,3,3⟩ = 23, ⟨2,3,4⟩ = 20, ⟨3,3,4⟩ = 29, and ⟨4,4,4⟩ = 47 over F₂. These are known ranks, not new records.
  - C3 `lean-verified`: eight found schemes are kernel-checked (C3.1–C3.8). Six are over Int and two are over F₂ only (⟨3,3,3⟩ r23 and ⟨4,4,4⟩ r47).
  - C4 `tested`: record-minus-one flip-graph walks over F₂ from the catalogue records for ⟨2,5,5⟩, ⟨3,4,5⟩, ⟨3,5,5⟩, ⟨4,4,5⟩, ⟨4,5,5⟩, ⟨5,5,5⟩ found no improvement (24 runs, ~5×10¹¹ flips). A negative search result only, not evidence that the records are optimal.
- **Lean module:** `SchneewolfMath/MatMul.lean` (namespace `SchneewolfMath.MatMul`); generated schemes in `SchneewolfMath/MatMulSchemes/` (namespace `SchneewolfMath.MatMulSchemes`)
- **Origin / References:**
  - V. Strassen, "Gaussian elimination is not optimal", *Numer. Math.* 13 (1969), 354–356. ⟨2,2,2⟩ ≤ 7.
  - S. Winograd, "On multiplication of 2×2 matrices", *Linear Algebra Appl.* 4 (1971), 381–388; J. E. Hopcroft, L. R. Kerr, "On minimizing the number of multiplications necessary for matrix multiplication", *SIAM J. Appl. Math.* 20 (1971), 30–36. Together these show 7 is optimal for ⟨2,2,2⟩.
  - J. D. Laderman, "A noncommutative algorithm for multiplying 3×3 matrices using 23 multiplications", *Bull. AMS* 82 (1976), 126–128. ⟨3,3,3⟩ ≤ 23.
  - M. Bläser, "On the complexity of the multiplication of matrices of small formats", *J. Complexity* 19 (2003), 43–60. Rank of ⟨3,3,3⟩ ≥ 19 over any field.
  - A. Fawzi et al. (DeepMind), "Discovering faster matrix multiplication algorithms with reinforcement learning", *Nature* 610 (2022), 47–53 (AlphaTensor). ⟨4,4,4⟩ ≤ 47 over F₂.
  - Google DeepMind, AlphaEvolve (May 2025). ⟨4,4,4⟩ ≤ 48 over ℂ (complex coefficients). J.-G. Dumas, C. Pernet, A. Sedoglavic, arXiv:2506.13242 (2025), give a 48-multiplication scheme with rational coefficients (needs 1/2).
  - Catalogue of known schemes: <https://fmm.univ-lille.fr/> (4×4×4 page: <https://fmm.univ-lille.fr/4x4x4.html>).
  - M. Kauers, J. Moosbauer, "Flip graphs for matrix multiplication", arXiv:2212.01175 (2022) [KM]. Flips (Def. 4), reductions (Def. 2, Prop. 3), random walk (Alg. 1), pool search (Alg. 2) and Hensel lifting (Sec. 5). Read on 2026-12-01.
  - Y. Arai, Y. Ichikawa, K. Hukushima, "Adaptive flip graph algorithm for matrix multiplication", arXiv:2312.16960 (2024) [AIH]. Source of the plus transition (Def. 4.1, Alg. 3). Read on 2026-12-01.

  I checked the AlphaEvolve, Dumas–Pernet–Sedoglavic and Bläser facts with a web search on 2026-12-01. The other bibliographic details are recalled and were not re-checked against the papers. Several 2026 arXiv preprints claim higher lower bounds for ⟨3,3,3⟩ in restricted settings (over F₂, or with integer coefficients), e.g. arXiv:2603.07280, 2609.18722, 2610.01639. I have **not** read or checked them.

## Informal statement

Multiplying an n×m matrix by an m×p one the naive way takes nmp scalar multiplications. A **bilinear scheme** of format ⟨n,m,p⟩ and rank r uses only r. Each multiplication is a product of one linear form in the entries of A and one linear form in the entries of B, and every entry of C is a linear combination of these r products. The smallest such r is the **tensor rank** R(⟨n,m,p⟩) of the matrix-multiplication tensor. It can depend on the coefficient ring.

Applied recursively to blocks, a rank-r scheme for ⟨n,n,n⟩ gives an O(N^{log_n r}) algorithm for N×N matrices. Strassen's r = 7 for n = 2 gives N^{2.807}.

| Format | Best known upper bound | Lower bound | Notes |
|--------|------------------------|-------------|-------|
| ⟨2,2,2⟩ | 7 (Strassen 1969) | 7 (Winograd 1971; Hopcroft–Kerr 1971) | settled |
| ⟨3,3,3⟩ | 23 (Laderman 1976) | 19 (Bläser 2003) | open gap 19..23 |
| ⟨4,4,4⟩ | 49 = 7² via Strassen applied twice; 48 in char 0 (AlphaEvolve 2025 over ℂ; rational: Dumas–Pernet–Sedoglavic 2025); 47 over F₂ (AlphaTensor 2022) | not recorded here | 47 over F₂ reproduced here (C2, C3.8) |

**The question for this lab:** reproduce the known small-format ranks with our own search and verify every scheme found in Lean. Possibly improve a record later, but that is not a claim.

## How this lab verifies a scheme

A scheme is correct for *all* matrices iff a finite set of polynomial identities in its coefficients holds: the **Brent equations** (below). `SchneewolfMath/MatMul.lean` contains:

1. **`checkBrent : Scheme → Bool`**, written with structural recursion only, so the Lean *kernel* can evaluate it: `theorem foo_ok : checkBrent foo = true := by decide`. No `native_decide`, and so no trust in compiled code.
2. **`checkBrent_sound`**, proved once for every scheme:
   ```lean
   theorem checkBrent_sound (s : Scheme) (h : checkBrent s = true)
       (A : Matrix s.n s.m) (B : Matrix s.m s.p) :
       runScheme s A B = matMul A B
   ```
   Here `Matrix r c := Fin r → Fin c → Int`, `matMul A B i j = Σ_k A i k * B k j` (naive), and `runScheme` computes the r products M_t and the combinations Σ_t W_t[i][j]·M_t literally.
3. **Instance:** `strassen_correct : ∀ A B : Matrix 2 2, runScheme strassen A B = matMul A B`, obtained as `checkBrent_sound strassen (by decide)`.
4. **Negative control:** `strassenBad_rejected : checkBrent strassenBad = false` (one sign flipped), plus `strassenBad_wrong`, which shows the corrupted scheme really gives a wrong product on A = B = I.
5. **Mod q / F₂:** `checkBrentMod q` checks the Brent equations modulo `q`. `checkBrentMod_sound` gives `q ∣ runScheme s A B i j - matMul A B i j` for all integer A, B. With q = 2 this is the tool for F₂ schemes such as AlphaTensor's 47. As a demonstration, `strassenBad` passes `checkBrentMod 2` (a sign flip is invisible mod 2) but fails `checkBrent`.

**Cost.** For ⟨2,2,2⟩, plain `decide` is instant. For larger formats, use **`decide +kernel`**: the elaborator's pre-evaluation in `decide` runs into the heartbeat limit, while the kernel itself is fine. Strassen² (⟨4,4,4⟩, rank 49, 4096 equations) takes about 27–39 s with `decide +kernel`, and the result depends on no axioms. See `NOTES.md`.

### Index convention (Brent equations)

With M_t = (Σ_{i,k} U_t[i][k]·A[i][k]) · (Σ_{k,j} V_t[k][j]·B[k][j]) and C[i][j] = Σ_t W_t[i][j]·M_t, the scheme is correct iff for all i, i' < n; k, k' < m; j, j' < p:

    Σ_t U_t[i][k] · V_t[k'][j] · W_t[i'][j'] = [k = k' ∧ i = i' ∧ j = j']

`W_t` is indexed like `C` (row i, column j). It is **not** transposed as in the cyclic-symmetric convention ⟨A,B,Cᵀ⟩ used in some papers and in the fmm.univ-lille.fr files. To import schemes from such sources, transpose W.

## Lean scheme format (for generated files)

A later search tool will emit Lean files in exactly this format. Coefficients are `Int` literals. Matrices are row-major `List (List Int)`. Every matrix must have the exact declared shape, because `checkBrent` also checks shapes and rejects ragged or oversized input. (Soundness does not depend on the shape check: missing entries read as 0.)

```lean
import SchneewolfMath.MatMul
open SchneewolfMath.MatMul

/-- <format, rank, provenance: tool + seed/commit, date> -/
def myScheme : Scheme where
  n := 2          -- rows of A and C
  m := 2          -- cols of A = rows of B
  p := 2          -- cols of B and C
  terms := [
    -- one entry per multiplication M_t; rank = terms.length
    { U := [[1, 0], [0, 1]],   -- n × m: M_t's left factor is Σ U[i][k] * A[i][k]
      V := [[1, 0], [0, 1]],   -- m × p: M_t's right factor is Σ V[k][j] * B[k][j]
      W := [[1, 0], [0, 1]] }, -- n × p: C[i][j] += W[i][j] * M_t
    -- ...
  ]

theorem myScheme_rank : myScheme.terms.length = 7 := rfl
theorem myScheme_ok : checkBrent myScheme = true := by decide +kernel
theorem myScheme_correct : ∀ (A : Matrix 2 2) (B : Matrix 2 2),
    runScheme myScheme A B = matMul A B :=
  checkBrent_sound myScheme myScheme_ok
```

For an F₂ scheme, use `checkBrentMod 2 myScheme = true` and `checkBrentMod_sound 2`, and write coefficients as 0/1.

The ready-made instance is `SchneewolfMath.MatMul.strassen` in `SchneewolfMath/MatMul.lean`.

## How to run

```bash
./scripts/verify_lean.sh                                     # builds and kernel-checks MatMul.lean
python3 problems/matmul-small-rank/scripts/strassen_check.py # <1 s, stdlib only
```

Flip-graph search (Python 3 stdlib only; see `NOTES.md` for parameters and success rates):

```bash
S=problems/matmul-small-rank/scripts
python3 $S/flipgraph.py --selftest                       # CI, <1 s: <2,2,2> 8 -> 7, invariant checks
python3 $S/flipgraph.py --format 3 3 3 --target 23 --seed 3 --max-steps 10000000 --out x.json
python3 $S/lift.py x.json --out x_int.json               # F2 -> Z, same support (exit 2 if it fails)
python3 $S/to_lean.py x_int.json                         # -> SchneewolfMath/MatMulSchemes/<Module>.lean
$S/reproduce.sh                                          # regenerate all committed runs + Lean files (~18 s)
$S/batch.sh 3 3 3 23 0 48 300 4 OUTDIR                   # seed survey (run detached)
```

- **Search.** `flipgraph.py` works over F₂ with bitmask factors. It uses [KM] flips and reductions with Alg. 1/Alg. 2, and `--plus-after L` turns on [AIH] plus transitions. A tensor invariant (the Brent equations mod 2) is checked every `--check-every` flips, at each new level and at the end. An independent list-based checker then re-checks the final scheme.
- **Native engines (portfolio).** On this branch `engine/fg.c` is the **hybrid** engine (Codex base plus restarts, validated `--init`, dead-end recovery and `combine.py`). Use it for dimension-5 formats. The previous "Claude" engine (main@2260d72) found the ⟨4,4,4⟩ rank-47 F₂ scheme and remains the one to use for ⟨4,4,4⟩: the hybrid did not reach 47 there (0/4). See `engine/README.md` for how to get each one and `NOTES.md` for the measurements.
- **Lifting.** `lift.py` does Hensel lifting ([KM] Sec. 5) restricted to the support, to mod 2^32, followed by symmetric-residue or rational reconstruction. If that does not give an exact scheme, it falls back to a ±1 sign search over the solution space of the Z₄ step. Failure is reported (exit 2, with a `*.failed.json` receipt).
- **Export.** `to_lean.py` writes the format below, re-checks the scheme in Python first, and adds the import to `SchneewolfMath.lean`.

`strassen_check.py` prints Strassen's scheme in the same U/V/W layout. It then checks the 64 Brent equations with the same index convention as Lean, runs 2000 random integer products (seed 20261201), and checks that the corrupted scheme fails over Z but passes mod 2. It exits nonzero on failure.

## Claim family summary

| ID | Statement | Status | Artifact |
|----|-----------|--------|----------|
| C1 | Strassen's 7-multiplication scheme computes the 2×2 integer matrix product for all inputs | `lean-verified` (`SchneewolfMath.MatMul.strassen_correct`) | `claims/c1-strassen-correct.md` |
| C2 | The flip-graph search reproduces the known ranks ⟨2,2,2⟩ = 7, ⟨2,2,3⟩ = 11, ⟨2,3,3⟩ = 15, ⟨3,3,3⟩ = 23, ⟨2,3,4⟩ = 20, ⟨3,3,4⟩ = 29, and ⟨4,4,4⟩ = 47 over F₂ (does not lift to Z) | `tested` for those seven ranks | `claims/c2-flip-graph-search.md` |
| C3.1–C3.8 | The found schemes are correct: ⟨2,2,2⟩ r7, ⟨2,2,3⟩ r11, ⟨2,3,3⟩ r15, ⟨3,3,3⟩ r23, ⟨2,3,4⟩ r20 and ⟨3,3,4⟩ r29 over Int, plus ⟨3,3,3⟩ r23 and ⟨4,4,4⟩ r47 over F₂ only (`SchneewolfMath.MatMulSchemes.scheme_*_correct`) | `lean-verified` | `claims/c3-found-schemes-lean-verified.md` |
| C4 | Record-minus-one flip-graph walks from the catalogue records for ⟨2,5,5⟩, ⟨3,4,5⟩, ⟨3,5,5⟩, ⟨4,4,5⟩, ⟨4,5,5⟩, ⟨5,5,5⟩ found no improvement (24 runs, ~5×10¹¹ flips total; F₂, 1800 s each) | `tested` (negative result at this budget; not an optimality claim) | `claims/c4-record-minus-one-no-improvement.md` |
