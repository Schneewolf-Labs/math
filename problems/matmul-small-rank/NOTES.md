# Lab Notebook: matrix multiplication, small ranks

## 2026-12-01: verifier + Strassen (Lean v4.19.0, no Mathlib)

### What was built
- `SchneewolfMath/MatMul.lean`:
  - schemes as `List Term`, where each term has `U V W : List (List Int)` (row-major);
  - matrices as `Fin r → Fin c → Int`;
  - `finSum` by structural recursion on `n` (`finSum (n+1) f = finSum n (f ∘ castSucc) + f (last n)`);
  - `checkBrent` is a 6-fold `allBelow` loop (structural recursion on a Nat bound) around `brentSum ts i k k' j i' j' == brentRhs …`, plus a shape check.
- Proof of `checkBrent_sound`:
  1. `runScheme_expand` (no hypothesis): C[i'][j'] = Σ_{i,k,k',j} A[i][k]·B[k'][j]·T(i,k,k',j,i',j'). This is the product of two double sums expanded into a quadruple sum (`prod_expand`), then the term sum is pushed inside four `finSum`s (`sumList_sum4`). The pointwise reshuffle W·((U·A)·(V·B)) = (A·B)·(U·V·W) is closed by `simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]`.
  2. `matMul_expand`: the same quadruple sum with T replaced by the Kronecker delta. It collapses with `finSum_ite_out` (pull an index-free `if` out of a sum) and `finSum_ite_eq` (delta collapse).
  3. Soundness: the checker gives T = δ pointwise, and the two expansions agree.
- `checkBrentMod_sound` reuses the same two expansions: error = Σ A·B·(T − δ), and q divides each term.
- The theorems use only `propext` and `Quot.sound` (not even `Classical.choice`).

### Surprises / pitfalls
- **The gate rejected compiler auxiliaries.** The first version used `deriving Repr` and `List.map` inside `runScheme`/`brentSum`. The compiler then generated `_spec` constants (e.g. `List.mapTR.loop._at…runScheme._spec_1`) that are `axiomInfo` in the environment, and `verify_lean.sh`'s kernel check flagged them as "custom axioms". They are not logical axioms, and no theorem depends on them. Fix: no `deriving`, and a hand-written structural `sumList l f` instead of `listSum (l.map f)`. **Generated scheme files should avoid `deriving` and `List.map` etc. at top level for the same reason.**
- **`decide` vs `decide +kernel`.** Plain `decide` first evaluates the instance in the elaborator (`whnf` with heartbeats). On Strassen² (⟨4,4,4⟩ rank 49, 4096 equations × 49 terms) it hit `maxHeartbeats 200000` after about 10 s. `decide +kernel` skips that and lets the kernel do it: 39 s with `List.map` and 27 s after the `sumList` refactor, with `#print axioms` → "does not depend on any axioms". ⟨2,2,2⟩ is instant either way.
- Strassen² was generated in a scratch file by Kronecker product (U[2a+b][2c+d] = U_s[a][c]·U_t[b][d], and likewise for V, W). It is not committed; it was a scaling test only.
- `Fin.castSucc_lt_last … |>.ne` fails without Mathlib (no `LT.lt.ne`); use `Fin.ne_of_lt`.

### Dead ends
- None so far. Generalising soundness from Int to a self-defined commutative-ring class was skipped (optional per the task). The proof only uses ring lemmas, so it should port mechanically. The cost is a cast Int → R for the coefficients.

## Current frontier / next
- C2: flip-graph search (Python, stdlib), emitting Lean files in the README format.
- Performance, if ⟨5,5,5⟩-sized certificates are wanted: `coeff` is O(index) list lookup. A flattened coefficient list, or precomputing per-term rows, could cut kernel time. Not needed yet.
