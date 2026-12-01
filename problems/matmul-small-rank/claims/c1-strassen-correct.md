# C1: Strassen's scheme is correct over Int

- **Status:** `lean-verified`
- **Dependencies:** none.
- **Statement.** With M1..M7 and C11..C22 as in Strassen (1969) (see the docstring above `strassen` in `SchneewolfMath/MatMul.lean`), the formulas compute A·B for all 2×2 integer matrices A, B.
- **Lean:** `SchneewolfMath/MatMul.lean`
  ```lean
  theorem SchneewolfMath.MatMul.strassen_correct :
      ∀ A B : Matrix 2 2, runScheme strassen A B = matMul A B
  ```
  Proof: `checkBrent_sound strassen strassen_checkBrent`. Here `strassen_checkBrent : checkBrent strassen = true := by decide` (kernel evaluation, no `native_decide`). The general theorem is
  ```lean
  theorem SchneewolfMath.MatMul.checkBrent_sound (s : Scheme) (h : checkBrent s = true)
      (A : Matrix s.n s.m) (B : Matrix s.m s.p) : runScheme s A B = matMul A B
  ```
  with `Matrix r c := Fin r → Fin c → Int` and `matMul A B i j = finSum m (fun k => A i k * B k j)`.
- **Negative control:** `strassenBad_rejected : checkBrent strassenBad = false` (by `decide`). `strassenBad` is Strassen with W₁[0][0] flipped from +1 to −1. `strassenBad_wrong` shows its output differs from `matMul` at A = B = I. So the checker is not trivially true.
- **Evidence (2026-12-01):**
  - `./scripts/verify_lean.sh` → `OK: lake build passed with zero sorry/admit and no custom or non-standard axioms.`
  - `#print axioms`:
    ```
    'SchneewolfMath.MatMul.strassen_correct' depends on axioms: [propext, Quot.sound]
    'SchneewolfMath.MatMul.checkBrent_sound' depends on axioms: [propext, Quot.sound]
    'SchneewolfMath.MatMul.strassenBad_rejected' does not depend on any axioms
    ```
  - Cross-check: `scripts/strassen_check.py` reports 64/64 Brent equations, 2000/2000 random products, and 4 Brent failures for the corrupted scheme (0 mod 2).
- **Scope:** Int only. The proof uses only ring axioms of Int (`Int.mul_assoc`, `Int.mul_comm`, distributivity, and so on), so it would transfer to any commutative ring, but that generalisation is not formalized. The F₂ / mod-q version that *is* formalized is `checkBrentMod_sound` (divisibility of the entrywise error by q, for integer matrices).
