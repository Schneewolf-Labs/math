import SchneewolfMath.APN.Defs
import SchneewolfMath.APN.Transport

/-!
# Self-equivalences: BBL's n=7 class 16 (trusted statement-level definitions)

STATEMENT-LEVEL FILE: `bblN7C16` and `CommutesOn` are used in the headline
`no_apn_perm_dim7_bbl_class16` (`SchneewolfMath/APN/SelfEquivC16.lean`), so keep them short
and audit them by eye. The sanity theorems below pin `bblN7C16` down on `[0,128)`.
-/

namespace SchneewolfMath.APN

/-- BBL's n=7 class 16 (Beierle–Brinkmann–Leander, IEEE TIT 2021, Table 1, n=7 No. 16),
`A = I₂ ⊕ Comp(X⁵+1)`: bits 0,1 fixed; bits 2..6 cyclically shifted up.

BBL companion convention: ones on the subdiagonal, so `e_j ↦ e_{j+1}` (j = 2..5), and the last
column holds the coefficients of `X⁵+1` (constant term 1, others 0), so `e_6 ↦ e_2`.
Formula: bits 0,1 stay (`x % 4`); bits 2..5 (`(x/4) % 16`) move to bits 3..6 (`* 8`);
bit 6 (`(x/64) % 2`) moves to bit 2 (`* 4`). `bblN7C16_columns` checks the seven column images
`e0↦1, e1↦2, e2↦8, e3↦16, e4↦32, e5↦64, e6↦4`, which are exactly the convention above:
`e_j = 2^j`, and `e_{j+1} = 2^{j+1}` for j = 2..5, `e_6 = 64 ↦ e_2 = 4`. -/
def bblN7C16 (x : Nat) : Nat :=
  x % 4 + (x / 4 % 16) * 8 + (x / 64 % 2) * 4

/-- `F` commutes with `A` on `[0, 2^n)`. -/
def CommutesOn (n : Nat) (F A : Nat → Nat) : Prop :=
  ∀ x, x < 2 ^ n → F (A x) = A (F x)

/-- `k`-fold iterate of `bblN7C16` (structural recursion). -/
def bblN7C16Iter : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => bblN7C16 (bblN7C16Iter k x)

/-! ## Sanity theorems (kernel `decide`) -/

theorem bblN7C16_columns :
    bblN7C16 1 = 1 ∧ bblN7C16 2 = 2 ∧ bblN7C16 4 = 8 ∧ bblN7C16 8 = 16 ∧
    bblN7C16 16 = 32 ∧ bblN7C16 32 = 64 ∧ bblN7C16 64 = 4 := by decide

theorem bblN7C16_isHom : IsHomOn 7 bblN7C16 := by
  have h : ∀ x, x < 2 ^ 7 → ∀ y, y < 2 ^ 7 →
      bblN7C16 (x ^^^ y) = bblN7C16 x ^^^ bblN7C16 y := by decide +kernel
  exact fun x y hx hy => h x hx y hy

theorem bblN7C16_lt : ∀ x, x < 2 ^ 7 → bblN7C16 x < 2 ^ 7 := by decide +kernel

theorem bblN7C16_isPerm : IsPermOn 7 bblN7C16 := by
  have h : ∀ x, x < 2 ^ 7 → ∀ y, y < 2 ^ 7 → bblN7C16 x = bblN7C16 y → x = y := by
    decide +kernel
  exact ⟨bblN7C16_lt, fun x y hx hy => h x hx y hy⟩

theorem bblN7C16_pow5 : ∀ x, x < 2 ^ 7 → bblN7C16Iter 5 x = x := by
  decide +kernel

theorem bblN7C16_ne_id : ∃ x, x < 2 ^ 7 ∧ bblN7C16 x ≠ x := ⟨4, by decide, by decide⟩

theorem bblN7C16_fixed_points :
    ((List.range (2 ^ 7)).filter (fun x => bblN7C16 x == x)).length = 8 := by
  decide +kernel

end SchneewolfMath.APN
