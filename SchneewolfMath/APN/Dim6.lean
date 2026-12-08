import SchneewolfMath.APN.Checker

namespace SchneewolfMath.APN

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The phase-0 open-butterfly table, in the encoding `x + 8*y`. -/
def dim6Table : List Nat := [
  0, 10, 60, 22, 27, 33, 47, 53, 30, 21, 1, 46, 48, 13, 38, 63,
  49, 25, 42, 36, 20, 9, 3, 56, 45, 17, 26, 4, 50, 61, 8, 37,
  59, 5, 40, 51, 19, 31, 14, 39, 34, 58, 18, 43, 52, 24, 11, 6,
  12, 16, 28, 35, 44, 7, 54, 62, 23, 57, 41, 32, 2, 29, 55, 15]

theorem dim6Table_perm : IsPermOn 6 (fun x => dim6Table.getD x 0) :=
  checkPermOn_sound 6 dim6Table (by decide +kernel)

theorem dim6Table_apn : IsAPN 6 (fun x => dim6Table.getD x 0) :=
  checkAPN_sound 6 dim6Table (by decide +kernel)

theorem apn_perm_dim6 : ∃ F : Nat → Nat, IsPermOn 6 F ∧ IsAPN 6 F :=
  ⟨_, dim6Table_perm, dim6Table_apn⟩

/-- Cubing in F₂[X]/(X³+X+1), computed in phase 0. -/
def cube3Table : List Nat := [0, 1, 3, 4, 5, 6, 7, 2]

theorem cube3_perm_apn :
    IsPermOn 3 (fun x => cube3Table.getD x 0) ∧
    IsAPN 3 (fun x => cube3Table.getD x 0) :=
  ⟨checkPermOn_sound 3 cube3Table (by decide +kernel),
   checkAPN_sound 3 cube3Table (by decide +kernel)⟩

def presentTable : List Nat := [12, 5, 6, 11, 9, 0, 10, 13, 3, 14, 15, 8, 4, 7, 1, 2]

theorem present_perm : IsPermOn 4 (fun x => presentTable.getD x 0) :=
  checkPermOn_sound 4 presentTable (by decide +kernel)

/-- Difference 1 has the same derivative at inputs 0 and 4. -/
theorem present_not_apn : ¬ IsAPN 4 (fun x => presentTable.getD x 0) := by
  intro h
  have bad := h 1 0 4 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have impossible : ¬ (4 = 0 ∨ 4 = 0 ^^^ 1) := by decide +kernel
  exact impossible bad

end SchneewolfMath.APN
