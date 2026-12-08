import SchneewolfMath.APN.Dim6Rows1
import SchneewolfMath.APN.Dim6Rows2

namespace SchneewolfMath.APN

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem dim6Table_perm : IsPermOn 6 (fun x => dim6Table.getD x 0) :=
  checkPermOn_sound 6 dim6Table (by decide +kernel)

theorem dim6Table_apn : IsAPN 6 (fun x => dim6Table.getD x 0) := by
  apply checkAPN_sound
  unfold checkAPN
  rw [show List.range (2 ^ 6) = [
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
    16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31,
    32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47,
    48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63] from by decide +kernel]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true, Bool.or_eq_true]
  simp [dim6Row1, dim6Row2, dim6Row3, dim6Row4, dim6Row5, dim6Row6,
    dim6Row7, dim6Row8, dim6Row9, dim6Row10, dim6Row11, dim6Row12,
    dim6Row13, dim6Row14, dim6Row15, dim6Row16, dim6Row17, dim6Row18,
    dim6Row19, dim6Row20, dim6Row21, dim6Row22, dim6Row23, dim6Row24,
    dim6Row25, dim6Row26, dim6Row27, dim6Row28, dim6Row29, dim6Row30,
    dim6Row31, dim6Row32, dim6Row33, dim6Row34, dim6Row35, dim6Row36,
    dim6Row37, dim6Row38, dim6Row39, dim6Row40, dim6Row41, dim6Row42,
    dim6Row43, dim6Row44, dim6Row45, dim6Row46, dim6Row47, dim6Row48,
    dim6Row49, dim6Row50, dim6Row51, dim6Row52, dim6Row53, dim6Row54,
    dim6Row55, dim6Row56, dim6Row57, dim6Row58, dim6Row59, dim6Row60,
    dim6Row61, dim6Row62, dim6Row63]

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
