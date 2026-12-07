import SchneewolfMath.Sat.SchurEncoding

namespace SchneewolfMath.Sat

/-- A four-coloring of 1..44; branches are zero-based positions, and the
codomain certifies exactly one of four colors at every position. -/
def schurColoring44 (i : Fin 44) : Fin 4 :=
  match i.val with
  | 0 | 2 | 8 | 13 | 18 | 23 | 25 | 31 | 33 | 35 | 41 | 43 => 0
  | 6 | 9 | 10 | 11 | 15 | 28 | 29 | 32 | 34 | 37 => 1
  | 1 | 4 | 7 | 16 | 17 | 20 | 26 | 27 | 30 | 36 | 39 | 42 => 2
  | _ => 3

private theorem schurColoring44_no_sum :
    ∀ a b : Fin 44, ∀ h : a.val + b.val + 1 < 44,
      ¬ (schurColoring44 a = schurColoring44 b ∧
        schurColoring44 b = schurColoring44 ⟨a.val + b.val + 1, h⟩) := by
  decide +kernel

/-- Direct arithmetic witness, independent of the external solver/model. -/
theorem schur4_lower : ¬ HasMonoSchur schurColoring44 := by
  rintro ⟨a, b, c, hsum, hcolor⟩
  have hc : a.val + b.val + 1 = c.val := by omega
  apply schurColoring44_no_sum a b (by omega)
  simpa only [hc] using hcolor

theorem schur44_model : satisfies (extendSchurColoring schurColoring44) (encodeSchur 44) :=
  encodeSchur_model schurColoring44 schur4_lower

theorem schur44_not_forcing : ¬ ForcesMonoSchur 44 := by
  intro h
  exact schur4_lower (h schurColoring44)

end SchneewolfMath.Sat
