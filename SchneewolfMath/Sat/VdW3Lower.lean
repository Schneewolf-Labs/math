import SchneewolfMath.Sat.VdW3Defs

namespace SchneewolfMath.Sat

/-- The supplied coloring of {1,...,26}, with colors shifted from {1,2,3}
to `Fin 3`: 3,2,3,2,2,3,3,1,2,2,1,2,1,3,3,1,1,3,3,1,2,1,2,2,1,2.
The codomain itself certifies that every position has exactly one valid color. -/
def coloring26 (i : Fin 26) : Fin 3 :=
  match i.val with
  | 7 | 10 | 12 | 15 | 16 | 19 | 21 | 24 => 0
  | 1 | 3 | 4 | 8 | 9 | 11 | 20 | 22 | 23 | 25 => 1
  | _ => 2

private theorem coloring26_no_step :
    ∀ a d : Fin 26, 0 < d.val → ∀ h : a.val + 2 * d.val < 26,
      ¬ (coloring26 a = coloring26 ⟨a.val + d.val, by omega⟩ ∧
        coloring26 ⟨a.val + d.val, by omega⟩ = coloring26 ⟨a.val + 2 * d.val, h⟩) := by
  decide +kernel

theorem vdw3_3_lower : ¬ HasMonoAP3 coloring26 := by
  rintro ⟨a, b, c, hab, hbc, heq, hcolor⟩
  let d : Fin 26 := ⟨b.val - a.val, by omega⟩
  have hd : 0 < d.val := by dsimp [d]; omega
  have hb : a.val + d.val = b.val := by dsimp [d]; omega
  have hc : a.val + 2 * d.val = c.val := by dsimp [d]; omega
  have hbound : a.val + 2 * d.val < 26 := by omega
  apply coloring26_no_step a d hd hbound
  simpa only [hb, hc] using hcolor

theorem forcesMonoAP3_mono {m n : Nat} (hmn : m ≤ n) :
    ForcesMonoAP3 m → ForcesMonoAP3 n := by
  intro h coloring
  let embed (i : Fin m) : Fin n := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hmn⟩
  obtain ⟨a, b, c, hab, hbc, heq, hcolor⟩ := h (fun i => coloring (embed i))
  exact ⟨embed a, embed b, embed c, hab, hbc, heq, hcolor⟩

end SchneewolfMath.Sat
