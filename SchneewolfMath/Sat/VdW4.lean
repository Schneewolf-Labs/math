import SchneewolfMath.Sat.VdW4Upper

namespace SchneewolfMath.Sat

/-- On {1,...,34}, the colors are 1010001110100100011101101000111011.
The cases below are the zero-based indices of its ones. -/
def coloring34 (i : Fin 34) : Bool :=
  match i.val with
  | 0 | 2 | 6 | 7 | 8 | 10 | 13 | 17 | 18 | 19 | 21 | 22 | 24 | 28 | 29 | 30 | 32 | 33 => true
  | _ => false

/-- Enumerate only start/step pairs, rather than all four-index tuples. -/
private theorem coloring34_no_step :
    ∀ a d : Fin 34, 0 < d.val → ∀ h : a.val + 3 * d.val < 34,
      ¬ (coloring34 a = coloring34 ⟨a.val + d.val, by omega⟩ ∧
        coloring34 ⟨a.val + d.val, by omega⟩ =
          coloring34 ⟨a.val + 2 * d.val, by omega⟩ ∧
        coloring34 ⟨a.val + 2 * d.val, by omega⟩ =
          coloring34 ⟨a.val + 3 * d.val, h⟩) := by
  decide +kernel

theorem vdw2_4_lower : ¬ HasMonoAP4 coloring34 := by
  rintro ⟨a, b, c, e, hab, hbc, hce, heq1, heq2, hcolor⟩
  let d : Fin 34 := ⟨b.val - a.val, by omega⟩
  have hd : 0 < d.val := by dsimp [d]; omega
  have hb : a.val + d.val = b.val := by dsimp [d]; omega
  have hc : a.val + 2 * d.val = c.val := by dsimp [d]; omega
  have he : a.val + 3 * d.val = e.val := by dsimp [d]; omega
  have hbound : a.val + 3 * d.val < 34 := by omega
  apply coloring34_no_step a d hd hbound
  simpa only [hb, hc, he] using hcolor

theorem forcesMonoAP4_mono {m n : Nat} (hmn : m ≤ n) :
    ForcesMonoAP4 m → ForcesMonoAP4 n := by
  intro h coloring
  let embed (i : Fin m) : Fin n := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hmn⟩
  obtain ⟨a, b, c, d, hab, hbc, hcd, heq1, heq2, hcolor⟩ :=
    h (fun i => coloring (embed i))
  exact ⟨embed a, embed b, embed c, embed d, hab, hbc, hcd, heq1, heq2, hcolor⟩

/-- The upper and lower bounds establish the least-number specification. -/
theorem vdw2_4_least : IsVdW24 35 := by
  refine ⟨vdw2_4_upper, ?_⟩
  intro m hm h
  exact vdw2_4_lower (forcesMonoAP4_mono (by omega : m ≤ 34) h coloring34)

theorem W2_4_spec : IsVdW24 W2_4 := by
  have hex : ∃ n, IsVdW24 n := ⟨35, vdw2_4_least⟩
  simpa only [W2_4, dif_pos hex] using Classical.choose_spec hex

theorem vdw2_4_ge : 35 ≤ W2_4 := by
  apply Classical.byContradiction
  intro h
  exact vdw2_4_least.2 W2_4 (by omega) W2_4_spec.1

/-- The elementary van der Waerden number: W(2,4) = 35. -/
theorem vdw2_4 : W2_4 = 35 := by
  have hle : W2_4 ≤ 35 := by
    apply Classical.byContradiction
    intro h
    exact W2_4_spec.2 35 (by omega) vdw2_4_upper
  exact Nat.le_antisymm hle vdw2_4_ge

end SchneewolfMath.Sat
