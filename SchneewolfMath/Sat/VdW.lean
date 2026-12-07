import SchneewolfMath.Sat.VdWEncoding
import SchneewolfMath.Sat.Certificates.VdW9

namespace SchneewolfMath.Sat

/-- The external input is exactly the verified encoder's output. -/
theorem vdw9_cnf_eq : encodeVdW2_3 9 = vdw9Cnf := by decide +kernel

theorem vdw9_unsat : (encodeVdW2_3 9).Unsat := by
  rw [vdw9_cnf_eq]
  exact checkRup_sound vdw9Cnf vdw9Proof (by decide +kernel)

theorem vdw_2_3_upper : ForcesMonoAP 9 := encodeVdW2_3_sound 9 vdw9_unsat

/-- On {1,...,8}, the colors are 0,0,1,1,0,0,1,1. -/
def coloring8 (i : Fin 8) : Bool := decide (2 ≤ i.val % 4)

theorem vdw_2_3_lower : ¬ HasMonoAP coloring8 := by
  unfold HasMonoAP
  simp only [not_exists]
  decide +kernel

theorem forcesMonoAP_mono {m n : Nat} (hmn : m ≤ n) :
    ForcesMonoAP m → ForcesMonoAP n := by
  intro h coloring
  let embed (i : Fin m) : Fin n := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hmn⟩
  obtain ⟨a, b, c, hab, hbc, heq, hcolor⟩ := h (fun i => coloring (embed i))
  exact ⟨embed a, embed b, embed c, hab, hbc, heq, hcolor⟩

/-- The upper and lower bounds establish the least-number specification. -/
theorem vdw_2_3_least : IsVdW23 9 := by
  refine ⟨vdw_2_3_upper, ?_⟩
  intro m hm h
  exact vdw_2_3_lower (forcesMonoAP_mono (by omega : m ≤ 8) h coloring8)

/-- The elementary van der Waerden number: W(2,3) = 9. -/
theorem vdw_2_3 : W2_3 = 9 := by
  have hex : ∃ n, IsVdW23 n := ⟨9, vdw_2_3_least⟩
  have hw : IsVdW23 W2_3 := by
    simpa only [W2_3, dif_pos hex] using Classical.choose_spec hex
  have h9 := vdw_2_3_least
  have hge : 9 ≤ W2_3 := by
    apply Classical.byContradiction
    intro h
    exact h9.2 _ (by omega) hw.1
  have hle : W2_3 ≤ 9 := by
    apply Classical.byContradiction
    intro h
    exact hw.2 _ (by omega) h9.1
  omega

end SchneewolfMath.Sat
