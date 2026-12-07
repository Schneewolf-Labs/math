import SchneewolfMath.Sat.VdW3Upper
import SchneewolfMath.Sat.VdW3Lower

namespace SchneewolfMath.Sat

theorem vdw3_3_least : IsVdW33 27 := by
  refine ⟨vdw3_3_upper, ?_⟩
  intro m hm h
  exact vdw3_3_lower (forcesMonoAP3_mono (by omega : m ≤ 26) h coloring26)

theorem W3_3_spec : IsVdW33 W3_3 := by
  have hex : ∃ n, IsVdW33 n := ⟨27, vdw3_3_least⟩
  simpa only [W3_3, dif_pos hex] using Classical.choose_spec hex

theorem vdw3_3_ge : 27 ≤ W3_3 := by
  apply Classical.byContradiction
  intro h
  exact vdw3_3_least.2 W3_3 (by omega) W3_3_spec.1

/-- The three-color van der Waerden number W(3,3) = 27, kernel-only. -/
theorem vdw3_3 : W3_3 = 27 := by
  have hle : W3_3 ≤ 27 := by
    apply Classical.byContradiction
    intro h
    exact W3_3_spec.2 27 (by omega) vdw3_3_upper
  exact Nat.le_antisymm hle vdw3_3_ge

end SchneewolfMath.Sat
