import SchneewolfMath.APN.SelfEquivC16

/-!
# No APN permutation of 𝔽₂⁸ commutes with BBL's n=8 class 30

**Already known:** Baudrin et al. 2025 (ePrint 2024/1678, Remark 1) exclude this class. This file
only gives a kernel-checked proof by the same orbit-pair capacity argument as
`no_apn_perm_dim7_bbl_class16` (claim C5). `A` is an involution, so every within-orbit pair is
`{x, A x}`. Row `a = 12` holds 16 such pairs, while `W \ {0}` (`W = Im(I+A)`) has 7 elements.
-/

namespace SchneewolfMath.APN

/-- The sixteen pairs `{x, A x}` with difference `12`. -/
def c30Xs : List Nat :=
  [4, 5, 6, 7, 52, 53, 54, 55, 196, 197, 198, 199, 244, 245, 246, 247]

/-- `W \ {0}` where `W = Im(I + A)`. -/
def c30W : List Nat := [12, 48, 60, 192, 204, 240, 252]

theorem c30Xs_spec : ∀ x, x ∈ c30Xs → x < 2 ^ 8 ∧ bblN8C30 x = x ^^^ 12 := by decide +kernel

theorem c30_diff_mem : ∀ v, v < 2 ^ 8 → v ^^^ bblN8C30 v = 0 ∨ v ^^^ bblN8C30 v ∈ c30W := by
  decide +kernel

theorem c30Xs_sep : c30Xs.Pairwise (fun x y => ¬ (y = x ∨ y = x ^^^ 12)) := by decide +kernel

theorem c30_lengths : c30Xs.length = 16 ∧ c30W.length = 7 := by decide

/-- **No APN permutation of `𝔽₂⁸` commutes with BBL's n=8 class-30 matrix**
`A = I₂ ⊕ Comp(X²+1)³` (BBL 2021, Table 1, n=8 No. 30). **Already known** (Baudrin et al. 2025,
ePrint 2024/1678, Remark 1); this is a kernel-checked re-proof via the orbit-pair capacity
argument (claim C5). -/
theorem no_apn_perm_dim8_bbl_class30 :
    ¬ ∃ F : Nat → Nat, IsPermOn 8 F ∧ IsAPN 8 F ∧ CommutesOn 8 F bblN8C30 := by
  rintro ⟨F, hFp, hFa, hc⟩
  let D : Nat → Nat := fun x => F (x ^^^ 12) ^^^ F x
  have hmem : ∀ d, d ∈ c30Xs.map D → d ∈ c30W := by
    intro d hd
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
    obtain ⟨hxlt, hAx⟩ := c30Xs_spec x hx
    have hv : F x < 2 ^ 8 := hFp.1 x hxlt
    have hD : D x = F x ^^^ bblN8C30 (F x) := by
      show F (x ^^^ 12) ^^^ F x = _
      rw [← hAx, hc x hxlt, Nat.xor_comm]
    rw [hD]
    rcases c30_diff_mem (F x) hv with h0 | hW
    · exfalso
      have heq : F x = F (x ^^^ 12) := by
        rw [← hAx, hc x hxlt]
        exact xor_eq_zero_iff.mp h0
      have hx12 : x ^^^ 12 < 2 ^ 8 := Nat.xor_lt_two_pow hxlt (by decide)
      have := hFp.2 x (x ^^^ 12) hxlt hx12 heq
      have h12 : x ^^^ (x ^^^ 12) = 12 := by
        rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
      rw [← this, Nat.xor_self] at h12
      exact absurd h12 (by decide)
    · exact hW
  have hnd : (c30Xs.map D).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ c30Xs_sep
    intro x y hx hy hsep hD
    exact hsep (hFa 12 x y (by decide) (by decide) (c30Xs_spec x hx).1 (c30Xs_spec y hy).1 hD)
  have := nodup_length_le_of_subset _ _ hnd hmem
  rw [List.length_map, c30_lengths.1, c30_lengths.2] at this
  exact absurd this (by decide)

end SchneewolfMath.APN
