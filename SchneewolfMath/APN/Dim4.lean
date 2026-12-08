import SchneewolfMath.APN.Lin4
import SchneewolfMath.APN.Normal
import SchneewolfMath.APN.Core

/-!
# No APN permutation of `𝔽₂⁴`

WLOG chain from an arbitrary APN permutation to `L4Normal`, then `dim4_core`.

1. Output translation: `F' = F ⊕ F 0`, so `F' 0 = 0`.
2. Output linear map: `F' 1, F' 2, F' 3` are independent (injectivity + APN at
   `a = 3`); complete them to a basis `A` and post-compose with `A⁻¹`.
   Now `P 0..3 = 0,1,2,4`.
3. Input linear map `M1` with columns `1, 2, d, e` where `P d = 8`:
   `Q 0..4 = 0,1,2,4,8`.
4. Input linear map `M2` with columns `1, 2, 4, c` where `c` minimises `Q` on
   `8..15`: `G 8 = min G(8..15)`, i.e. `L4Normal G`.
-/

namespace SchneewolfMath.APN

/-- Steps 1–2: normalise `F 0..3` to `0,1,2,4`. -/
theorem step_out {F : Nat → Nat} (hp : IsPermOn 4 F) (ha : IsAPN 4 F) :
    ∃ P, IsPermOn 4 P ∧ IsAPN 4 P ∧ P 0 = 0 ∧ P 1 = 1 ∧ P 2 = 2 ∧ P 3 = 4 := by
  have hp' : IsPermOn 4 (fun x => F x ^^^ F 0) := hp.xor_const (hp.1 0 (by decide))
  have ha' : IsAPN 4 (fun x => F x ^^^ F 0) := ha.xor_const (F 0)
  generalize hG : (fun x => F x ^^^ F 0) = F' at hp' ha'
  have h0 : F' 0 = 0 := by rw [← hG]; exact Nat.xor_self _
  have inj : ∀ x y, x < 16 → y < 16 → F' x = F' y → x = y := hp'.2
  have hu1 : F' 1 < 16 := hp'.1 1 (by decide)
  have hu2 : F' 2 < 16 := hp'.1 2 (by decide)
  have hu3 : F' 3 < 16 := hp'.1 3 (by decide)
  have hind : Indep3 (F' 1) (F' 2) (F' 3) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; rw [← h0] at h; have := inj 1 0 (by decide) (by decide) h; omega
    · intro h; rw [← h0] at h; have := inj 2 0 (by decide) (by decide) h; omega
    · intro h; have := inj 2 1 (by decide) (by decide) h; omega
    · intro h; rw [← h0] at h; have := inj 3 0 (by decide) (by decide) h; omega
    · intro h; have := inj 3 1 (by decide) (by decide) h; omega
    · intro h; have := inj 3 2 (by decide) (by decide) h; omega
    · intro h
      -- APN at `a = 3`, `x = 0`, `y = 1`: `F'(3) ⊕ F'(0) = F'(2) ⊕ F'(1)`.
      have hd : F' (0 ^^^ 3) ^^^ F' 0 = F' (1 ^^^ 3) ^^^ F' 1 := by
        show F' 3 ^^^ F' 0 = F' 2 ^^^ F' 1
        rw [h, h0, Nat.xor_zero, Nat.xor_comm]
      have := ha' 3 0 1 (by decide) (by decide) (by decide) (by decide) hd
      revert this; decide
  obtain ⟨w, hw, hk⟩ := out_basis hu1 hu2 hu3 hind
  have hAh := lin4_hom (F' 1) (F' 2) (F' 3) w
  have hAp := lin4_perm hu1 hu2 hu3 hw hk
  refine ⟨fun x => invOn 4 (lin4 (F' 1) (F' 2) (F' 3) w) (F' x),
    hom_comp_perm_apn (invOn_hom hAh hAp) (invOn_perm hAp) hp' ha' |>.1,
    hom_comp_perm_apn (invOn_hom hAh hAp) (invOn_perm hAp) hp' ha' |>.2, ?_, ?_, ?_, ?_⟩
  · show invOn 4 _ (F' 0) = 0
    rw [h0]; exact (invOn_hom hAh hAp).map_zero
  · show invOn 4 _ (F' 1) = 1
    have := invOn_apply hAp (x := 1) (by decide)
    rwa [lin4_at_1] at this
  · show invOn 4 _ (F' 2) = 2
    have := invOn_apply hAp (x := 2) (by decide)
    rwa [lin4_at_2] at this
  · show invOn 4 _ (F' 3) = 4
    have := invOn_apply hAp (x := 4) (by decide)
    rwa [lin4_at_4] at this

/-- Step 3: additionally send `4 ↦ 8`. -/
theorem step_in1 {P : Nat → Nat} (hp : IsPermOn 4 P) (ha : IsAPN 4 P)
    (h0 : P 0 = 0) (h1 : P 1 = 1) (h2 : P 2 = 2) (h3 : P 3 = 4) :
    ∃ Q, IsPermOn 4 Q ∧ IsAPN 4 Q ∧
      Q 0 = 0 ∧ Q 1 = 1 ∧ Q 2 = 2 ∧ Q 3 = 4 ∧ Q 4 = 8 := by
  obtain ⟨d, hd, hPd⟩ := hp.surj 8 (by decide)
  have hd4 : 4 ≤ d := by
    have : ¬ d < 4 := by
      intro hlt
      rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl | rfl <;>
        simp_all
    omega
  have hMp := m1_perm hd4 hd
  have hMh := lin4_hom 1 2 d (colE d)
  refine ⟨fun x => P (lin4 1 2 d (colE d) x), (comp_hom_perm_apn hMh hMp hp ha).1,
    (comp_hom_perm_apn hMh hMp hp ha).2, ?_, ?_, ?_, ?_, ?_⟩
  · show P (lin4 _ _ _ _ 0) = 0; rw [lin4_at_0, h0]
  · show P (lin4 _ _ _ _ 1) = 1; rw [lin4_at_1, h1]
  · show P (lin4 _ _ _ _ 2) = 2; rw [lin4_at_2, h2]
  · show P (lin4 _ _ _ _ 3) = 4; rw [lin4_at_3]; exact h3
  · show P (lin4 _ _ _ _ 4) = 8; rw [lin4_at_4, hPd]

/-- Every `f` attains a minimum on `[0, k]`. -/
theorem exists_min_le (f : Nat → Nat) : ∀ k, ∃ m, m ≤ k ∧ ∀ x, x ≤ k → f m ≤ f x := by
  intro k
  induction k with
  | zero => exact ⟨0, Nat.le_refl 0, fun x hx => by rw [Nat.le_zero.mp hx]; exact Nat.le_refl _⟩
  | succ k ih =>
    obtain ⟨m, hm, hmin⟩ := ih
    by_cases hlt : f (k + 1) < f m
    · refine ⟨k + 1, Nat.le_refl _, fun x hx => ?_⟩
      by_cases hxk : x = k + 1
      · rw [hxk]; exact Nat.le_refl _
      · have := hmin x (by omega); omega
    · refine ⟨m, by omega, fun x hx => ?_⟩
      by_cases hxk : x = k + 1
      · rw [hxk]; omega
      · exact hmin x (by omega)

/-- Step 4: move the minimum of the coset `8..15` to `8`. -/
theorem step_in2 {Q : Nat → Nat} (hp : IsPermOn 4 Q) (ha : IsAPN 4 Q)
    (h0 : Q 0 = 0) (h1 : Q 1 = 1) (h2 : Q 2 = 2) (h3 : Q 3 = 4) (h4 : Q 4 = 8) :
    ∃ G, IsPermOn 4 G ∧ IsAPN 4 G ∧ L4Normal G := by
  obtain ⟨m, hm, hmin⟩ := exists_min_le (fun i => Q (8 + i)) 7
  have hmin' : ∀ x, 8 ≤ x → x < 16 → Q (8 + m) ≤ Q x := by
    intro x hx8 hx
    have := hmin (x - 8) (by omega)
    simp only at this
    rw [show 8 + (x - 8) = x by omega] at this
    exact this
  obtain ⟨hMp, hfix, hcos⟩ := m2_spec (c := 8 + m) (by omega) (by omega)
  have hMh := lin4_hom 1 2 4 (8 + m)
  refine ⟨fun x => Q (lin4 1 2 4 (8 + m) x), (comp_hom_perm_apn hMh hMp hp ha).1,
    (comp_hom_perm_apn hMh hMp hp ha).2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show Q (lin4 _ _ _ _ 0) = 0; rw [hfix 0 (by decide), h0]
  · show Q (lin4 _ _ _ _ 1) = 1; rw [hfix 1 (by decide), h1]
  · show Q (lin4 _ _ _ _ 2) = 2; rw [hfix 2 (by decide), h2]
  · show Q (lin4 _ _ _ _ 3) = 4; rw [hfix 3 (by decide), h3]
  · show Q (lin4 _ _ _ _ 4) = 8; rw [hfix 4 (by decide), h4]
  · intro x hx9 hx
    show Q (lin4 _ _ _ _ 8) < Q (lin4 _ _ _ _ x)
    rw [lin4_at_8]
    obtain ⟨hge, hne⟩ := hcos x hx9 hx
    have hlt : lin4 1 2 4 (8 + m) x < 16 := hMp.1 x hx
    have hle := hmin' _ hge hlt
    have hneq : Q (8 + m) ≠ Q (lin4 1 2 4 (8 + m) x) := by
      intro h
      exact hne (hp.2 _ _ hlt (by omega) h.symm)
    omega

/-- **Headline.** There is no APN permutation of `𝔽₂⁴`. -/
theorem no_apn_perm_dim4 : ¬ ∃ F : Nat → Nat, IsPermOn 4 F ∧ IsAPN 4 F := by
  rintro ⟨F, hp, ha⟩
  obtain ⟨P, hPp, hPa, hP0, hP1, hP2, hP3⟩ := step_out hp ha
  obtain ⟨Q, hQp, hQa, hQ0, hQ1, hQ2, hQ3, hQ4⟩ := step_in1 hPp hPa hP0 hP1 hP2 hP3
  obtain ⟨G, hGp, hGa, hGn⟩ := step_in2 hQp hQa hQ0 hQ1 hQ2 hQ3 hQ4
  exact dim4_core G hGp hGa hGn

end SchneewolfMath.APN
