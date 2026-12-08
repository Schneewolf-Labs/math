import SchneewolfMath.APN.Defs

/-!
# APN transport lemmas (all dimensions)

Generic facts used by the WLOG chain to dimension-four normal form:

* output translation `x ↦ F x ⊕ c` keeps `IsPermOn` and `IsAPN`;
* post-composition with an additive permutation keeps both;
* pre-composition with an additive permutation keeps both;
* `IsPermOn` maps are onto `[0, 2^n)` (pigeonhole, no Mathlib);
* the inverse of an additive permutation is an additive permutation.

"Additive on `n`" (`IsHomOn n M`) means `M (x ⊕ y) = M x ⊕ M y` for `x, y < 2^n`.
-/

namespace SchneewolfMath.APN

/-- `M` is additive (`𝔽₂`-linear) on `[0, 2^n)`. -/
def IsHomOn (n : Nat) (M : Nat → Nat) : Prop :=
  ∀ x y, x < 2 ^ n → y < 2 ^ n → M (x ^^^ y) = M x ^^^ M y

theorem two_pow_pos' (n : Nat) : 0 < 2 ^ n := Nat.pow_pos (by decide)

theorem IsHomOn.map_zero {n : Nat} {M : Nat → Nat} (h : IsHomOn n M) : M 0 = 0 := by
  have := h 0 0 (two_pow_pos' n) (two_pow_pos' n)
  rw [Nat.xor_self, Nat.xor_self] at this
  exact this

theorem xor_xor_cancel_right (p q c : Nat) : (p ^^^ c) ^^^ (q ^^^ c) = p ^^^ q := by
  rw [Nat.xor_assoc, Nat.xor_comm q c, ← Nat.xor_assoc c c q, Nat.xor_self, Nat.zero_xor]

theorem xor_right_inj {p q c : Nat} (h : p ^^^ c = q ^^^ c) : p = q := by
  have := congrArg (· ^^^ c) h
  simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at this
  exact this

theorem xor_eq_zero_iff {p q : Nat} : p ^^^ q = 0 ↔ p = q := by
  constructor
  · intro h
    have := congrArg (· ^^^ q) h
    simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] at this
    exact this
  · intro h; subst h; exact Nat.xor_self p

/-! ## C1(a): output translation -/

theorem IsPermOn.xor_const {n : Nat} {F : Nat → Nat} {c : Nat} (hF : IsPermOn n F)
    (hc : c < 2 ^ n) : IsPermOn n (fun x => F x ^^^ c) :=
  ⟨fun x hx => Nat.xor_lt_two_pow (hF.1 x hx) hc,
   fun x y hx hy h => hF.2 x y hx hy (xor_right_inj h)⟩

theorem IsAPN.xor_const {n : Nat} {F : Nat → Nat} (c : Nat) (hF : IsAPN n F) :
    IsAPN n (fun x => F x ^^^ c) := by
  intro a x y ha han hx hy h
  simp only [xor_xor_cancel_right] at h
  exact hF a x y ha han hx hy h

/-! ## C1(b): output side -/

theorem IsPermOn.comp {n : Nat} {L F : Nat → Nat} (hL : IsPermOn n L) (hF : IsPermOn n F) :
    IsPermOn n (fun x => L (F x)) :=
  ⟨fun x hx => hL.1 _ (hF.1 x hx),
   fun x y hx hy h => hF.2 x y hx hy (hL.2 _ _ (hF.1 x hx) (hF.1 y hy) h)⟩

theorem IsAPN.hom_comp {n : Nat} {L F : Nat → Nat} (hLh : IsHomOn n L) (hLp : IsPermOn n L)
    (hFp : IsPermOn n F) (hF : IsAPN n F) : IsAPN n (fun x => L (F x)) := by
  intro a x y ha han hx hy h
  have hxa : x ^^^ a < 2 ^ n := Nat.xor_lt_two_pow hx han
  have hya : y ^^^ a < 2 ^ n := Nat.xor_lt_two_pow hy han
  simp only at h
  rw [← hLh _ _ (hFp.1 _ hxa) (hFp.1 _ hx), ← hLh _ _ (hFp.1 _ hya) (hFp.1 _ hy)] at h
  exact hF a x y ha han hx hy
    (hLp.2 _ _ (Nat.xor_lt_two_pow (hFp.1 _ hxa) (hFp.1 _ hx))
      (Nat.xor_lt_two_pow (hFp.1 _ hya) (hFp.1 _ hy)) h)

/-- C1(b) packaged: both properties survive post-composition with an additive permutation. -/
theorem hom_comp_perm_apn {n : Nat} {L F : Nat → Nat} (hLh : IsHomOn n L) (hLp : IsPermOn n L)
    (hFp : IsPermOn n F) (hF : IsAPN n F) :
    IsPermOn n (fun x => L (F x)) ∧ IsAPN n (fun x => L (F x)) :=
  ⟨hLp.comp hFp, hF.hom_comp hLh hLp hFp⟩

/-! ## C1(c): input side -/

theorem IsAPN.comp_hom {n : Nat} {F M : Nat → Nat} (hMh : IsHomOn n M) (hMp : IsPermOn n M)
    (hF : IsAPN n F) : IsAPN n (fun x => F (M x)) := by
  intro a x y ha han hx hy h
  simp only at h
  rw [hMh _ _ hx han, hMh _ _ hy han] at h
  have hMa : 0 < M a := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [← hMh.map_zero] at h0
    have := hMp.2 _ _ han (two_pow_pos' n) h0
    omega
  rcases hF (M a) (M x) (M y) hMa (hMp.1 _ han) (hMp.1 _ hx) (hMp.1 _ hy) h with h1 | h1
  · exact Or.inl (hMp.2 _ _ hy hx h1)
  · rw [← hMh _ _ hx han] at h1
    exact Or.inr (hMp.2 _ _ hy (Nat.xor_lt_two_pow hx han) h1)

/-- C1(c) packaged: both properties survive pre-composition with an additive permutation. -/
theorem comp_hom_perm_apn {n : Nat} {F M : Nat → Nat} (hMh : IsHomOn n M) (hMp : IsPermOn n M)
    (hFp : IsPermOn n F) (hF : IsAPN n F) :
    IsPermOn n (fun x => F (M x)) ∧ IsAPN n (fun x => F (M x)) :=
  ⟨hFp.comp hMp, hF.comp_hom hMh hMp⟩

/-! ## C1(d): pigeonhole surjectivity -/

theorem surj_of_inj_aux : ∀ (N : Nat) (f : Nat → Nat), (∀ x, x < N → f x < N) →
    (∀ x y, x < N → y < N → f x = f y → x = y) → ∀ y, y < N → ∃ x, x < N ∧ f x = y := by
  intro N
  induction N with
  | zero => intro f _ _ y hy; omega
  | succ N ih =>
    intro f hr hi
    -- `g` redirects the (at most one) `x < N` with `f x = N` to `f N`.
    let g : Nat → Nat := fun x => if f x = N then f N else f x
    have hgr : ∀ x, x < N → g x < N := by
      intro x hx
      simp only [g]
      split
      · rename_i hfx
        have hne : f N ≠ N := by
          intro h; have := hi x N (by omega) (by omega) (by rw [hfx, h]); omega
        have := hr N (by omega); omega
      · rename_i hfx; have := hr x (by omega); omega
    have hgi : ∀ x y, x < N → y < N → g x = g y → x = y := by
      intro x y hx hy h
      simp only [g] at h
      split at h <;> split at h
      · rename_i h1 h2; exact hi x y (by omega) (by omega) (by rw [h1, h2])
      · rename_i h1 h2; have := hi N y (by omega) (by omega) h; omega
      · rename_i h1 h2; have := hi x N (by omega) (by omega) h; omega
      · exact hi x y (by omega) (by omega) h
    intro y hy
    by_cases hyN : y < N
    · obtain ⟨x, hx, hgx⟩ := ih g hgr hgi y hyN
      simp only [g] at hgx
      split at hgx
      · exact ⟨N, by omega, hgx⟩
      · exact ⟨x, by omega, hgx⟩
    · have hyN' : y = N := by omega
      subst y
      by_cases hfN : f N = N
      · exact ⟨N, by omega, hfN⟩
      · have hfN' : f N < N := by have := hr N (by omega); omega
        obtain ⟨x, hx, hgx⟩ := ih g hgr hgi (f N) hfN'
        simp only [g] at hgx
        split at hgx
        · rename_i h1; exact ⟨x, by omega, h1⟩
        · have := hi x N (by omega) (by omega) hgx; omega

theorem IsPermOn.surj {n : Nat} {P : Nat → Nat} (hP : IsPermOn n P) :
    ∀ y, y < 2 ^ n → ∃ x, x < 2 ^ n ∧ P x = y :=
  surj_of_inj_aux (2 ^ n) P hP.1 hP.2

/-! ## Inverses of additive permutations -/

/-- A computable inverse on `[0, 2^n)`: the first preimage, if any. -/
def invOn (n : Nat) (M : Nat → Nat) (y : Nat) : Nat :=
  ((List.range (2 ^ n)).find? (fun x => M x == y)).getD 0

theorem invOn_spec {n : Nat} {M : Nat → Nat} (hM : IsPermOn n M) {y : Nat} (hy : y < 2 ^ n) :
    invOn n M y < 2 ^ n ∧ M (invOn n M y) = y := by
  unfold invOn
  cases h : (List.range (2 ^ n)).find? (fun x => M x == y) with
  | none =>
    obtain ⟨x, hx, hMx⟩ := hM.surj y hy
    have := List.find?_eq_none.mp h x (List.mem_range.mpr hx)
    simp [hMx] at this
  | some x =>
    have hmem := List.mem_range.mp (List.mem_of_find?_eq_some h)
    have hp := List.find?_some h
    simp only [beq_iff_eq] at hp
    exact ⟨hmem, hp⟩

theorem invOn_apply {n : Nat} {M : Nat → Nat} (hM : IsPermOn n M) {x : Nat} (hx : x < 2 ^ n) :
    invOn n M (M x) = x := by
  obtain ⟨h1, h2⟩ := invOn_spec hM (hM.1 x hx)
  exact hM.2 _ _ h1 hx h2

theorem invOn_perm {n : Nat} {M : Nat → Nat} (hM : IsPermOn n M) : IsPermOn n (invOn n M) :=
  ⟨fun _ hy => (invOn_spec hM hy).1,
   fun x y hx hy h => by
    rw [← (invOn_spec hM hx).2, ← (invOn_spec hM hy).2, h]⟩

theorem invOn_hom {n : Nat} {M : Nat → Nat} (hMh : IsHomOn n M) (hM : IsPermOn n M) :
    IsHomOn n (invOn n M) := by
  intro u v hu hv
  obtain ⟨hx, hux⟩ := invOn_spec hM hu
  obtain ⟨hy, hvy⟩ := invOn_spec hM hv
  conv => lhs; rw [← hux, ← hvy, ← hMh _ _ hx hy]
  exact invOn_apply hM (Nat.xor_lt_two_pow hx hy)

end SchneewolfMath.APN
