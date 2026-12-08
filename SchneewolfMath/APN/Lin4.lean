import SchneewolfMath.APN.Transport

/-!
# Concrete 4-bit linear maps for the dimension-four WLOG chain

`lin4 c0 c1 c2 c3` is the linear map of `𝔽₂⁴` with columns `c0, c1, c2, c3`
(bit `i` of the input selects column `ci`). It is additive for *all* inputs by a
generic bitwise argument, so the finite checks only need to establish trivial
kernel (hence injectivity) and a few pointwise facts. All finite checks are
structural `List.all`/`List.any` traversals closed by `decide +kernel`.
-/

namespace SchneewolfMath.APN

def lin4 (c0 c1 c2 c3 x : Nat) : Nat :=
  (bif x.testBit 0 then c0 else 0) ^^^ (bif x.testBit 1 then c1 else 0) ^^^
  (bif x.testBit 2 then c2 else 0) ^^^ (bif x.testBit 3 then c3 else 0)

theorem cond_xor_bool (a b : Bool) (c : Nat) :
    (bif (a ^^ b) then c else 0) = (bif a then c else 0) ^^^ (bif b then c else 0) := by
  cases a <;> cases b <;> simp [Nat.xor_self]

theorem lin4_xor (c0 c1 c2 c3 x y : Nat) :
    lin4 c0 c1 c2 c3 (x ^^^ y) = lin4 c0 c1 c2 c3 x ^^^ lin4 c0 c1 c2 c3 y := by
  simp only [lin4, Nat.testBit_xor, cond_xor_bool]
  ac_rfl

theorem lin4_hom (c0 c1 c2 c3 : Nat) : IsHomOn 4 (lin4 c0 c1 c2 c3) :=
  fun x y _ _ => lin4_xor c0 c1 c2 c3 x y

theorem cond_lt (b : Bool) {c : Nat} (hc : c < 2 ^ 4) : (bif b then c else 0) < 2 ^ 4 := by
  cases b
  · show 0 < 2 ^ 4; decide
  · exact hc

theorem lin4_lt {c0 c1 c2 c3 : Nat} (h0 : c0 < 2 ^ 4) (h1 : c1 < 2 ^ 4) (h2 : c2 < 2 ^ 4)
    (h3 : c3 < 2 ^ 4) (x : Nat) : lin4 c0 c1 c2 c3 x < 2 ^ 4 :=
  Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (cond_lt _ h0) (cond_lt _ h1))
    (cond_lt _ h2)) (cond_lt _ h3)

/-- Trivial kernel on `[0,16)` as a structural Boolean check. -/
noncomputable def kerTrivB (c0 c1 c2 c3 : Nat) : Bool :=
  (List.range 16).all fun x => x == 0 || lin4 c0 c1 c2 c3 x != 0

theorem lin4_perm {c0 c1 c2 c3 : Nat} (h0 : c0 < 2 ^ 4) (h1 : c1 < 2 ^ 4) (h2 : c2 < 2 ^ 4)
    (h3 : c3 < 2 ^ 4) (hk : kerTrivB c0 c1 c2 c3 = true) : IsPermOn 4 (lin4 c0 c1 c2 c3) := by
  refine ⟨fun x _ => lin4_lt h0 h1 h2 h3 x, fun x y hx hy h => ?_⟩
  have hz : lin4 c0 c1 c2 c3 (x ^^^ y) = 0 := by
    rw [lin4_xor, h, Nat.xor_self]
  have hxy : x ^^^ y < 16 := Nat.xor_lt_two_pow (n := 4) hx hy
  have := (List.all_eq_true.mp hk) (x ^^^ y) (List.mem_range.mpr hxy)
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, hz, not_true_eq_false,
    or_false] at this
  exact xor_eq_zero_iff.mp this

theorem lin4_at_0 (c0 c1 c2 c3 : Nat) : lin4 c0 c1 c2 c3 0 = 0 := by
  show (0 : Nat) ^^^ 0 ^^^ 0 ^^^ 0 = 0; rfl
theorem lin4_at_1 (c0 c1 c2 c3 : Nat) : lin4 c0 c1 c2 c3 1 = c0 := by
  show c0 ^^^ 0 ^^^ 0 ^^^ 0 = c0; simp [Nat.xor_zero]
theorem lin4_at_2 (c0 c1 c2 c3 : Nat) : lin4 c0 c1 c2 c3 2 = c1 := by
  show 0 ^^^ c1 ^^^ 0 ^^^ 0 = c1; simp [Nat.xor_zero, Nat.zero_xor]
theorem lin4_at_3 (c0 c1 c2 c3 : Nat) : lin4 c0 c1 c2 c3 3 = c0 ^^^ c1 := by
  show c0 ^^^ c1 ^^^ 0 ^^^ 0 = c0 ^^^ c1; simp [Nat.xor_zero]
theorem lin4_at_4 (c0 c1 c2 c3 : Nat) : lin4 c0 c1 c2 c3 4 = c2 := by
  show 0 ^^^ 0 ^^^ c2 ^^^ 0 = c2; simp [Nat.xor_zero, Nat.zero_xor]
theorem lin4_at_8 (c0 c1 c2 c3 : Nat) : lin4 c0 c1 c2 c3 8 = c3 := by
  show 0 ^^^ 0 ^^^ 0 ^^^ c3 = c3; simp [Nat.zero_xor]

/-! ## Output side: completing three independent vectors to a basis -/

def Indep3 (u1 u2 u3 : Nat) : Prop :=
  u1 ≠ 0 ∧ u2 ≠ 0 ∧ u2 ≠ u1 ∧ u3 ≠ 0 ∧ u3 ≠ u1 ∧ u3 ≠ u2 ∧ u3 ≠ u1 ^^^ u2

noncomputable def indep3B (u1 u2 u3 : Nat) : Bool :=
  u1 != 0 && u2 != 0 && u2 != u1 && u3 != 0 && u3 != u1 && u3 != u2 && u3 != (u1 ^^^ u2)

/-- Some standard basis vector completes any independent triple. -/
noncomputable def checkOut : Bool :=
  (List.range 16).all fun u1 => (List.range 16).all fun u2 => (List.range 16).all fun u3 =>
    !indep3B u1 u2 u3 || [1, 2, 4, 8].any fun w => kerTrivB u1 u2 u3 w

theorem checkOut_true : checkOut = true := by decide +kernel

theorem out_basis {u1 u2 u3 : Nat} (h1 : u1 < 16) (h2 : u2 < 16) (h3 : u3 < 16)
    (hi : Indep3 u1 u2 u3) : ∃ w, w < 16 ∧ kerTrivB u1 u2 u3 w = true := by
  have := (List.all_eq_true.mp checkOut_true) u1 (List.mem_range.mpr h1)
  have := (List.all_eq_true.mp this) u2 (List.mem_range.mpr h2)
  have := (List.all_eq_true.mp this) u3 (List.mem_range.mpr h3)
  have hb : indep3B u1 u2 u3 = true := by
    obtain ⟨a, b, c, d, e, f, g⟩ := hi
    simp [indep3B, a, b, c, d, e, f, g]
  rw [hb] at this
  simp only [Bool.not_true, Bool.false_or, List.any_eq_true] at this
  obtain ⟨w, hw, hk⟩ := this
  refine ⟨w, ?_, hk⟩
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> decide

/-! ## Input side 1: send `4 ↦ d` while fixing `0..3` -/

def colE (d : Nat) : Nat := if d < 8 then 8 else 4

noncomputable def checkM1 : Bool :=
  (List.range 16).all fun d => decide (d < 4) || kerTrivB 1 2 d (colE d)

theorem checkM1_true : checkM1 = true := by decide +kernel

theorem m1_perm {d : Nat} (hd4 : 4 ≤ d) (hd : d < 16) : IsPermOn 4 (lin4 1 2 d (colE d)) := by
  have := (List.all_eq_true.mp checkM1_true) d (List.mem_range.mpr hd)
  have hlt : decide (d < 4) = false := by simp; omega
  rw [hlt, Bool.false_or] at this
  have hE : colE d < 2 ^ 4 := by unfold colE; split <;> decide
  exact lin4_perm (by decide) (by decide) hd hE this

/-! ## Input side 2: send `8 ↦ c` while fixing `0..7` and permuting `8..15` -/

noncomputable def checkM2 : Bool :=
  (List.range 16).all fun c => decide (c < 8) ||
    (kerTrivB 1 2 4 c &&
     (List.range 8).all (fun x => lin4 1 2 4 c x == x) &&
     (List.range 16).all (fun x => decide (x < 9) ||
       (decide (8 ≤ lin4 1 2 4 c x) && lin4 1 2 4 c x != c)))

theorem checkM2_true : checkM2 = true := by decide +kernel

theorem m2_spec {c : Nat} (hc8 : 8 ≤ c) (hc : c < 16) :
    IsPermOn 4 (lin4 1 2 4 c) ∧ (∀ x, x < 8 → lin4 1 2 4 c x = x) ∧
    (∀ x, 9 ≤ x → x < 16 → 8 ≤ lin4 1 2 4 c x ∧ lin4 1 2 4 c x ≠ c) := by
  have := (List.all_eq_true.mp checkM2_true) c (List.mem_range.mpr hc)
  have hlt : decide (c < 8) = false := by simp; omega
  rw [hlt, Bool.false_or] at this
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at this
  obtain ⟨⟨hk, hfix⟩, hcos⟩ := this
  refine ⟨lin4_perm (by decide) (by decide) (by decide) hc hk, hfix, fun x hx9 hx => ?_⟩
  have := hcos x hx
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne, ne_eq] at this
  omega

end SchneewolfMath.APN
