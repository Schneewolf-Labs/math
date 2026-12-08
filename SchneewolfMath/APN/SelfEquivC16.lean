import SchneewolfMath.APN.SelfEquiv

/-!
# No APN permutation of 𝔽₂⁷ commutes with BBL's n=7 class 16

Kernel proof of claim C5 (`problems/apn-permutations/claims/c5-orbit-pair-capacity.md`),
row form at `a = 12`, no search:

1. `F (Aⁱ x) = Aⁱ (F x)` on `[0,128)` (induction from `CommutesOn`).
2. Sixteen literal inputs `x_j` with `x_j ⊕ A^{i_j} x_j = 12` (`1 ≤ i_j ≤ 4`), checked by `decide`.
3. Each output difference `F (x_j ⊕ 12) ⊕ F x_j = v ⊕ A^{i_j} v` (`v = F x_j`) lies in
   `W = Im(I+A)` (finite check over all `v < 128`, `i < 5`), and is nonzero by injectivity,
   so it lies in the 15-element list `W \ {0}`.
4. `IsAPN` makes the sixteen output differences pairwise distinct, because no two literal
   inputs are equal or differ by `12` (finite check).
5. Pigeonhole: a duplicate-free list of 16 inside a list of 15 is impossible.
-/

namespace SchneewolfMath.APN

/-- Pigeonhole for lists: a duplicate-free list contained in `m` is no longer than `m`. -/
theorem nodup_length_le_of_subset :
    ∀ (l m : List Nat), l.Nodup → (∀ x, x ∈ l → x ∈ m) → l.length ≤ m.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l, m, hn, hs => by
    have ha : a ∈ m := hs a (by simp)
    have hn' := List.nodup_cons.mp hn
    have ih := nodup_length_le_of_subset l (m.erase a) hn'.2 (fun x hx => by
      have hxa : x ≠ a := fun h => hn'.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hxa).mpr (hs x (by simp [hx])))
    rw [List.length_erase_of_mem ha] at ih
    have := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

theorem bblN7C16Iter_lt : ∀ k x, x < 2 ^ 7 → bblN7C16Iter k x < 2 ^ 7
  | 0, _, hx => hx
  | k + 1, x, hx => bblN7C16_lt _ (bblN7C16Iter_lt k x hx)

/-- Commutation with `A` gives commutation with every power of `A`. -/
theorem commutesOn_bblN7C16Iter {F : Nat → Nat} (hFp : IsPermOn 7 F)
    (hc : CommutesOn 7 F bblN7C16) :
    ∀ k x, x < 2 ^ 7 → F (bblN7C16Iter k x) = bblN7C16Iter k (F x)
  | 0, _, _ => rfl
  | k + 1, x, hx => by
    show F (bblN7C16 (bblN7C16Iter k x)) = bblN7C16 (bblN7C16Iter k (F x))
    rw [hc _ (bblN7C16Iter_lt k x hx), commutesOn_bblN7C16Iter hFp hc k x hx]

/-- The sixteen within-orbit pairs `{x, Aⁱ x}` with difference `12`, as `(x, i)`. -/
def c16Pairs : List (Nat × Nat) :=
  [(4, 1), (5, 1), (6, 1), (7, 1), (36, 3), (37, 3), (38, 3), (39, 3),
   (84, 2), (85, 2), (86, 2), (87, 2), (116, 4), (117, 4), (118, 4), (119, 4)]

/-- `W \ {0}` where `W = Im(I + A)`. -/
def c16W : List Nat :=
  [12, 20, 24, 36, 40, 48, 60, 68, 72, 80, 92, 96, 108, 116, 120]

theorem c16Pairs_spec : ∀ p, p ∈ c16Pairs →
    p.1 < 2 ^ 7 ∧ p.2 < 5 ∧ bblN7C16Iter p.2 p.1 = p.1 ^^^ 12 := by decide +kernel

theorem c16_diff_mem : ∀ v, v < 2 ^ 7 → ∀ i, i < 5 →
    v ^^^ bblN7C16Iter i v = 0 ∨ v ^^^ bblN7C16Iter i v ∈ c16W := by decide +kernel

theorem c16Pairs_sep : (c16Pairs.map Prod.fst).Pairwise
    (fun x y => ¬ (y = x ∨ y = x ^^^ 12)) := by decide +kernel

theorem c16_lengths : (c16Pairs.map Prod.fst).length = 16 ∧ c16W.length = 15 := by decide

/-- **No APN permutation of `𝔽₂⁷` commutes with BBL's n=7 class-16 matrix**
`A = I₂ ⊕ Comp(X⁵+1)` (Beierle–Brinkmann–Leander 2021, Table 1, n=7 No. 16, marked "?").
Kernel proof of the orbit-pair capacity argument (claim C5). -/
theorem no_apn_perm_dim7_bbl_class16 :
    ¬ ∃ F : Nat → Nat, IsPermOn 7 F ∧ IsAPN 7 F ∧ CommutesOn 7 F bblN7C16 := by
  rintro ⟨F, hFp, hFa, hc⟩
  let D : Nat → Nat := fun x => F (x ^^^ 12) ^^^ F x
  have hxs : ∀ x, x ∈ c16Pairs.map Prod.fst →
      x < 2 ^ 7 ∧ ∃ i, i < 5 ∧ bblN7C16Iter i x = x ^^^ 12 := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    obtain ⟨h1, h2, h3⟩ := c16Pairs_spec p hp
    exact ⟨h1, p.2, h2, h3⟩
  -- every output difference lies in `W \ {0}`
  have hmem : ∀ d, d ∈ (c16Pairs.map Prod.fst).map D → d ∈ c16W := by
    intro d hd
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
    obtain ⟨hxlt, i, hi, hix⟩ := hxs x hx
    have hv : F x < 2 ^ 7 := hFp.1 x hxlt
    have hD : D x = F x ^^^ bblN7C16Iter i (F x) := by
      show F (x ^^^ 12) ^^^ F x = _
      rw [← hix, commutesOn_bblN7C16Iter hFp hc i x hxlt, Nat.xor_comm]
    rw [hD]
    rcases c16_diff_mem (F x) hv i hi with h0 | hW
    · exfalso
      have heq : F x = F (x ^^^ 12) := by
        rw [← hix, commutesOn_bblN7C16Iter hFp hc i x hxlt]
        exact xor_eq_zero_iff.mp h0
      have hx12 : x ^^^ 12 < 2 ^ 7 := Nat.xor_lt_two_pow hxlt (by decide)
      have := hFp.2 x (x ^^^ 12) hxlt hx12 heq
      have h12 : x ^^^ (x ^^^ 12) = 12 := by
        rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
      rw [← this, Nat.xor_self] at h12
      exact absurd h12 (by decide)
    · exact hW
  -- the output differences are pairwise distinct (APN)
  have hnd : ((c16Pairs.map Prod.fst).map D).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ c16Pairs_sep
    intro x y hx hy hsep hD
    exact hsep (hFa 12 x y (by decide) (by decide) (hxs x hx).1 (hxs y hy).1 hD)
  have := nodup_length_le_of_subset _ _ hnd hmem
  rw [List.length_map, c16_lengths.1, c16_lengths.2] at this
  exact absurd this (by decide)

end SchneewolfMath.APN
