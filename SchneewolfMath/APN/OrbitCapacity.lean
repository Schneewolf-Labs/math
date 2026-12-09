import SchneewolfMath.APN.SelfEquivC16
import SchneewolfMath.APN.Dim6

/-!
# The orbit-pair capacity lemma (claim C5), row form, for all `n`, `F`, `A`, `B`

`problems/apn-permutations/claims/c5-orbit-pair-capacity.md`.

Let `F` be an APN permutation of `[0, 2^n)` and `A`, `B` arbitrary maps (no linearity, no
bijectivity) with `A` preserving `[0, 2^n)` and `F ∘ A = B ∘ F` there. Fix `a ≠ 0`. For pairs
`{x, Aⁱ x}` inside one `A`-orbit with `x ⊕ Aⁱ x = a`:

* the output difference is `F (x ⊕ a) ⊕ F x = Bⁱ (F x) ⊕ F x`, which is nonzero (injectivity);
* if two such `x` are neither equal nor differ by `a`, APN makes their output differences
  distinct.

So the number of such pairs is at most the size of any list `S` containing every nonzero
`Bⁱ v ⊕ v` (e.g. `S = Im(I+B) \ {0}` when `B` is linear).

Corollaries: the class-16 theorem re-derived from the general lemma
(`no_apn_perm_dim7_bbl_class16_via_row`), and a non-vacuity instance on the APN permutation
`x ↦ x³` of `GF(8)` with `A = B = ` Frobenius (`cube3_frobenius_row`).
-/

namespace SchneewolfMath.APN

/-- `k`-fold iterate, by structural recursion: `iterN f k x = f^[k] x`. -/
def iterN (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => f (iterN f k x)

theorem iterN_lt {n : Nat} {f : Nat → Nat} (hf : ∀ x, x < 2 ^ n → f x < 2 ^ n) :
    ∀ k x, x < 2 ^ n → iterN f k x < 2 ^ n
  | 0, _, hx => hx
  | k + 1, x, hx => hf _ (iterN_lt hf k x hx)

theorem iterN_add (f : Nat → Nat) : ∀ m k x, iterN f (m + k) x = iterN f m (iterN f k x)
  | 0, k, x => by simp [iterN]
  | m + 1, k, x => by
    rw [Nat.add_right_comm]
    show f (iterN f (m + k) x) = f (iterN f m (iterN f k x))
    rw [iterN_add f m k x]

/-- If `f^[p] = id` on `[0, 2^n)` then `f^[i] = f^[i % p]` there. -/
theorem iterN_mod {n : Nat} {f : Nat → Nat} {p : Nat}
    (hp : ∀ x, x < 2 ^ n → iterN f p x = x) :
    ∀ i x, x < 2 ^ n → iterN f i x = iterN f (i % p) x := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro x hx
    by_cases hip : p ≤ i ∧ 0 < p
    · have hsub : i - p < i := Nat.sub_lt (Nat.lt_of_lt_of_le hip.2 hip.1) hip.2
      have hi : i = (i - p) + p := (Nat.sub_add_cancel hip.1).symm
      rw [hi, iterN_add, hp x hx, ih _ hsub x hx, Nat.add_mod_right]
    · rcases Nat.eq_zero_or_pos p with h0 | hpos
      · subst h0; simp
      · have : i < p := by omega
        rw [Nat.mod_eq_of_lt this]

/-- Commutation `F ∘ A = B ∘ F` on `[0,2^n)` lifts to all iterates. -/
theorem iterN_comm {n : Nat} {F A B : Nat → Nat}
    (hA : ∀ x, x < 2 ^ n → A x < 2 ^ n) (hc : ∀ x, x < 2 ^ n → F (A x) = B (F x)) :
    ∀ k x, x < 2 ^ n → F (iterN A k x) = iterN B k (F x)
  | 0, _, _ => rfl
  | k + 1, x, hx => by
    show F (A (iterN A k x)) = B (iterN B k (F x))
    rw [hc _ (iterN_lt hA k x hx), iterN_comm hA hc k x hx]

/-- **Orbit-pair capacity, row form (claim C5), general `n`, `F`, `A`, `B`.**

`ps` lists pairs `(x, i)` with `x < 2^n` and `Aⁱ x = x ⊕ a`, i.e. within-`A`-orbit pairs
`{x, Aⁱ x}` with input difference `a ≠ 0`; `hsep` says no two listed `x` are equal or differ
by `a` (so they describe distinct unordered pairs `{x, x ⊕ a}`). `S` is any list containing
every nonzero `Bⁱ v ⊕ v` for `v < 2^n` (e.g. `Im(I+B) \ {0}` for linear `B`). Then the
number of pairs is at most `|S|`.

No linearity or bijectivity of `A` or `B` is assumed; `hA` (that `A` preserves `[0,2^n)`)
is needed so that `F ∘ A = B ∘ F`, stated on `[0,2^n)`, can be iterated. -/
theorem orbit_pair_row {n : Nat} {F A B : Nat → Nat}
    (hF : IsPermOn n F) (hapn : IsAPN n F)
    (hA : ∀ x, x < 2 ^ n → A x < 2 ^ n)
    (hc : ∀ x, x < 2 ^ n → F (A x) = B (F x))
    {a : Nat} (ha0 : 0 < a) (ha : a < 2 ^ n)
    (ps : List (Nat × Nat))
    (hps : ∀ p ∈ ps, p.1 < 2 ^ n ∧ iterN A p.2 p.1 = p.1 ^^^ a)
    (hsep : (ps.map Prod.fst).Pairwise (fun x y => ¬ (y = x ∨ y = x ^^^ a)))
    (S : List Nat)
    (hS : ∀ v, v < 2 ^ n → ∀ i, iterN B i v ^^^ v ≠ 0 → iterN B i v ^^^ v ∈ S) :
    ps.length ≤ S.length := by
  let D : Nat → Nat := fun x => F (x ^^^ a) ^^^ F x
  have hxs : ∀ x, x ∈ ps.map Prod.fst →
      x < 2 ^ n ∧ ∃ i, iterN A i x = x ^^^ a := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    obtain ⟨h1, h2⟩ := hps p hp
    exact ⟨h1, p.2, h2⟩
  have hmem : ∀ d, d ∈ (ps.map Prod.fst).map D → d ∈ S := by
    intro d hd
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
    obtain ⟨hxlt, i, hix⟩ := hxs x hx
    have hD : D x = iterN B i (F x) ^^^ F x := by
      show F (x ^^^ a) ^^^ F x = _
      rw [← hix, iterN_comm hA hc i x hxlt]
    rw [hD]
    apply hS (F x) (hF.1 x hxlt) i
    intro h0
    have heq : F (x ^^^ a) = F x := by
      rw [← hix, iterN_comm hA hc i x hxlt]
      exact xor_eq_zero_iff.mp h0
    have hxa : x ^^^ a < 2 ^ n := Nat.xor_lt_two_pow hxlt ha
    have := hF.2 _ _ hxa hxlt heq
    have h2 : x ^^^ (x ^^^ a) = a := by
      rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    rw [this, Nat.xor_self] at h2
    omega
  have hnd : ((ps.map Prod.fst).map D).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ hsep
    intro x y hx hy hs hD
    exact hs (hapn a x y ha0 ha (hxs x hx).1 (hxs y hy).1 hD)
  have := nodup_length_le_of_subset _ _ hnd hmem
  rwa [List.length_map, List.length_map] at this

/-- Supplying `hS` from a finite check: if `B^[p] = id` on `[0,2^n)` and every nonzero
`Bⁱ v ⊕ v` with `i < p` lies in `S`, then so does every nonzero `Bⁱ v ⊕ v`. -/
theorem orbit_diff_mem_of_period {n : Nat} {B : Nat → Nat} {p : Nat} (S : List Nat)
    (hp : ∀ x, x < 2 ^ n → iterN B p x = x)
    (hfin : ∀ v, v < 2 ^ n → ∀ i, i < p → iterN B i v ^^^ v ≠ 0 → iterN B i v ^^^ v ∈ S)
    (hp0 : 0 < p) :
    ∀ v, v < 2 ^ n → ∀ i, iterN B i v ^^^ v ≠ 0 → iterN B i v ^^^ v ∈ S := by
  intro v hv i
  rw [iterN_mod hp i v hv]
  exact hfin v hv _ (Nat.mod_lt _ hp0)

/-! ## Corollary 1: BBL n=7 class 16, re-derived from `orbit_pair_row` -/

theorem iterN_bblN7C16 : ∀ k x, iterN bblN7C16 k x = bblN7C16Iter k x
  | 0, _ => rfl
  | k + 1, x => by
    show bblN7C16 (iterN bblN7C16 k x) = bblN7C16 (bblN7C16Iter k x)
    rw [iterN_bblN7C16 k x]

/-- **No APN permutation of `𝔽₂⁷` commutes with BBL's n=7 class-16 matrix**, re-derived as an
instance of the general row-form lemma `orbit_pair_row` (`a = 12`, `A = B = bblN7C16`,
`S = Im(I+A) \ {0}`, 16 pairs vs 15 slots). Same statement as `no_apn_perm_dim7_bbl_class16`. -/
theorem no_apn_perm_dim7_bbl_class16_via_row :
    ¬ ∃ F : Nat → Nat, IsPermOn 7 F ∧ IsAPN 7 F ∧ CommutesOn 7 F bblN7C16 := by
  rintro ⟨F, hFp, hFa, hc⟩
  have hS : ∀ v, v < 2 ^ 7 → ∀ i, iterN bblN7C16 i v ^^^ v ≠ 0 →
      iterN bblN7C16 i v ^^^ v ∈ c16W := by
    refine orbit_diff_mem_of_period (p := 5) c16W ?_ ?_ (by decide)
    · intro x hx; rw [iterN_bblN7C16]; exact bblN7C16_pow5 x hx
    · intro v hv i hi hne
      rw [iterN_bblN7C16, Nat.xor_comm] at hne ⊢
      rcases c16_diff_mem v hv i hi with h0 | hW
      · exact absurd h0 hne
      · exact hW
  have hle := orbit_pair_row (n := 7) (a := 12) hFp hFa bblN7C16_lt hc (by decide) (by decide)
    c16Pairs (fun p hp => by
      obtain ⟨h1, _, h3⟩ := c16Pairs_spec p hp
      exact ⟨h1, by rw [iterN_bblN7C16]; exact h3⟩)
    c16Pairs_sep c16W hS
  have hl : c16Pairs.length = 16 := by decide
  rw [hl, c16_lengths.2] at hle
  exact absurd hle (by decide)

/-! ## Corollary 2: non-vacuity on a real APN permutation with a real self-equivalence

`cube3Table` is `x ↦ x³` on `GF(8) = F₂[X]/(X³+X+1)` (bit `i` = coefficient of `Xⁱ`), an APN
permutation (`cube3_perm_apn`). The Frobenius `x ↦ x²` in the same basis is
`frob3Table = [0, 1, 4, 5, 6, 7, 2, 3]`; it commutes with cubing, has order 3, and its
nonzero orbit differences `x² ⊕ x` form `Im(I+Frob) \ {0} = {2, 4, 6}`. For `a = 6` the
within-orbit pairs `{2, 4}`, `{3, 5}` (`Frob 2 = 4 = 2 ⊕ 6`, `Frob 3 = 5 = 3 ⊕ 6`) satisfy all
hypotheses of `orbit_pair_row`. -/

/-- Frobenius `x ↦ x²` on `F₂[X]/(X³+X+1)`, same encoding as `cube3Table`. -/
def frob3Table : List Nat := [0, 1, 4, 5, 6, 7, 2, 3]

theorem frob3_lt : ∀ x, x < 2 ^ 3 → frob3Table.getD x 0 < 2 ^ 3 := by decide

theorem frob3_isHom : ∀ x, x < 2 ^ 3 → ∀ y, y < 2 ^ 3 →
    frob3Table.getD (x ^^^ y) 0 = frob3Table.getD x 0 ^^^ frob3Table.getD y 0 := by decide

theorem cube3_frob3_comm : ∀ x, x < 2 ^ 3 →
    cube3Table.getD (frob3Table.getD x 0) 0 = frob3Table.getD (cube3Table.getD x 0) 0 := by
  decide

theorem frob3_order3 : ∀ x, x < 2 ^ 3 → iterN (fun x => frob3Table.getD x 0) 3 x = x := by
  decide

/-- **Non-vacuity of `orbit_pair_row`:** all its hypotheses hold for `F = x³` on `GF(8)`,
`A = B = ` Frobenius, `a = 6`, the two pairs `(2,1)`, `(3,1)`, and `S = [2, 4, 6]`; it yields
`2 ≤ 3`. -/
theorem cube3_frobenius_row :
    [(2, 1), (3, 1)].length ≤ [2, 4, 6].length :=
  orbit_pair_row (n := 3) (a := 6)
    (F := fun x => cube3Table.getD x 0) (A := fun x => frob3Table.getD x 0)
    (B := fun x => frob3Table.getD x 0)
    cube3_perm_apn.1 cube3_perm_apn.2 frob3_lt cube3_frob3_comm (by decide) (by decide)
    [(2, 1), (3, 1)] (by decide) (by decide) [2, 4, 6]
    (orbit_diff_mem_of_period (p := 3) _ frob3_order3 (by decide) (by decide))

end SchneewolfMath.APN
