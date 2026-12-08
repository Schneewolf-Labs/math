import SchneewolfMath.APN.Checker
import SchneewolfMath.APN.Normal

namespace SchneewolfMath.APN.Backtrack

/-- One bit for each input/output difference cell of the 16 by 16 DDT. -/
def pairKey (i j u v : Nat) : Nat := 16 * (i ^^^ j) + (u ^^^ v)

noncomputable def newKeys (p : List Nat) (v : Nat) : List Nat :=
  (List.range p.length).map fun j => pairKey j p.length (p.getD j 0) v

def insertKeys : List Nat → Nat → Nat
  | [], mask => mask
  | key :: keys, mask => insertKeys keys (mask ||| (1 <<< key))

def candidates : Nat → List Nat
  | 0 => [0]
  | 1 => [1]
  | 2 => [2]
  | 3 => [4]
  | 4 => [8]
  | _ => List.range 16

noncomputable def permitted (p : List Nat) (mask v : Nat) : Bool :=
  (!(p.contains v) && (decide (p.length < 9) || decide (p.getD 8 0 < v))) &&
  (newKeys p v).all (fun key => !mask.testBit key)

/-- Fuel is the number of unassigned inputs. `true` means that every branch
was pruned. Exhausting the fuel returns `false`, so a full assignment can never
be mistaken for a refutation. -/
noncomputable def search : Nat → List Nat → Nat → Bool
  | 0, _, _ => false
  | fuel + 1, p, mask =>
    (candidates p.length).all fun v =>
      if permitted p mask v then
        search fuel (p ++ [v]) (insertKeys (newKeys p v) mask)
      else true

def Prefix (F : Nat → Nat) (p : List Nat) : Prop :=
  ∀ i, i < p.length → p.getD i 0 = F i

/-- Every occupied bit is justified by an already assigned unordered pair.
Only this direction is needed: missing bits weaken pruning, never soundness. -/
def MaskOK (F : Nat → Nat) (k mask : Nat) : Prop :=
  ∀ key, mask.testBit key = true →
    ∃ i j, i < j ∧ j < k ∧ key = pairKey i j (F i) (F j)

private theorem xor_cancel (i j : Nat) : j ^^^ (i ^^^ j) = i := by
  rw [Nat.xor_comm i j, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

private theorem xor_ne_zero {i j : Nat} (h : i < j) : 0 < i ^^^ j := by
  have hc := xor_cancel i j
  by_cases hz : i ^^^ j = 0
  · rw [hz, Nat.xor_zero] at hc
    omega
  · omega

/-- A new unordered pair cannot collide with a pair in the strict prefix. -/
theorem pairKey_ne (F : Nat → Nat) (hp : IsPermOn 4 F) (ha : IsAPN 4 F)
    {i j t k : Nat} (hij : i < j) (hjk : j < k) (htk : t < k) (hk : k < 16) :
    pairKey t k (F t) (F k) ≠ pairKey i j (F i) (F j) := by
  intro he
  have hi : i < 2 ^ 4 := by omega
  have hj : j < 2 ^ 4 := by omega
  have ht : t < 2 ^ 4 := by omega
  have hk' : k < 2 ^ 4 := by omega
  have hb₁ := Nat.xor_lt_two_pow (hp.1 t ht) (hp.1 k hk')
  have hb₂ := Nat.xor_lt_two_pow (hp.1 i hi) (hp.1 j hj)
  have had : t ^^^ k = i ^^^ j := by unfold pairKey at he; omega
  have hbd : F t ^^^ F k = F i ^^^ F j := by unfold pairKey at he; omega
  have hx : k ^^^ (i ^^^ j) = t := by rw [← had]; exact xor_cancel t k
  have hy : j ^^^ (i ^^^ j) = i := xor_cancel i j
  have h := ha (i ^^^ j) k j (xor_ne_zero hij) (Nat.xor_lt_two_pow hi hj)
    hk' hj (by rw [hx, hy]; exact hbd)
  rcases h with h | h
  · omega
  · have hji : j = t := h.trans hx
    rw [← hji] at had
    have hc : k = i := calc
      k = j ^^^ (j ^^^ k) := by simp [← Nat.xor_assoc]
      _ = j ^^^ (i ^^^ j) := congrArg (fun a => j ^^^ a) had
      _ = i := xor_cancel i j
    omega

private theorem bit_singleton (i j : Nat) :
    ((1 : Nat) <<< i).testBit j = true ↔ j = i := by
  simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    Nat.testBit_one_eq_true_iff_self_eq_zero]
  omega

theorem insertKeys_ok (F : Nat → Nat) (k : Nat) (keys : List Nat)
    (hkeys : ∀ key ∈ keys, ∃ i j, i < j ∧ j < k ∧ key = pairKey i j (F i) (F j))
    (mask : Nat) (hm : MaskOK F k mask) : MaskOK F k (insertKeys keys mask) := by
  induction keys generalizing mask with
  | nil => exact hm
  | cons key keys ih =>
    apply ih (fun key hk => hkeys key (List.mem_cons_of_mem _ hk))
    intro q hq
    simp only [Nat.testBit_or, Bool.or_eq_true] at hq
    rcases hq with hq | hq
    · exact hm q hq
    · have he := (bit_singleton key q).mp hq
      subst q
      exact hkeys key List.mem_cons_self

theorem prefix_snoc (F : Nat → Nat) (p : List Nat) (h : Prefix F p) :
    Prefix F (p ++ [F p.length]) := by
  intro i hi
  simp only [List.length_append, List.length_cons, List.length_nil] at hi
  by_cases hb : i < p.length
  · simpa only [List.getD_eq_getElem?_getD, List.getElem?_append_left hb] using h i hb
  · have he : i = p.length := by omega
    subst i
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem next_mask_ok (F : Nat → Nat) (p : List Nat) (mask : Nat)
    (hpre : Prefix F p) (hm : MaskOK F p.length mask) :
    MaskOK F (p ++ [F p.length]).length (insertKeys (newKeys p (F p.length)) mask) := by
  apply insertKeys_ok
  · intro key hkey
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hkey
    have hi := List.mem_range.mp hi
    exact ⟨i, p.length, hi, by simp, by rw [hpre i hi]⟩
  · intro key hkey
    obtain ⟨i, j, hij, hj, he⟩ := hm key hkey
    exact ⟨i, j, hij, by simp; omega, he⟩

theorem actual_candidate (F : Nat → Nat) (hp : IsPermOn 4 F) (hn : L4Normal F)
    (k : Nat) (hk : k < 16) : F k ∈ candidates k := by
  rcases hn with ⟨h0, h1, h2, h3, h4, _⟩
  match k with
  | 0 => simp [candidates, h0]
  | 1 => simp [candidates, h1]
  | 2 => simp [candidates, h2]
  | 3 => simp [candidates, h3]
  | 4 => simp [candidates, h4]
  | k + 5 => exact List.mem_range.mpr (hp.1 _ hk)

theorem actual_permitted (F : Nat → Nat) (hp : IsPermOn 4 F) (ha : IsAPN 4 F)
    (hn : L4Normal F) (p : List Nat) (mask : Nat) (hk : p.length < 16)
    (hpre : Prefix F p) (hm : MaskOK F p.length mask) :
    permitted p mask (F p.length) = true := by
  have hnot : ¬ F p.length ∈ p := by
    intro hv
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hv
    have hget : p.getD i 0 = F p.length := by
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using he
    have hinj := hp.2 i p.length (by omega) hk ((hpre i hi).symm.trans hget)
    omega
  simp only [permitted, Bool.and_eq_true]
  constructor
  · constructor
    · simpa using hnot
    · by_cases hsmall : p.length < 9
      · simp [hsmall]
      · have h8 := hpre 8 (by omega)
        have hh := hn.2.2.2.2.2 p.length (by omega) hk
        simp only [h8, hh, decide_true, Bool.or_true]
  · apply List.all_eq_true.mpr
    intro key hkey
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hkey
    have ht := List.mem_range.mp ht
    rw [hpre t ht]
    cases he : mask.testBit (pairKey t p.length (F t) (F p.length)) with
    | false => rfl
    | true =>
      obtain ⟨i, j, hij, hj, heq⟩ := hm _ he
      exact False.elim (pairKey_ne F hp ha hij hj ht hk heq)

/-- Generic prefix coverage: every valid function follows an unpruned child.
Induction is on the explicit search fuel, independent of the concrete tree. -/
theorem search_sound (fuel : Nat) (p : List Nat) (mask : Nat)
    (hs : search fuel p mask = true) :
    ∀ F : Nat → Nat, IsPermOn 4 F → IsAPN 4 F → L4Normal F →
      p.length + fuel = 16 → Prefix F p → MaskOK F p.length mask → False := by
  induction fuel generalizing p mask with
  | zero => simp [search] at hs
  | succ fuel ih =>
    intro F hp ha hn hlen hpre hm
    have hk : p.length < 16 := by omega
    have hc := actual_candidate F hp hn p.length hk
    have hh := (List.all_eq_true.mp hs) (F p.length) hc
    have hg := actual_permitted F hp ha hn p mask hk hpre hm
    simp only [hg, Bool.true_eq, ↓reduceIte] at hh
    apply ih _ _ hh F hp ha hn
    · simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · exact prefix_snoc F p hpre
    · exact next_mask_ok F p mask hpre hm

theorem no_completion_of_search (h : search 16 [] 0 = true) :
    ∀ F : Nat → Nat, IsPermOn 4 F → IsAPN 4 F → L4Normal F → False := by
  intro F hp ha hn
  exact search_sound 16 [] 0 h F hp ha hn rfl (by simp [Prefix]) (by simp [MaskOK])

end SchneewolfMath.APN.Backtrack
