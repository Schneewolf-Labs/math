import SchneewolfMath.BusyBeaver.Deciders

namespace SchneewolfMath.BusyBeaver

/-!
# BB(2) = 6, plus champion sanity checks for BB(3) = 21 and BB(4) = 107

Enumeration: a 2-state machine has 4 transitions. Only non-halting transitions'
write/move matter (`step` discards the configuration after a halting
transition), so we enumerate `9^4 = 6561` normalized machines, each transition
being `1RZ` or one of the `2·2·2 = 8` non-halting actions, and prove that every
`M : Machine 2` has the same `HaltsIn` as its normalization.
-/

/-- Build a machine from its table, rows `A0 A1 B0 B1 C0 C1 …` (state-major). -/
def ofTable {n : Nat} (tbl : List (Trans n)) : Machine n :=
  fun q b => (tbl.drop (2 * q.val + (if b then 1 else 0))).headD ⟨true, .R, none⟩

/-- bbchallenge `1RB1LB_1LA1RZ`. -/
def champ2 : Machine 2 :=
  ofTable [⟨true, .R, some 1⟩, ⟨true, .L, some 1⟩, ⟨true, .L, some 0⟩, ⟨true, .R, none⟩]

/-- bbchallenge `1RB1RZ_1LB0RC_1LC1LA`. -/
def champ3 : Machine 3 :=
  ofTable [⟨true, .R, some 1⟩, ⟨true, .R, none⟩,
           ⟨true, .L, some 1⟩, ⟨false, .R, some 2⟩,
           ⟨true, .L, some 2⟩, ⟨true, .L, some 0⟩]

/-- bbchallenge `1RB1LB_1LA0LC_1RZ1LD_1RD0RA`. -/
def champ4 : Machine 4 :=
  ofTable [⟨true, .R, some 1⟩, ⟨true, .L, some 1⟩,
           ⟨true, .L, some 0⟩, ⟨false, .L, some 2⟩,
           ⟨true, .R, none⟩, ⟨true, .L, some 3⟩,
           ⟨true, .R, some 3⟩, ⟨false, .R, some 0⟩]

theorem champ2_simHalt : simHalt champ2 200 200 (initA 1) = some 6 := by decide
theorem champ3_simHalt : simHalt champ3 200 200 (initA 2) = some 21 := by decide
theorem champ4_simHalt : simHalt champ4 200 200 (initA 3) = some 107 := by decide +kernel

theorem champ2_halts : HaltsIn champ2 6 := simHalt_sound _ _ _ _ champ2_simHalt
theorem champ3_halts : HaltsIn champ3 21 := simHalt_sound _ _ _ _ champ3_simHalt
theorem champ4_halts : HaltsIn champ4 107 := simHalt_sound _ _ _ _ champ4_simHalt

/-! ## Enumeration of 2-state machines -/

/-- The canonical halting transition `1RZ`. -/
def haltT {n : Nat} : Trans n := ⟨true, .R, none⟩

/-- Replace every halting transition by `1RZ`. -/
def normT {n : Nat} (t : Trans n) : Trans n :=
  match t.next with
  | none => haltT
  | some _ => t

def normM {n : Nat} (M : Machine n) : Machine n := fun q s => normT (M q s)

theorem step_normM {n : Nat} (M : Machine n) (c : Config n) : step (normM M) c = step M c := by
  unfold step normM
  generalize M c.state (c.tape c.pos) = t
  obtain ⟨w, dr, nx⟩ := t
  cases nx <;> rfl

theorem run_normM {n : Nat} (M : Machine (n + 1)) : ∀ j, run (normM M) j = run M j
  | 0 => rfl
  | j + 1 => by simp only [run, run_normM M j, step_normM]

theorem haltsIn_normM {n : Nat} (M : Machine (n + 1)) (k : Nat) :
    HaltsIn (normM M) k ↔ HaltsIn M k := by
  unfold HaltsIn
  simp only [run_normM, step_normM]

/-- The 9 normalized transitions of a 2-state machine. -/
def acts2 : List (Trans 2) :=
  [haltT,
   ⟨false, .L, some 0⟩, ⟨false, .L, some 1⟩, ⟨false, .R, some 0⟩, ⟨false, .R, some 1⟩,
   ⟨true, .L, some 0⟩, ⟨true, .L, some 1⟩, ⟨true, .R, some 0⟩, ⟨true, .R, some 1⟩]

theorem normT_mem (t : Trans 2) : normT t ∈ acts2 := by
  obtain ⟨w, dr, nx⟩ := t
  cases nx with
  | none => simp [normT, acts2]
  | some q =>
    obtain ⟨q, hq⟩ := q
    match q, hq with
    | 0, _ => cases w <;> cases dr <;> simp [normT, acts2]
    | 1, _ => cases w <;> cases dr <;> simp [normT, acts2]

/-- The machine with table `A0 A1 B0 B1`. -/
def mk2 (a0 a1 b0 b1 : Trans 2) : Machine 2 :=
  fun q s => if q.val = 0 then (if s then a1 else a0) else (if s then b1 else b0)

theorem normM_eq (M : Machine 2) :
    normM M = mk2 (normT (M 0 false)) (normT (M 0 true)) (normT (M 1 false)) (normT (M 1 true)) := by
  funext q s
  obtain ⟨q, hq⟩ := q
  match q, hq with
  | 0, _ => cases s <;> rfl
  | 1, _ => cases s <;> rfl

/-- `allT p l`: `p` holds on every element (plain structural recursion). -/
def allT (p : Trans 2 → Bool) : List (Trans 2) → Bool
  | [] => true
  | t :: l => p t && allT p l

theorem allT_sound (p : Trans 2 → Bool) : ∀ l, allT p l = true → ∀ t ∈ l, p t = true
  | [], _, t, ht => by simp at ht
  | u :: l, h, t, ht => by
    simp only [allT, Bool.and_eq_true] at h
    simp only [List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact h.1
    · exact allT_sound p l h.2 t ht

/-- Window size and search fuel for the non-halting certificates. -/
def winD : Nat := 2
def expFuel : Nat := 100

/-- Every one of the 6561 normalized 2-state machines halts within 6 steps or
provably never halts. -/
def checkAll2 : Bool :=
  allT (fun a0 => allT (fun a1 => allT (fun b0 => allT (fun b1 =>
    decideBounded (mk2 a0 a1 b0 b1) 6 winD expFuel) acts2) acts2) acts2) acts2

theorem checkAll2_true : checkAll2 = true := by decide +kernel

theorem bound2 (M : Machine 2) (k : Nat) (hk : HaltsIn M k) : k ≤ 6 := by
  rw [← haltsIn_normM, normM_eq] at hk
  have h := allT_sound _ _ checkAll2_true _ (normT_mem (M 0 false))
  have h := allT_sound _ _ h _ (normT_mem (M 0 true))
  have h := allT_sound _ _ h _ (normT_mem (M 1 false))
  have h := allT_sound _ _ h _ (normT_mem (M 1 true))
  exact decideBounded_sound _ 6 winD expFuel h k hk

/-- **BB(2) = 6.** Some 2-state machine halts at step 6, and no 2-state machine
halts at any later step. -/
theorem bb2 : (∃ M : Machine 2, HaltsIn M 6) ∧ ∀ (M : Machine 2) (k : Nat), HaltsIn M k → k ≤ 6 :=
  ⟨⟨champ2, champ2_halts⟩, bound2⟩

end SchneewolfMath.BusyBeaver
