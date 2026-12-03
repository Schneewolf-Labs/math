import SchneewolfMath.BusyBeaver.Nonhalting

namespace SchneewolfMath.BusyBeaver

abbrev Mask := Bool × Bool

def allows (m : Mask) (b : Bool) : Bool := if b then m.2 else m.1
def singleton (b : Bool) : Mask := (!b, b)
def union (a b : Mask) : Mask := (a.1 || b.1, a.2 || b.2)

theorem allows_singleton (b : Bool) : allows (singleton b) b = true := by
  cases b <;> rfl

theorem allows_union_left (a b : Mask) (v : Bool) (h : allows a v = true) :
    allows (union a b) v = true := by
  cases v <;> simp_all [allows, union]

theorem allows_union_right (a b : Mask) (v : Bool) (h : allows b v = true) :
    allows (union a b) v = true := by
  cases v <;> simp_all [allows, union]

/-- A finite abstraction of the scanned cell, its two neighbors, and the two
infinite tails. Each mask is a set of possible symbols, independently per cell. -/
structure AbstractConfig (n : Nat) where
  state : Fin n
  here : Mask
  left : Mask
  right : Mask
  farLeft : Mask
  farRight : Mask

def Matches {n : Nat} (a : AbstractConfig n) (c : Config n) : Prop :=
  c.state = some a.state ∧
  allows a.here (c.tape c.head) = true ∧
  allows a.left (c.tape (c.head - 1)) = true ∧
  allows a.right (c.tape (c.head + 1)) = true ∧
  (∀ p, p < c.head - 1 → allows a.farLeft (c.tape p) = true) ∧
  (∀ p, c.head + 1 < p → allows a.farRight (c.tape p) = true)

def abstractInitial {n : Nat} [NeZero n] : AbstractConfig n :=
  ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩, (true, false), (true, false),
    (true, false), (true, false), (true, false)⟩

theorem initial_matches {n : Nat} [NeZero n] :
    Matches (abstractInitial : AbstractConfig n) initial := by
  simp [Matches, abstractInitial, initial, blankTape, allows]

def abstractStep {n : Nat} (M : Machine n) (a : AbstractConfig n) (b : Bool) :
    Option (AbstractConfig n) :=
  let (w, d, q) := M a.state b
  match q with
  | none => none
  | some q => some (match d with
    | .L => ⟨q, a.left, a.farLeft, singleton w, a.farLeft, union a.farRight a.right⟩
    | .R => ⟨q, a.right, singleton w, a.farRight, union a.farLeft a.left, a.farRight⟩)

/-- The abstraction overapproximates a concrete transition; in particular,
its successful successor guarantees a live concrete successor. -/
theorem abstractStep_sound {n : Nat} (M : Machine n) (a d : AbstractConfig n)
    (c : Config n) (hc : Matches a c)
    (hs : abstractStep M a (c.tape c.head) = some d) :
    ∃ e, step M c = some e ∧ Matches d e := by
  rcases hc with ⟨hq, hh, hl, hr, hfl, hfr⟩
  generalize ha : M a.state (c.tape c.head) = act at hs
  rcases act with ⟨w, dir, target⟩
  cases target with
  | none => simp [abstractStep, ha] at hs
  | some q =>
    cases dir with
    | L =>
      simp only [abstractStep, ha, Option.some.injEq] at hs
      subst d
      refine ⟨⟨some q, c.head - 1, fun p => if p = c.head then w else c.tape p⟩, ?_, ?_⟩
      · simp only [step, hq, ha, move]
      · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [allows, show c.head - 1 ≠ c.head by omega] using hl
        · simpa [show c.head - 1 - 1 ≠ c.head by omega] using
            hfl (c.head - 1 - 1) (by omega)
        · simpa [show c.head - 1 + 1 = c.head by omega] using allows_singleton w
        · intro p hp
          dsimp only at hp ⊢
          simp only [show p ≠ c.head by omega, if_false]
          exact hfl p (by omega)
        · intro p hp
          dsimp only at hp ⊢
          simp only [show p ≠ c.head by omega, if_false]
          by_cases he : p = c.head + 1
          · subst p; exact allows_union_right _ _ _ hr
          · exact allows_union_left _ _ _ (hfr p (by omega))
    | R =>
      simp only [abstractStep, ha, Option.some.injEq] at hs
      subst d
      refine ⟨⟨some q, c.head + 1, fun p => if p = c.head then w else c.tape p⟩, ?_, ?_⟩
      · simp only [step, hq, ha, move]
      · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [allows, show c.head + 1 ≠ c.head by omega] using hr
        · simpa [show c.head + 1 - 1 = c.head by omega] using allows_singleton w
        · simpa [show c.head + 1 + 1 ≠ c.head by omega] using
            hfr (c.head + 1 + 1) (by omega)
        · intro p hp
          dsimp only at hp ⊢
          simp only [show p ≠ c.head by omega, if_false]
          by_cases he : p = c.head - 1
          · subst p; exact allows_union_right _ _ _ hl
          · exact allows_union_left _ _ _ (hfl p (by omega))
        · intro p hp
          dsimp only at hp ⊢
          simp only [show p ≠ c.head by omega, if_false]
          exact hfr p (by omega)

noncomputable def sameAbstract {n : Nat} (a b : AbstractConfig n) : Bool :=
  decide (a.state = b.state) && decide (a.here = b.here) &&
  decide (a.left = b.left) && decide (a.right = b.right) &&
  decide (a.farLeft = b.farLeft) && decide (a.farRight = b.farRight)

theorem sameAbstract_sound {n : Nat} (a b : AbstractConfig n)
    (h : sameAbstract a b = true) : a = b := by
  cases a; cases b
  simp only [sameAbstract, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  rfl

noncomputable def memberAbstract {n : Nat} (a : AbstractConfig n) : List (AbstractConfig n) → Bool
  | [] => false
  | b :: bs => sameAbstract a b || memberAbstract a bs

theorem memberAbstract_sound {n : Nat} (a : AbstractConfig n) (bs : List (AbstractConfig n))
    (h : memberAbstract a bs = true) : a ∈ bs := by
  induction bs with
  | nil => simp [memberAbstract] at h
  | cons b bs ih =>
    simp only [memberAbstract, Bool.or_eq_true] at h
    rcases h with h | h
    · exact List.mem_cons.mpr (Or.inl (sameAbstract_sound _ _ h))
    · exact List.mem_cons.mpr (Or.inr (ih h))

def every {α : Type} (f : α → Bool) : List α → Bool
  | [] => true
  | a :: as => f a && every f as

theorem every_sound {α : Type} (f : α → Bool) (as : List α)
    (h : every f as = true) : ∀ a ∈ as, f a = true := by
  induction as with
  | nil => simp
  | cons a as ih =>
    simp only [every, Bool.and_eq_true] at h
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h.1
    · exact ih h.2 b hb

noncomputable def checkSuccessor {n : Nat} (M : Machine n) (cert : List (AbstractConfig n))
    (a : AbstractConfig n) (b : Bool) : Bool :=
  !allows a.here b || match abstractStep M a b with
    | none => false
    | some d => memberAbstract d cert

noncomputable def checkClosed {n : Nat} (M : Machine n) (cert : List (AbstractConfig n)) : Bool :=
  every (fun a => checkSuccessor M cert a false && checkSuccessor M cert a true) cert

theorem checkClosed_successor {n : Nat} (M : Machine n) (cert : List (AbstractConfig n))
    (h : checkClosed M cert = true) (a : AbstractConfig n) (ha : a ∈ cert)
    (b : Bool) (hb : allows a.here b = true) :
    ∃ d, abstractStep M a b = some d ∧ d ∈ cert := by
  have hh := every_sound _ cert h a ha
  simp only [Bool.and_eq_true] at hh
  have hh : checkSuccessor M cert a b = true := by cases b <;> simp_all
  simp only [checkSuccessor, hb, Bool.not_true, Bool.false_or] at hh
  cases hs : abstractStep M a b with
  | none => simp [hs] at hh
  | some d =>
    rw [hs] at hh
    exact ⟨d, rfl, memberAbstract_sound _ _ hh⟩

theorem checkClosed_neverHalts {n : Nat} (M : Machine n) (cert : List (AbstractConfig n))
    (h : checkClosed M cert = true) (a : AbstractConfig n) (ha : a ∈ cert)
    (c : Config n) (hc : Matches a c) : ∀ k, ¬ HaltsFrom M k c := by
  apply invariant_neverHalts M (fun c => ∃ a ∈ cert, Matches a c)
  · intro c ⟨a, _, hc⟩
    rw [hc.1]
    exact Option.noConfusion
  · intro c e ⟨a, ha, hc⟩ he
    obtain ⟨d, hd, hmem⟩ := checkClosed_successor M cert h a ha _ hc.2.1
    obtain ⟨e', he', hmatch⟩ := abstractStep_sound M a d c hc hd
    have : e' = e := Option.some.inj (he'.symm.trans he)
    exact ⟨d, hmem, this ▸ hmatch⟩
  · exact ⟨a, ha, hc⟩

end SchneewolfMath.BusyBeaver
