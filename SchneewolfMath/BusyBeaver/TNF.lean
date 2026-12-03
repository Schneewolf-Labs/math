import SchneewolfMath.BusyBeaver.Decider

namespace SchneewolfMath.BusyBeaver

/-- Undefined instructions are distinct from defined halting instructions. -/
abbrev PartialMachine (n : Nat) := Fin n → Bool → Option (Action n)

def Extends {n : Nat} (M : Machine n) (P : PartialMachine n) : Prop :=
  ∀ q b a, P q b = some a → M q b = a

def emptyPartial {n : Nat} : PartialMachine n := fun _ _ => none

def defineAction {n : Nat} (P : PartialMachine n) (q : Fin n) (b : Bool)
    (a : Action n) : PartialMachine n :=
  fun r s => if r = q ∧ s = b then some a else P r s

theorem extends_empty {n : Nat} (M : Machine n) : Extends M emptyPartial := by
  intro q b a h
  cases h

/-- Every completion follows the branch labelled by its own instruction. -/
theorem extends_defineAction {n : Nat} (M : Machine n) (P : PartialMachine n)
    (h : Extends M P) (q : Fin n) (b : Bool) :
    Extends M (defineAction P q b (M q b)) := by
  intro r s a ha
  unfold defineAction at ha
  split at ha
  · obtain ⟨rfl, rfl⟩ := ‹r = q ∧ s = b›
    exact Option.some.inj ha
  · exact h r s a ha

/-- A TNF checker parametrized by a sound leaf decider and a query selector.
The selector may run the partial machine to its first undefined instruction.
No symmetry or state-renaming assumption is needed. Exhausted depth fails. -/
def checkTree {n : Nat} (actions : List (Action n))
    (leaf : PartialMachine n → Bool)
    (query : PartialMachine n → Option (Fin n × Bool)) :
    Nat → PartialMachine n → Bool
  | 0, P => leaf P
  | fuel + 1, P =>
    if leaf P then true else
      match query P with
      | none => false
      | some (q, b) =>
        every (fun a => checkTree actions leaf query fuel (defineAction P q b a)) actions

/-- Completeness of branching, expressed as soundness of an exhaustive check:
a successful tree proves the verdict for EVERY total completion. -/
theorem checkTree_sound {n : Nat} (actions : List (Action n))
    (complete : ∀ a, a ∈ actions) (leaf : PartialMachine n → Bool)
    (query : PartialMachine n → Option (Fin n × Bool)) (verdict : Machine n → Prop)
    (leaf_sound : ∀ P, leaf P = true → ∀ M, Extends M P → verdict M)
    (fuel : Nat) (P : PartialMachine n) (h : checkTree actions leaf query fuel P = true)
    (M : Machine n) (hm : Extends M P) : verdict M := by
  induction fuel generalizing P with
  | zero => exact leaf_sound P h M hm
  | succ fuel ih =>
    simp only [checkTree] at h
    split at h
    · exact leaf_sound P ‹leaf P = true› M hm
    · cases hq : query P with
      | none => simp [hq] at h
      | some qb =>
        rcases qb with ⟨q, b⟩
        rw [hq] at h
        exact ih _ (every_sound _ actions h (M q b) (complete _))
          (extends_defineAction M P hm q b)

theorem checkTree_complete_coverage {n : Nat} (actions : List (Action n))
    (complete : ∀ a, a ∈ actions) (leaf : PartialMachine n → Bool)
    (query : PartialMachine n → Option (Fin n × Bool)) (verdict : Machine n → Prop)
    (leaf_sound : ∀ P, leaf P = true → ∀ M, Extends M P → verdict M)
    (fuel : Nat) (h : checkTree actions leaf query fuel emptyPartial = true) :
    ∀ M, verdict M := by
  intro M
  exact checkTree_sound actions complete leaf query verdict leaf_sound fuel emptyPartial h M
    (extends_empty M)

/-- Fill missing entries with a halting instruction. Nonhalting of this
completion transfers to every completion; halting of it does not. -/
def haltCompletion {n : Nat} (P : PartialMachine n) : Machine n :=
  fun q b => (P q b).getD (false, .L, none)

theorem neverHalts_transfer {n : Nat} (N M : Machine n)
    (agree : ∀ q b, (N q b).2.2 ≠ none → M q b = N q b)
    (c : Config n) (hn : ∀ k, ¬ HaltsFrom N k c) :
    ∀ k, ¬ HaltsFrom M k c := by
  intro k
  induction k generalizing c with
  | zero => exact hn 0
  | succ k ih =>
    intro hk
    cases hq : c.state with
    | none => exact hn 0 hq
    | some q =>
      have live : (N q (c.tape c.head)).2.2 ≠ none := by
        intro h
        apply hn 1
        simp [HaltsFrom, step, hq, h]
      have hs : step M c = step N c := by
        simp only [step, hq, agree q _ live]
      simp only [HaltsFrom, hs] at hk
      cases he : step N c with
      | none => simp [he] at hk
      | some e =>
        rw [he] at hk
        exact ih e (fun j hj => hn (j + 1) (by simpa only [HaltsFrom, he] using hj)) hk

theorem haltCompletion_neverHalts {n : Nat} (P : PartialMachine n) (M : Machine n)
    (hm : Extends M P) (c : Config n)
    (h : ∀ k, ¬ HaltsFrom (haltCompletion P) k c) :
    ∀ k, ¬ HaltsFrom M k c := by
  apply neverHalts_transfer (haltCompletion P) M _ c h
  intro q b live
  cases hp : P q b with
  | none => simp [haltCompletion, hp] at live
  | some a => simpa [haltCompletion, hp] using hm q b a hp

def partialStep {n : Nat} (P : PartialMachine n) (c : Config n) : Option (Config n) :=
  match c.state with
  | none => none
  | some q => match P q (c.tape c.head) with
    | none => none
    | some (w, d, target) =>
      some ⟨target, move d c.head, fun p => if p = c.head then w else c.tape p⟩

theorem partialStep_sound {n : Nat} (P : PartialMachine n) (M : Machine n)
    (hm : Extends M P) (c d : Config n) (h : partialStep P c = some d) :
    step M c = some d := by
  cases hq : c.state with
  | none => simp [partialStep, hq] at h
  | some q =>
    cases hp : P q (c.tape c.head) with
    | none => simp [partialStep, hq, hp] at h
    | some a =>
      simpa only [partialStep, hq, hp, step, hm q _ a hp] using h

def partialHaltsWithin {n : Nat} (P : PartialMachine n) : Nat → Config n → Bool
  | 0, c => c.state.isNone
  | fuel + 1, c => c.state.isNone || match partialStep P c with
    | none => false
    | some d => partialHaltsWithin P fuel d

theorem partialHaltsWithin_sound {n : Nat} (P : PartialMachine n) (M : Machine n)
    (hm : Extends M P) (fuel : Nat) (c : Config n)
    (h : partialHaltsWithin P fuel c = true) :
    ∃ k, k ≤ fuel ∧ HaltsFrom M k c := by
  induction fuel generalizing c with
  | zero =>
    exact ⟨0, Nat.le_refl _, Option.isNone_iff_eq_none.mp h⟩
  | succ fuel ih =>
    simp only [partialHaltsWithin, Bool.or_eq_true, Option.isNone_iff_eq_none] at h
    rcases h with h | h
    · exact ⟨0, Nat.zero_le _, h⟩
    · cases hs : partialStep P c with
      | none => simp [hs] at h
      | some d =>
        rw [hs] at h
        obtain ⟨k, hk, hh⟩ := ih d h
        exact ⟨k + 1, Nat.succ_le_succ hk, by
          simpa only [HaltsFrom, partialStep_sound P M hm c d hs] using hh⟩

/-- Select the first undefined instruction reached within the simulation budget. -/
def firstQuery {n : Nat} (P : PartialMachine n) : Nat → Config n → Option (Fin n × Bool)
  | 0, _ => none
  | fuel + 1, c => match c.state with
    | none => none
    | some q => match P q (c.tape c.head) with
      | none => some (q, c.tape c.head)
      | some (w, d, target) => firstQuery P fuel
          ⟨target, move d c.head, fun p => if p = c.head then w else c.tape p⟩

noncomputable def partialBound {n : Nat} [NeZero n] (bound : Nat)
    (P : PartialMachine n) : Bool :=
  partialHaltsWithin P bound initial || checkNonhalting (haltCompletion P)

theorem partialBound_sound {n : Nat} [NeZero n] (bound : Nat)
    (P : PartialMachine n) (h : partialBound bound P = true)
    (M : Machine n) (hm : Extends M P) (k : Nat) (hk : HaltsIn M k) : k ≤ bound := by
  simp only [partialBound, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨j, hj, hh⟩ := partialHaltsWithin_sound P M hm bound initial h
    have := haltsFrom_unique M j k initial hh hk
    omega
  · exact False.elim (haltCompletion_neverHalts P M hm initial
      (checkNonhalting_sound _ h) k hk)

end SchneewolfMath.BusyBeaver
