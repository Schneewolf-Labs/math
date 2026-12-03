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

end SchneewolfMath.BusyBeaver
