import SchneewolfMath.Sat.Cnf

namespace SchneewolfMath.Sat

/-- A new clause and zero-based indices into the current clause database.
Each accepted clause is prepended to that database. -/
abbrev RupProof := List (Clause × List Nat)

def Lit.neg (l : Lit) : Lit := (l.1, !l.2)

/-- Plain structural lookup: invalid references fail closed. -/
def lookup : Cnf → Nat → Option Clause
  | [], _ => none
  | c :: _, 0 => some c
  | _ :: cs, i + 1 => lookup cs i

/-- Explicit recursion also avoids compiler-generated specialization declarations
from the standard library's optimized list helpers. -/
def hasLit (l : Lit) : Clause → Bool
  | [] => false
  | k :: ks => (l == k) || hasLit l ks

/-- Remove literals currently assumed false. -/
def residual : Clause → Clause → Clause
  | [], _ => []
  | l :: ls, falses =>
    if hasLit l falses then residual ls falses else l :: residual ls falses

/-- The hint list is the fuel. Only an empty residual clause accepts; a unit
residual adds the opposite literal to the false assumptions and consumes a hint.
Satisfied/nonunit hints are conservatively rejected unless already conflicting.
No search, mutation, or well-founded recursion is used. -/
def propagate (db : Cnf) : Clause → List Nat → Bool
  | _, [] => false
  | falses, i :: hints =>
    match lookup db i with
    | none => false
    | some c =>
      match residual c falses with
      | [] => true
      | [l] => propagate db (l.neg :: falses) hints
      | _ => false

/-- Validate each RUP addition, ending with an explicitly checked empty clause.
An empty proof is rejected, as are trailing steps after the empty clause. -/
def checkRup (db : Cnf) : RupProof → Bool
  | [] => false
  | (c, hints) :: steps =>
    propagate db c hints &&
      if c.isEmpty then steps.isEmpty else checkRup (c :: db) steps

private def FalseOn (a : Assignment) (falses : Clause) : Prop :=
  ∀ l ∈ falses, ¬ Lit.Holds a l

private theorem lookup_mem (db : Cnf) (i : Nat) (c : Clause)
    (h : lookup db i = some c) : c ∈ db := by
  induction db generalizing i with
  | nil => simp [lookup] at h
  | cons d ds ih =>
    cases i with
    | zero => simp [lookup] at h; subst c; exact List.mem_cons_self
    | succ i => exact List.mem_cons_of_mem d (ih i h)

private theorem hasLit_true (l : Lit) (c : Clause) : hasLit l c = true ↔ l ∈ c := by
  induction c with
  | nil => simp [hasLit]
  | cons k ks ih => simp [hasLit, ih]

private theorem residual_holds (a : Assignment) (c falses : Clause)
    (hf : FalseOn a falses) (hc : Clause.Holds a c) :
    Clause.Holds a (residual c falses) := by
  induction c with
  | nil => exact hc
  | cons l ls ih =>
    obtain ⟨k, hk, ha⟩ := hc
    rcases List.mem_cons.mp hk with rfl | hk
    · have hn : hasLit k falses = false := by
        cases he : hasLit k falses with
        | false => rfl
        | true => exact False.elim (hf k ((hasLit_true k falses).mp he) ha)
      exact ⟨k, by simp [residual, hn], ha⟩
    · obtain ⟨k, hk, ha⟩ := ih ⟨k, hk, ha⟩
      refine ⟨k, ?_, ha⟩
      simp only [residual]
      split
      · exact hk
      · exact List.mem_cons_of_mem l hk

private theorem neg_false (a : Assignment) (l : Lit) (h : Lit.Holds a l) :
    ¬ Lit.Holds a l.neg := by
  simp only [Lit.Holds, Lit.neg] at *
  rw [h]
  cases l.2 <;> decide

private theorem propagate_sound (db : Cnf) (a : Assignment)
    (hd : satisfies a db) (hints : List Nat) :
    ∀ falses, FalseOn a falses → propagate db falses hints = true → False := by
  induction hints with
  | nil => intro f hf h; simp [propagate] at h
  | cons i hints ih =>
    intro f hf h
    cases he : lookup db i with
    | none => simp [propagate, he] at h
    | some c =>
      have hc := residual_holds a c f hf (hd c (lookup_mem db i c he))
      cases hr : residual c f with
      | nil => simp [hr, Clause.Holds] at hc
      | cons l ls =>
        cases ls with
        | nil =>
          have hl : Lit.Holds a l := by simpa [hr, Clause.Holds] using hc
          apply ih (l.neg :: f) ?_ (by simpa [propagate, he, hr] using h)
          intro k hk
          rcases List.mem_cons.mp hk with rfl | hk
          · exact neg_false a l hl
          · exact hf k hk
        | cons m ms => simp [propagate, he, hr] at h

private theorem rup_entails (db : Cnf) (c : Clause) (hints : List Nat)
    (h : propagate db c hints = true) (a : Assignment) (ha : satisfies a db) :
    Clause.Holds a c := by
  apply Classical.byContradiction
  intro hn
  exact propagate_sound db a ha hints c (fun l hl ht => hn ⟨l, hl, ht⟩) h

/-- Every accepted RUP refutation rules out every Boolean assignment. -/
theorem checkRup_sound (c : Cnf) (proof : RupProof) :
    checkRup c proof = true → c.Unsat := by
  induction proof generalizing c with
  | nil => intro h; simp [checkRup] at h
  | cons step steps ih =>
    rcases step with ⟨clause, hints⟩
    intro h a ha
    simp only [checkRup, Bool.and_eq_true] at h
    have hc := rup_entails c clause hints h.1 a ha
    cases clause with
    | nil => simp [Clause.Holds] at hc
    | cons l ls =>
      have hs : checkRup ((l :: ls) :: c) steps = true := by simpa using h.2
      apply ih _ hs a
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact hc
      · exact ha d hd

end SchneewolfMath.Sat
