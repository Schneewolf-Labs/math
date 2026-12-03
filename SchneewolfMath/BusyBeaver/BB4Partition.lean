import SchneewolfMath.BusyBeaver.PackedCertificates

namespace SchneewolfMath.BusyBeaver

/-- A checked subtree can be stored independently of its place in the tree. -/
structure VerifiedSubtree4 where
  fuel : Nat
  introduced : Nat
  first : Bool
  seed : PartialMachine 4
  bound : SubtreeBound4 fuel introduced first seed

inductive SubtreeDB4 where
  | empty
  | node (key : Nat) (value : VerifiedSubtree4) (left right : SubtreeDB4)

def SubtreeDB4.lookup : SubtreeDB4 → Nat → Option VerifiedSubtree4
  | .empty, _ => none
  | .node key value left right, k =>
    if k = key then some value else if k < key then left.lookup k else right.lookup k

noncomputable def samePartial4 (P Q : PartialMachine 4) : Bool :=
  every (fun qb => decide (P qb.1 qb.2 = Q qb.1 qb.2)) (allCells 4)

theorem samePartial4_eq (P Q : PartialMachine 4) (h : samePartial4 P Q = true) : P = Q := by
  funext q b
  exact of_decide_eq_true (every_sound _ _ h (q,b) (allCells_pending q b rfl))

/-- A lookup key is only an index: every state table and tree parameter is checked. -/
noncomputable def subtreeHit4 (db : SubtreeDB4) (fuel introduced : Nat)
    (first : Bool) (P : PartialMachine 4) : Bool :=
  match db.lookup (partialKey4 P) with
  | none => false
  | some v => decide (fuel = v.fuel ∧ introduced = v.introduced ∧ first = v.first) &&
      samePartial4 P v.seed

theorem subtreeHit4_sound (db : SubtreeDB4) (fuel introduced : Nat)
    (first : Bool) (P : PartialMachine 4)
    (h : subtreeHit4 db fuel introduced first P = true) : SubtreeBound4 fuel introduced first P := by
  unfold subtreeHit4 at h
  cases e : db.lookup (partialKey4 P) with
  | none => simp [e] at h
  | some v =>
    simp only [e, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hf,hi,hfirst⟩,hp⟩ := h
    have hp := samePartial4_eq P v.seed hp
    rw [hf,hi,hfirst,hp]
    exact v.bound

/-- Reassemble any partition into certified subtrees. Missing or mismatched
pieces fail the Boolean check; no frontier completeness assumption is trusted. -/
noncomputable def checkPartition4 (db : SubtreeDB4) :
    Nat → Nat → Bool → PartialMachine 4 → Bool
  | 0, introduced, first, P => subtreeHit4 db 0 introduced first P
  | fuel+1, introduced, first, P =>
    if subtreeHit4 db (fuel+1) introduced first P then true else
    match firstQuery P 107 initial with
    | none => false
    | some (q,b) => if fuel = 0 then true else
      every (fun a => checkPartition4 db fuel (nextIntroduced introduced a) false (defineAction P q b a))
        (slimLiveActions 4 introduced first)

theorem checkPartition4_sound (db : SubtreeDB4) (fuel introduced : Nat)
    (first : Bool) (P : PartialMachine 4)
    (h : checkPartition4 db fuel introduced first P = true) : SubtreeBound4 fuel introduced first P := by
  intro Q path
  induction path with
  | @stop fuel introduced first P query =>
    have hit : subtreeHit4 db fuel introduced first P = true := by
      cases fuel with
      | zero => exact h
      | succ fuel =>
        by_cases hh : subtreeHit4 db (fuel+1) introduced first P = true
        · exact hh
        · simp [checkPartition4,hh,query] at h
    exact subtreeHit4_sound db _ _ _ P hit P (.stop query)
  | halt query => exact query_halt_leafBound _ _ _ query
  | @live fuel introduced first P q b a Q hf query ha child ih =>
    by_cases hit : subtreeHit4 db (fuel+1) introduced first P = true
    · exact subtreeHit4_sound db _ _ _ P hit Q (.live hf query ha child)
    · simp only [checkPartition4,hit,Bool.false_eq_true,↓reduceIte,query,hf] at h
      exact ih (every_sound _ _ h _ ha)

end SchneewolfMath.BusyBeaver
