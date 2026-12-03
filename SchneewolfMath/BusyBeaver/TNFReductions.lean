import SchneewolfMath.BusyBeaver.Reductions
import SchneewolfMath.BusyBeaver.TNF

namespace SchneewolfMath.BusyBeaver

/-- Every defined source and live target is among the introduced labels. -/
def UsesStates {n : Nat} (P : PartialMachine n) (introduced : Nat) : Prop :=
  ∀ q b a, P q b = some a →
    q.val < introduced ∧ ∀ r, a.2.2 = some r → r.val < introduced

theorem usesStates_empty {n : Nat} (introduced : Nat) :
    UsesStates (emptyPartial : PartialMachine n) introduced := by
  intro q b a h
  cases h

/-- Renaming only as-yet-unintroduced states preserves the already fixed table. -/
theorem rename_extends {n : Nat} (P : PartialMachine n) (introduced : Nat)
    (used : UsesStates P introduced) (σ : StatePerm n)
    (fixed : ∀ q : Fin n, q.val < introduced → σ.toFun q = q)
    (M : Machine n) (hm : Extends M P) : Extends (renameMachine σ M) P := by
  intro q b a ha
  obtain ⟨hq, ht⟩ := used q b a ha
  rw [renameMachine, σ.inv_eq_of_fixed q (fixed q hq), hm q b a ha]
  rcases a with ⟨w, d, target⟩
  cases target with
  | none => rfl
  | some r => simp [renameAction, fixed r (ht r rfl)]

theorem usesStates_defineAction {n : Nat} (P : PartialMachine n)
    (introduced next : Nat) (used : UsesStates P introduced) (hnext : introduced ≤ next)
    (q : Fin n) (b : Bool) (a : Action n) (hq : q.val < next)
    (ht : ∀ r, a.2.2 = some r → r.val < next) :
    UsesStates (defineAction P q b a) next := by
  intro r s c hc
  unfold defineAction at hc
  split at hc
  · obtain ⟨rfl, rfl⟩ := ‹r = q ∧ s = b›
    cases Option.some.inj hc
    exact ⟨hq, ht⟩
  · obtain ⟨hr, hh⟩ := used r s c hc
    exact ⟨Nat.lt_of_lt_of_le hr hnext, fun t h => Nat.lt_of_lt_of_le (hh t h) hnext⟩

theorem firstQuery_usesStates {n : Nat} (P : PartialMachine n) (introduced : Nat)
    (used : UsesStates P introduced) (fuel : Nat) (c : Config n)
    (hc : ∀ r, c.state = some r → r.val < introduced)
    (q : Fin n) (b : Bool) (hq : firstQuery P fuel c = some (q, b)) :
    q.val < introduced ∧ P q b = none := by
  induction fuel generalizing c with
  | zero => simp [firstQuery] at hq
  | succ fuel ih =>
    cases hs : c.state with
    | none => simp [firstQuery, hs] at hq
    | some r =>
      cases hp : P r (c.tape c.head) with
      | none =>
        simp only [firstQuery, hs, hp, Option.some.injEq, Prod.mk.injEq] at hq
        rcases hq with ⟨rfl, rfl⟩
        exact ⟨hc r hs, hp⟩
      | some a =>
        exact ih _ (used r _ a hp).2 (by simpa only [firstQuery, hs, hp] using hq)

/-- The evolving TNF renaming step. A live target may always be renamed into
0..introduced, while preserving the partial table, the query source, and every
exact blank-start runtime. Previous introduced labels are fixed pointwise.
The introduced-state count becomes max(introduced, renamed target+1), exactly
as in the slim tree; an old target does not consume a new label. -/
theorem tnf_introduce {n : Nat} [NeZero n] (P : PartialMachine n) (introduced : Nat)
    (positive : 0 < introduced) (used : UsesStates P introduced)
    (M : Machine n) (hm : Extends M P) (q : Fin n) (b : Bool)
    (hq : q.val < introduced) (w : Bool) (d : Dir) (target : Fin n)
    (ha : M q b = (w, d, some target)) :
    ∃ σ : StatePerm n,
      (∀ r : Fin n, r.val < introduced → σ.toFun r = r) ∧
      (σ.toFun target).val ≤ introduced ∧
      (∀ k, HaltsIn (renameMachine σ M) k ↔ HaltsIn M k) ∧
      Extends (renameMachine σ M)
        (defineAction P q b (w, d, some (σ.toFun target))) ∧
      UsesStates (defineAction P q b (w, d, some (σ.toFun target)))
        (max introduced ((σ.toFun target).val + 1)) := by
  obtain ⟨σ, fixed, ht⟩ := exists_introductionPerm introduced target
  have fixZero : σ.toFun 0 = 0 := fixed 0 (by simpa using positive)
  have he : Extends (renameMachine σ M) P := rename_extends P introduced used σ fixed M hm
  have heq : renameMachine σ M q b = (w, d, some (σ.toFun target)) := by
    simp [renameMachine, σ.inv_eq_of_fixed q (fixed q hq), ha, renameAction]
  refine ⟨σ, fixed, ht, rename_haltsIn σ fixZero M, ?_, ?_⟩
  · rw [← heq]
    exact extends_defineAction _ P he q b
  · apply usesStates_defineAction P introduced _ used (by omega) q b _ (by omega)
    intro r hr
    cases Option.some.inj hr
    omega

end SchneewolfMath.BusyBeaver
