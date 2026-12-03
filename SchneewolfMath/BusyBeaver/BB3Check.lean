import SchneewolfMath.BusyBeaver.BB3Certificates
import SchneewolfMath.BusyBeaver.Champions

set_option maxHeartbeats 0
set_option maxRecDepth 10000

namespace SchneewolfMath.BusyBeaver

/-- All 16 actions, including all four halting write/move choices. -/
def actions3 : List (Action 3) := [
  (false, .L, none), (false, .L, some 0), (false, .L, some 1), (false, .L, some 2),
  (false, .R, none), (false, .R, some 0), (false, .R, some 1), (false, .R, some 2),
  (true, .L, none), (true, .L, some 0), (true, .L, some 1), (true, .L, some 2),
  (true, .R, none), (true, .R, some 0), (true, .R, some 1), (true, .R, some 2)]

theorem fin3_cases (q : Fin 3) : q = 0 ∨ q = 1 ∨ q = 2 := by
  have h := q.isLt
  have hq : q.val = 0 ∨ q.val = 1 ∨ q.val = 2 := by omega
  rcases hq with hq | hq | hq
  · exact Or.inl (Fin.ext hq)
  · exact Or.inr (Or.inl (Fin.ext hq))
  · exact Or.inr (Or.inr (Fin.ext hq))

theorem actions3_complete (a : Action 3) : a ∈ actions3 := by
  rcases a with ⟨w, d, q⟩
  cases q with
  | none => cases w <;> cases d <;> simp [actions3]
  | some q =>
    rcases fin3_cases q with rfl | rfl | rfl <;> cases w <;> cases d <;> simp [actions3]

/-- The key only selects untrusted data; collisions cannot make the checker unsound. -/
def actionKey3 : Option (Action 3) → Nat
  | none => 0
  | some (w, d, q) =>
    1 + ((if w then 2 else 0) + (match d with | .L => 0 | .R => 1)) * 4 +
      (match q with | none => 0 | some q => q.val + 1)

def partialKey3 (P : PartialMachine 3) : Nat :=
  actionKey3 (P 0 false) + 17 * (actionKey3 (P 0 true) +
  17 * (actionKey3 (P 1 false) + 17 * (actionKey3 (P 1 true) +
  17 * (actionKey3 (P 2 false) + 17 * actionKey3 (P 2 true)))))

/-- Materialize the six entries before certificate checking, so repeated
abstract transitions do not traverse a chain of partial-table updates. -/
def completion3 (P : PartialMachine 3) : Machine 3 :=
  let a := haltCompletion P 0 false
  let b := haltCompletion P 0 true
  let c := haltCompletion P 1 false
  let d := haltCompletion P 1 true
  let e := haltCompletion P 2 false
  let f := haltCompletion P 2 true
  fun q s => if q.val = 0 then (if s then b else a)
    else if q.val = 1 then (if s then d else c) else (if s then f else e)

theorem completion3_eq (P : PartialMachine 3) : completion3 P = haltCompletion P := by
  funext q s
  rcases fin3_cases q with rfl | rfl | rfl <;> cases s <;> rfl

/-- A complete table with no halting targets cannot halt, on any tape. -/
def allLive3 (M : Machine 3) : Bool :=
  (M 0 false).2.2.isSome && (M 0 true).2.2.isSome &&
  (M 1 false).2.2.isSome && (M 1 true).2.2.isSome &&
  (M 2 false).2.2.isSome && (M 2 true).2.2.isSome

theorem allLive3_neverHalts (M : Machine 3) (h : allLive3 M = true)
    (c : Config 3) (hc : c.state ≠ none) : ∀ k, ¬ HaltsFrom M k c := by
  have live : ∀ q b, (M q b).2.2 ≠ none := by
    intro q b
    have hh : (M q b).2.2.isSome = true := by
      rcases fin3_cases q with rfl | rfl | rfl <;> cases b <;> simp_all [allLive3]
    intro hn
    simp [hn] at hh
  apply invariant_neverHalts M (fun c => c.state ≠ none)
  · intro c hc; exact hc
  · intro c d hc hs
    cases hq : c.state with
    | none => exact False.elim (hc hq)
    | some q =>
      simp only [step, hq, Option.some.injEq] at hs
      rw [← hs]
      exact live q (c.tape c.head)
  · exact hc

noncomputable def partialBound3 (P : PartialMachine 3) : Bool :=
  if allLive3 (completion3 P) then true
  else if partialHaltsWithin P 21 initial then true
  else if (firstQuery P 21 initial).isSome then false
  else checkNonhalting (completion3 P) ||
    checkNGram (completion3 P) (bb3Certificates.lookup (partialKey3 P))

theorem partialBound3_sound (P : PartialMachine 3) (h : partialBound3 P = true)
    (M : Machine 3) (hm : Extends M P) (k : Nat) (hk : HaltsIn M k) : k ≤ 21 := by
  unfold partialBound3 at h
  by_cases hl : allLive3 (completion3 P) = true
  · have hn := allLive3_neverHalts (completion3 P) hl initial (by simp [initial])
    rw [completion3_eq] at hn
    exact False.elim (haltCompletion_neverHalts P M hm initial hn k hk)
  simp only [hl, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · obtain ⟨j, hj, hh⟩ := partialHaltsWithin_sound P M hm 21 initial ‹_ = true›
    have := haltsFrom_unique M j k initial hh hk
    omega
  · split at h
    · contradiction
    · simp only [Bool.or_eq_true, completion3_eq] at h
      rcases h with h | h
      · exact False.elim (haltCompletion_neverHalts P M hm initial
          (checkNonhalting_sound _ h) k hk)
      · exact False.elim (haltCompletion_neverHalts P M hm initial
          (checkNGram_neverHalts _ _ h) k hk)

noncomputable def checkAll3 : Bool :=
  checkTree actions3 partialBound3 (fun P => firstQuery P 21 initial) 6 emptyPartial

theorem checkAll3_sound (h : checkAll3 = true) :
    ∀ (M : Machine 3) (k : Nat), HaltsIn M k → k ≤ 21 :=
  checkTree_complete_coverage actions3 actions3_complete partialBound3
    (fun P => firstQuery P 21 initial) (fun M => ∀ k, HaltsIn M k → k ≤ 21)
    partialBound3_sound 6 h

/-- A complete first-transition branch; used to split kernel computation. -/
noncomputable def checkFirst3 (a : Action 3) : Bool :=
  checkTree actions3 partialBound3 (fun P => firstQuery P 21 initial) 5
    (defineAction emptyPartial 0 false a)

/-- One child of a TNF node. A node without a query must pass its own leaf check. -/
noncomputable def checkChild3 (fuel : Nat) (P : PartialMachine 3) (a : Action 3) : Bool :=
  match firstQuery P 21 initial with
  | none => partialBound3 P
  | some (q, b) =>
    checkTree actions3 partialBound3 (fun P => firstQuery P 21 initial) fuel
      (defineAction P q b a)

/-- Splitting computation does not weaken the parent check: all 16 children
are required, and a missing query still requires a successful leaf check. -/
theorem checkTree3_of_children (fuel : Nat) (P : PartialMachine 3)
    (h : every (checkChild3 fuel P) actions3 = true) :
    checkTree actions3 partialBound3 (fun P => firstQuery P 21 initial)
      (fuel + 1) P = true := by
  rw [checkTree]
  split
  · rfl
  · cases hq : firstQuery P 21 initial with
    | none =>
      have hp := every_sound _ actions3 h (false, .L, none) (by simp [actions3])
      simp only [checkChild3, hq] at hp
      contradiction
    | some qb =>
      rcases qb with ⟨q, b⟩
      unfold checkChild3 at h
      simpa only [hq] using h

/-- A second-transition branch, independently reduced in a generated module. -/
noncomputable def checkSecond3 (a b : Action 3) : Bool :=
  checkChild3 4 (defineAction emptyPartial 0 false a) b

theorem checkFirst3_of_second (a : Action 3)
    (h : every (checkSecond3 a) actions3 = true) : checkFirst3 a = true :=
  checkTree3_of_children 4 (defineAction emptyPartial 0 false a) h

/-- A third-transition branch for the larger second-transition subtrees. -/
noncomputable def checkThird3 (a b c : Action 3) : Bool :=
  let P := defineAction emptyPartial 0 false a
  match firstQuery P 21 initial with
  | none => partialBound3 P
  | some (q, s) => checkChild3 3 (defineAction P q s b) c

theorem checkSecond3_of_third (a b : Action 3)
    (h : every (checkThird3 a b) actions3 = true) : checkSecond3 a b = true := by
  unfold checkSecond3 checkChild3
  cases hq : firstQuery (defineAction emptyPartial 0 false a) 21 initial with
  | none =>
    have hp := every_sound _ actions3 h (false, .L, none) (by simp [actions3])
    simpa only [checkThird3, hq] using hp
  | some qs =>
    rcases qs with ⟨q, s⟩
    apply checkTree3_of_children
    unfold checkThird3 at h
    simpa only [hq] using h

/-- Assemble Boolean checks without reducing their proofs again. -/
theorem and_true_of {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  subst ha; subst hb; rfl

end SchneewolfMath.BusyBeaver
