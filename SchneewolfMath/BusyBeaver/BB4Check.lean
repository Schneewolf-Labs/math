import SchneewolfMath.BusyBeaver.SlimTNF
import SchneewolfMath.BusyBeaver.GhostNGram
import SchneewolfMath.BusyBeaver.BB4Hard

namespace SchneewolfMath.BusyBeaver

instance : DecidableEq Dir := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

theorem fin4_cases (q : Fin 4) : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by
  have h := q.isLt
  have hv : q.val = 0 ∨ q.val = 1 ∨ q.val = 2 ∨ q.val = 3 := by omega
  rcases hv with h | h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))

/-- Check every live entry of a known nonhalter. No assumption is made about
its halting entries; nonhalting proves that they are never executed. -/
noncomputable def liveAgreement4 (P : PartialMachine 4) (H : Machine 4) : Bool :=
  every (fun qb => if (H qb.1 qb.2).2.2 = none then true
    else decide (P qb.1 qb.2 = some (H qb.1 qb.2))) (allCells 4)

theorem liveAgreement4_neverHalts (P : PartialMachine 4) (H : Machine 4)
    (h : liveAgreement4 P H = true) (hn : ∀ k, ¬ HaltsIn H k)
    (M : Machine 4) (hm : Extends M P) : ∀ k, ¬ HaltsIn M k := by
  apply neverHalts_transfer H M _ initial hn
  intro q b live
  have mem : (q, b) ∈ allCells 4 := allCells_pending q b rfl
  have hh := every_sound _ _ h (q,b) mem
  simp only [live, ↓reduceIte, decide_eq_true_eq] at hh
  exact hm q b (H q b) hh

/-- Remove exactly the halting entries from a known nonhalter. -/
noncomputable def livePartial {n : Nat} (H : Machine n) : PartialMachine n :=
  fun q b => if (H q b).2.2 = none then none else some (H q b)

theorem livePartial_neverHalts {n : Nat} [NeZero n] (H : Machine n)
    (hn : ∀ k, ¬ HaltsIn H k) (M : Machine n) (hm : Extends M (livePartial H)) :
    ∀ k, ¬ HaltsIn M k := by
  apply neverHalts_transfer H M _ initial hn
  intro q b live
  exact hm q b (H q b) (by simp [livePartial, live])

theorem m1_leaf_neverHalts (M : Machine 4) (hm : Extends M (livePartial BB4Hard.M1)) :
    ∀ k, ¬ HaltsIn M k := livePartial_neverHalts _ BB4Hard.m1_nonhalting M hm

theorem m2_leaf_neverHalts (M : Machine 4) (hm : Extends M (livePartial BB4Hard.M2)) :
    ∀ k, ¬ HaltsIn M k := livePartial_neverHalts _ BB4Hard.m2_nonhalting M hm

theorem m1_leaf_missing (q : Fin 4) (b : Bool) :
    livePartial BB4Hard.M1 q b = none ↔ q = 2 ∧ b = false := by
  rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;>
    decide +kernel

theorem m2_leaf_missing (q : Fin 4) (b : Bool) :
    livePartial BB4Hard.M2 q b = none ↔ q = 3 ∧ b = false := by
  rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;>
    decide +kernel

noncomputable def completion4 (P : PartialMachine 4) : Machine 4 :=
  let a := haltCompletion P 0 false; let b := haltCompletion P 0 true
  let c := haltCompletion P 1 false; let d := haltCompletion P 1 true
  let e := haltCompletion P 2 false; let f := haltCompletion P 2 true
  let g := haltCompletion P 3 false; let h := haltCompletion P 3 true
  fun q s => if q.val = 0 then (if s then b else a)
    else if q.val = 1 then (if s then d else c)
    else if q.val = 2 then (if s then f else e) else (if s then h else g)

theorem completion4_eq (P : PartialMachine 4) : completion4 P = haltCompletion P := by
  funext q b
  rcases fin4_cases q with rfl | rfl | rfl | rfl <;> cases b <;> rfl

def actionKey4 : Option (Action 4) → Nat
  | none => 0
  | some (w,d,q) => 1 + ((if w then 2 else 0) + (match d with | .L => 0 | .R => 1)) * 5 +
      (match q with | none => 0 | some q => q.val + 1)

def partialKey4 (P : PartialMachine 4) : Nat :=
  actionKey4 (P 0 false) + 21 * (actionKey4 (P 0 true) +
  21 * (actionKey4 (P 1 false) + 21 * (actionKey4 (P 1 true) +
  21 * (actionKey4 (P 2 false) + 21 * (actionKey4 (P 2 true) +
  21 * (actionKey4 (P 3 false) + 21 * actionKey4 (P 3 true)))))))

/-- Each expensive certificate is checked in its own declaration before the
tree check. The proof is never evaluated by the tree's Boolean reduction. -/
structure VerifiedNonhalting4 where
  machine : Machine 4
  neverHalts : ∀ k, ¬ HaltsIn machine k

inductive CertificateDB4 where
  | empty
  | node (key : Nat) (value : VerifiedNonhalting4) (left right : CertificateDB4)

def CertificateDB4.lookup : CertificateDB4 → Nat → Option VerifiedNonhalting4
  | .empty, _ => none
  | .node key value left right, k =>
    if k = key then some value else if k < key then left.lookup k else right.lookup k

noncomputable def leafCheck4 (db : CertificateDB4) (P : PartialMachine 4) : Bool :=
  match db.lookup (partialKey4 P) with
  | none => checkNonhalting (completion4 P)
  | some v => liveAgreement4 P v.machine

def LeafBound4 (P : PartialMachine 4) : Prop :=
  ∀ M, Extends M P → ∀ k, HaltsIn M k → k ≤ 107

theorem leafCheck4_sound (db : CertificateDB4) (P : PartialMachine 4)
    (h : leafCheck4 db P = true) : LeafBound4 P := by
  intro M hm k hk
  unfold leafCheck4 at h
  cases he : db.lookup (partialKey4 P) with
  | none =>
    rw [he] at h
    have hn := checkNonhalting_sound _ h
    rw [completion4_eq] at hn
    exact False.elim (haltCompletion_neverHalts P M hm initial hn k hk)
  | some v => exact False.elim (liveAgreement4_neverHalts P v.machine (by simpa [he] using h)
      v.neverHalts M hm k hk)


theorem firstQuery_undefined {n : Nat} (P : PartialMachine n) (fuel : Nat)
    (c : Config n) (q : Fin n) (b : Bool) (h : firstQuery P fuel c = some (q,b)) : P q b = none := by
  induction fuel generalizing c with
  | zero => simp [firstQuery] at h
  | succ fuel ih =>
    cases hs : c.state with
    | none => simp [firstQuery, hs] at h
    | some r =>
      cases hp : P r (c.tape c.head) with
      | none =>
        simp only [firstQuery, hs, hp, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact hp
      | some a => exact ih _ (by simpa only [firstQuery, hs, hp] using h)

theorem extends_before_define {n : Nat} (P : PartialMachine n) (q : Fin n) (b : Bool)
    (a : Action n) (missing : P q b = none) (M : Machine n)
    (hm : Extends M (defineAction P q b a)) : Extends M P := by
  intro r s c hc
  have hne : ¬ (r = q ∧ s = b) := by
    intro he
    obtain ⟨rfl,rfl⟩ := he
    simp [missing] at hc
  exact hm r s c (by simpa [defineAction, hne] using hc)

theorem firstQuery_haltWithin {n : Nat} (P : PartialMachine n) (M : Machine n)
    (hm : Extends M P) (q : Fin n) (b : Bool) (halt : (M q b).2.2 = none)
    (fuel : Nat) (c : Config n) (query : firstQuery P fuel c = some (q,b)) :
    ∃ j, j ≤ fuel ∧ HaltsFrom M j c := by
  induction fuel generalizing c with
  | zero => simp [firstQuery] at query
  | succ fuel ih =>
    cases hs : c.state with
    | none => simp [firstQuery, hs] at query
    | some r =>
      cases hp : P r (c.tape c.head) with
      | none =>
        simp only [firstQuery, hs, hp, Option.some.injEq, Prod.mk.injEq] at query
        obtain ⟨rfl,rfl⟩ := query
        exact ⟨1, by omega, by simp [HaltsFrom, step, hs, halt]⟩
      | some a =>
        obtain ⟨j,hj,hh⟩ := ih _ (by simpa only [firstQuery, hs, hp] using query)
        exact ⟨j+1, by omega, by simpa only [HaltsFrom, step, hs, hm r _ a hp] using hh⟩

theorem query_halt_leafBound (P : PartialMachine 4) (q : Fin 4) (b : Bool)
    (query : firstQuery P 107 initial = some (q,b)) :
    LeafBound4 (defineAction P q b (true,.R,none)) := by
  intro M hm k hk
  have missing := firstQuery_undefined P 107 initial q b query
  have old := extends_before_define P q b _ missing M hm
  have halt : M q b = (true,.R,none) := hm q b _ (by simp [defineAction])
  obtain ⟨j,hj,hh⟩ := firstQuery_haltWithin P M old q b (by simp [halt]) 107 initial query
  have := haltsFrom_unique M j k initial hh hk
  omega

/-- Halting children are discharged symbolically using the query budget. -/
noncomputable def checkLiveTree4 (db : CertificateDB4) :
    Nat → Nat → Bool → PartialMachine 4 → Bool
  | 0, _, _, P => leafCheck4 db P
  | fuel + 1, introduced, first, P => if leafCheck4 db P then true else match firstQuery P 107 initial with
    | none => false
    | some (q,b) => if fuel = 0 then true else
      every (fun a => checkLiveTree4 db fuel (nextIntroduced introduced a) false (defineAction P q b a))
        (slimLiveActions 4 introduced first)

def SubtreeBound4 (fuel introduced : Nat) (first : Bool) (P : PartialMachine 4) : Prop :=
  ∀ Q, SlimLeaf 107 fuel introduced first P Q → LeafBound4 Q

theorem slimLeaf_extends {n : Nat} [NeZero n] {bound fuel introduced : Nat} {first : Bool}
    {P Q : PartialMachine n} (path : SlimLeaf bound fuel introduced first P Q)
    (M : Machine n) (hm : Extends M Q) : Extends M P := by
  induction path with
  | stop query => exact hm
  | halt query => exact extends_before_define _ _ _ _ (firstQuery_undefined _ _ _ _ _ query) M hm
  | live hf query ha child ih =>
    exact extends_before_define _ _ _ _ (firstQuery_undefined _ _ _ _ _ query) M (ih hm)

theorem checkLiveTree4_sound (db : CertificateDB4) (fuel introduced : Nat)
    (first : Bool) (P : PartialMachine 4) (h : checkLiveTree4 db fuel introduced first P = true) :
    SubtreeBound4 fuel introduced first P := by
  intro Q path
  induction path with
  | @stop fuel introduced first P query =>
    apply leafCheck4_sound db P
    cases fuel with
    | zero => exact h
    | succ fuel =>
      by_cases early : leafCheck4 db P = true
      · exact early
      · simp [checkLiveTree4, early, query] at h
  | halt query => exact query_halt_leafBound _ _ _ query
  | @live fuel introduced first P q b a Q hf query ha child ih =>
    by_cases early : leafCheck4 db P = true
    · intro M hm k hk
      exact leafCheck4_sound db P early M
        (slimLeaf_extends (.live hf query ha child) M hm) k hk
    · simp only [checkLiveTree4, early, Bool.false_eq_true, ↓reduceIte, query, hf] at h
      exact ih (every_sound _ _ h _ ha)

theorem subtree4_of_children (fuel introduced : Nat) (first : Bool) (P : PartialMachine 4)
    (stop : firstQuery P 107 initial = none → LeafBound4 P)
    (live : ∀ q b, firstQuery P 107 initial = some (q,b) → fuel ≠ 0 →
      ∀ a ∈ slimLiveActions 4 introduced first,
        SubtreeBound4 fuel (nextIntroduced introduced a) false (defineAction P q b a)) :
    SubtreeBound4 (fuel+1) introduced first P := by
  intro Q path
  cases path with
  | stop query => exact stop query
  | halt query => exact query_halt_leafBound _ _ _ query
  | live hf query ha child => exact live _ _ query hf _ ha Q child

theorem subtree4_upper (h : SubtreeBound4 8 1 true emptyPartial) :
    ∀ (M : Machine 4) (k : Nat), HaltsIn M k → k ≤ 107 := by
  intro M k hk
  rcases tnf4_coverage M with hn | ⟨N,Q,path,he,eq⟩
  · exact False.elim (hn k hk)
  · exact h Q path N he k ((eq k).mpr hk)


theorem every_append_true {α : Type} (f : α → Bool) (xs ys : List α)
    (hx : every f xs = true) (hy : every f ys = true) : every f (xs ++ ys) = true := by
  induction xs with
  | nil => exact hy
  | cons a xs ih =>
    simp only [every, Bool.and_eq_true] at hx
    simp only [List.cons_append, every, Bool.and_eq_true]
    exact ⟨hx.1, ih hx.2⟩

theorem ghost_closed_node {n : Nat} (f : GhostNGram.Local n → Bool)
    (a : GhostNGram.Local n) (l r : GhostNGram.LocalTree n)
    (ha : f a = true) (hl : every f l.values = true) (hr : every f r.values = true) :
    every f (GhostNGram.LocalTree.node a l r).values = true := by
  simp only [GhostNGram.LocalTree.values, every, Bool.and_eq_true]
  exact ⟨ha, every_append_true f _ _ hl hr⟩

theorem ghost_check_of_parts {n : Nat} [NeZero n] (M : Machine n)
    (S : GhostNGram.Certificate n) (width : Nat)
    (hi : (GhostNGram.hasLocal S 0 0 (GhostNGram.window (width+1) (fun _ => 0))
      (GhostNGram.window (width+1) (fun _ => 0)) &&
      decide (GhostNGram.window (width+1) (fun _ => 0) ∈ S.left) &&
      decide (GhostNGram.window (width+1) (fun _ => 0) ∈ S.right)) = true)
    (hc : GhostNGram.checkClosed M S width = true) : GhostNGram.check M S width = true := by
  change (_ && _) = true
  simp only [Bool.and_eq_true] at hi ⊢
  exact ⟨hi,hc⟩

end SchneewolfMath.BusyBeaver
