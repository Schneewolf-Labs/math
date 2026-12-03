import SchneewolfMath.BusyBeaver.TNFReductions

namespace SchneewolfMath.BusyBeaver

/-!
Slim TNF coverage, generic in the state count. At each first undefined query,
keep one canonical halt and live targets among previously introduced states
plus the next new state. The first move is rightward. At the last undefined
entry all live completions are nonhalting and only the halt leaf remains.

The 4-state specialization uses budget 107 and eight instruction slots,
matching bb4_tnf2.py. Leaf verdicts are an independent input: a simulation
budget is never used as evidence of nonhalting. The assembly theorem supports
splitting at any action prefix without reducing the checked subtrees again.
-/

def CanonicalHalts {n : Nat} (M : Machine n) : Prop :=
  ∀ q b, (M q b).2.2 = none → M q b = (true, .R, none)

theorem canonicalHalt_canonical {n : Nat} (M : Machine n) : CanonicalHalts (canonicalHalt M) := by
  intro q b h
  by_cases ht : (M q b).2.2 = none
  · simp [canonicalHalt, ht]
  · simp [canonicalHalt, ht] at h

theorem rename_canonical {n : Nat} (σ : StatePerm n) (M : Machine n)
    (h : CanonicalHalts M) : CanonicalHalts (renameMachine σ M) := by
  intro q b ht
  have hn : (M (σ.invFun q) b).2.2 = none := by
    simpa [renameMachine, renameAction] using ht
  simp [renameMachine, h _ _ hn, renameAction]

theorem exists_normalized {n : Nat} [NeZero n] (M : Machine n) :
    ∃ N : Machine n, CanonicalHalts N ∧ (N 0 false).2.1 = .R ∧
      ∀ k, HaltsIn N k ↔ HaltsIn M k := by
  cases hd : (M 0 false).2.1 with
  | R =>
    refine ⟨canonicalHalt M, canonicalHalt_canonical M, ?_, canonicalHalt_haltsIn M⟩
    unfold canonicalHalt
    split <;> simp_all
  | L =>
    refine ⟨canonicalHalt (reflectMachine M), canonicalHalt_canonical _, ?_, ?_⟩
    · unfold canonicalHalt
      split <;> simp_all [reflectMachine, reflectDir]
    · intro k
      exact (canonicalHalt_haltsIn _ k).trans (reflect_haltsIn M k)

noncomputable def slimLiveActions (n introduced : Nat) (first : Bool) : List (Action n) :=
  [false, true].flatMap fun w =>
    (if first then [Dir.R] else [Dir.L, Dir.R]).flatMap fun d =>
      ((List.finRange n).filter (fun q => q.val ≤ introduced)).map (fun q => (w, d, some q))

theorem mem_slimLiveActions {n introduced : Nat} (first : Bool) (w : Bool) (d : Dir)
    (q : Fin n) (hq : q.val ≤ introduced) (hd : first = true → d = .R) :
    (w, d, some q) ∈ slimLiveActions n introduced first := by
  apply List.mem_flatMap.mpr
  refine ⟨w, by cases w <;> simp, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨d, ?_, ?_⟩
  · cases first
    · cases d <;> simp
    · simp [hd rfl]
  · apply List.mem_map.mpr
    refine ⟨q, ?_, rfl⟩
    simp [List.mem_filter, hq, List.finRange, List.mem_ofFn]

def nextIntroduced {n : Nat} (introduced : Nat) (a : Action n) : Nat :=
  match a.2.2 with
  | none => introduced
  | some q => max introduced (q.val + 1)

/-- Only the proof carries a list of missing cells. The executable tree carries
its remaining length; at length one, all live alternatives are all-live tables. -/
def Pending {n : Nat} (P : PartialMachine n) (cells : List (Fin n × Bool)) : Prop :=
  ∀ q b, P q b = none → (q, b) ∈ cells

theorem pending_define {n : Nat} (P : PartialMachine n) (cells : List (Fin n × Bool))
    (h : Pending P cells) (q : Fin n) (b : Bool) (a : Action n) :
    Pending (defineAction P q b a) (cells.erase (q, b)) := by
  intro r s hn
  have hne : (r, s) ≠ (q, b) := by
    intro he
    cases he
    simp [defineAction] at hn
  have hp : P r s = none := by
    simpa [defineAction, show ¬ (r = q ∧ s = b) from fun he => hne (Prod.ext he.1 he.2)] using hn
  exact (List.mem_erase_of_ne hne).mpr (h r s hp)

def DefinedLive {n : Nat} (P : PartialMachine n) : Prop :=
  ∀ q b a, P q b = some a → a.2.2 ≠ none

theorem definedLive_define {n : Nat} (P : PartialMachine n) (h : DefinedLive P)
    (q : Fin n) (b : Bool) (a : Action n) (ha : a.2.2 ≠ none) :
    DefinedLive (defineAction P q b a) := by
  intro r s c hc
  unfold defineAction at hc
  split at hc
  · cases Option.some.inj hc; exact ha
  · exact h r s c hc

theorem last_live_neverHalts {n : Nat} [NeZero n] (P : PartialMachine n)
    (cells : List (Fin n × Bool)) (pending : Pending P cells) (size : cells.length ≤ 1)
    (live : DefinedLive P) (q : Fin n) (b : Bool) (hq : P q b = none)
    (M : Machine n) (hm : Extends M P) (ha : (M q b).2.2 ≠ none) :
    ∀ k, ¬ HaltsIn M k := by
  apply allLive_neverHalts
  intro r s
  cases hp : P r s with
  | some a => rw [hm r s a hp]; exact live r s a hp
  | none =>
    have hmem := pending q b hq
    have hr := pending r s hp
    have hlen : cells.length = 1 := by
      have : 0 < cells.length := List.length_pos_of_mem hmem
      omega
    obtain ⟨cell, he⟩ := List.length_eq_one_iff.mp hlen
    have heq : (r, s) = (q, b) := by
      simpa [he] using (show (r, s) = cell from by simpa [he] using hr).trans
        (show (q, b) = cell from by simpa [he] using hmem).symm
    cases heq
    exact ha

noncomputable def checkSlimTree {n : Nat} [NeZero n] (bound : Nat) (leaf : PartialMachine n → Bool) :
    Nat → Nat → Bool → PartialMachine n → Bool
  | 0, _, _, P => if (firstQuery P bound initial).isNone then leaf P else false
  | fuel + 1, introduced, first, P =>
    match firstQuery P bound initial with
    | none => leaf P
    | some (q, b) =>
      leaf (defineAction P q b (true, .R, none)) &&
        (if fuel = 0 then true else
          every (fun a => checkSlimTree bound leaf fuel (nextIntroduced introduced a) false
            (defineAction P q b a)) (slimLiveActions n introduced first))


/-- Leaves of exactly the slim branching scheme. Halting children are terminal;
all live children at the last missing entry are omitted by all-live nonhalting. -/
inductive SlimLeaf {n : Nat} [NeZero n] (bound : Nat) :
    Nat → Nat → Bool → PartialMachine n → PartialMachine n → Prop where
  | stop {fuel introduced first P} (hq : firstQuery P bound initial = none) :
      SlimLeaf bound fuel introduced first P P
  | halt {fuel introduced first P q b} (hq : firstQuery P bound initial = some (q, b)) :
      SlimLeaf bound (fuel + 1) introduced first P (defineAction P q b (true, .R, none))
  | live {fuel introduced first P q b a Q} (hf : fuel ≠ 0)
      (hq : firstQuery P bound initial = some (q, b))
      (ha : a ∈ slimLiveActions n introduced first)
      (child : SlimLeaf bound fuel (nextIntroduced introduced a) false (defineAction P q b a) Q) :
      SlimLeaf bound (fuel + 1) introduced first P Q

theorem slimTree_representative {n : Nat} [NeZero n] (bound fuel introduced : Nat)
    (first : Bool) (P : PartialMachine n) (cells : List (Fin n × Bool))
    (pending : Pending P cells) (size : cells.length ≤ fuel)
    (positive : 0 < introduced) (used : UsesStates P introduced) (live : DefinedLive P)
    (M : Machine n) (hm : Extends M P) (canonical : CanonicalHalts M)
    (direction : ∀ q b, firstQuery P bound initial = some (q, b) →
      first = true → (M q b).2.1 = .R) :
    (∀ k, ¬ HaltsIn M k) ∨
      ∃ (N : Machine n) (Q : PartialMachine n), SlimLeaf bound fuel introduced first P Q ∧
        Extends N Q ∧ ∀ k, HaltsIn N k ↔ HaltsIn M k := by
  have initial_used : ∀ r : Fin n, (initial : Config n).state = some r → r.val < introduced := by
    intro r hr
    cases Option.some.inj hr
    exact positive
  induction fuel generalizing P cells introduced first M with
  | zero =>
    cases hq : firstQuery P bound initial with
    | none => exact Or.inr ⟨M, P, .stop hq, hm, fun _ => Iff.rfl⟩
    | some qb =>
      obtain ⟨q, b⟩ := qb
      have h := (firstQuery_usesStates P introduced used bound initial initial_used q b hq).2
      have hmem := pending q b h
      have : cells = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [this] at hmem
  | succ fuel ih =>
    cases hquery : firstQuery P bound initial with
    | none => exact Or.inr ⟨M, P, .stop hquery, hm, fun _ => Iff.rfl⟩
    | some qb =>
      obtain ⟨q, b⟩ := qb
      obtain ⟨hq, missing⟩ := firstQuery_usesStates P introduced used bound initial initial_used q b hquery
      cases ha : M q b with
      | mk w rest =>
        obtain ⟨d, target⟩ := rest
        cases target with
        | none =>
          have he : M q b = (true, .R, none) := canonical q b (by simp [ha])
          refine Or.inr ⟨M, defineAction P q b (true, .R, none), .halt hquery, ?_, fun _ => Iff.rfl⟩
          rw [← he]
          exact extends_defineAction M P hm q b
        | some target =>
          by_cases hf : fuel = 0
          · exact Or.inl (last_live_neverHalts P cells pending (by omega) live q b missing M hm
              (by simp [ha]))
          · obtain ⟨σ, fixed, ht, runtime, extended, childUsed⟩ :=
              tnf_introduce P introduced positive used M hm q b hq w d target ha
            let a : Action n := (w, d, some (σ.toFun target))
            have allowed : a ∈ slimLiveActions n introduced first :=
              mem_slimLiveActions first w d (σ.toFun target) ht
                (fun h => by simpa [ha] using direction q b hquery h)
            have childSize : (cells.erase (q, b)).length ≤ fuel := by
              rw [List.length_erase_of_mem (pending q b missing)]
              omega
            have childPositive : 0 < nextIntroduced introduced a := by
              dsimp [nextIntroduced, a]
              omega
            have childInitial : ∀ r : Fin n, (initial : Config n).state = some r →
                r.val < nextIntroduced introduced a := by
              intro r hr
              cases Option.some.inj hr
              exact childPositive
            have result := ih (nextIntroduced introduced a) false (defineAction P q b a)
              (cells.erase (q, b)) (pending_define P cells pending q b a) childSize childPositive
              childUsed (definedLive_define P live q b a (by simp [a]))
              (renameMachine σ M) extended (rename_canonical σ M canonical)
              (by intro _ _ _ h; cases h) childInitial
            rcases result with hn | ⟨N, Q, leaf, he, eq⟩
            · exact Or.inl (fun k hk => hn k ((runtime k).mpr hk))
            · exact Or.inr ⟨N, Q, .live hf hquery allowed leaf, he,
                fun k => (eq k).trans (runtime k)⟩


/-- All instruction addresses, used only to establish the root coverage invariant. -/
noncomputable def allCells (n : Nat) : List (Fin n × Bool) :=
  (List.finRange n).map (fun q => (q, false)) ++
    (List.finRange n).map (fun q => (q, true))

theorem allCells_length (n : Nat) : (allCells n).length = 2 * n := by
  simp [allCells]
  omega

theorem allCells_pending {n : Nat} : Pending (emptyPartial : PartialMachine n) (allCells n) := by
  intro q b _
  cases b <;> simp [allCells, List.mem_map, List.finRange, List.mem_ofFn]

/-- Every total machine is nonhalting or runtime-equivalent to a completion of
a leaf of the slim tree. State introduction is justified at every branch. -/
theorem slimTree_coverage {n : Nat} [NeZero n] (bound : Nat) (M : Machine n) :
    (∀ k, ¬ HaltsIn M k) ∨
      ∃ (N : Machine n) (Q : PartialMachine n),
        SlimLeaf bound (2 * n) 1 true emptyPartial Q ∧ Extends N Q ∧
          ∀ k, HaltsIn N k ↔ HaltsIn M k := by
  obtain ⟨N, canonical, right, eq⟩ := exists_normalized M
  have direction : ∀ q b, firstQuery emptyPartial bound (initial : Config n) = some (q, b) →
      true = true → (N q b).2.1 = .R := by
    intro q b h _
    cases bound with
    | zero => simp [firstQuery] at h
    | succ bound =>
      simp only [firstQuery, initial, blankTape, emptyPartial, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hq, rfl⟩ := h
      have hzero : q = 0 := by
        apply Fin.ext
        simpa using (congrArg Fin.val hq).symm
      simpa only [hzero] using right
  have result := slimTree_representative bound (2 * n) 1 true emptyPartial (allCells n)
    allCells_pending (Nat.le_of_eq (allCells_length n)) (by decide) (usesStates_empty 1)
    (by intro q b a h; cases h) N (extends_empty N) canonical direction
  rcases result with hn | ⟨L, Q, leaf, he, eq'⟩
  · exact Or.inl (fun k hk => hn k ((eq k).mpr hk))
  · exact Or.inr ⟨L, Q, leaf, he, fun k => (eq' k).trans (eq k)⟩

/-- The four-state, 107-step slim TNF coverage, independent of leaf verdicts. -/
theorem tnf4_coverage (M : Machine 4) :
    (∀ k, ¬ HaltsIn M k) ∨
      ∃ (N : Machine 4) (Q : PartialMachine 4),
        SlimLeaf 107 8 1 true emptyPartial Q ∧ Extends N Q ∧
          ∀ k, HaltsIn N k ↔ HaltsIn M k :=
  slimTree_coverage 107 M

theorem checkSlimTree_leaf {n : Nat} [NeZero n] (bound : Nat) (leaf : PartialMachine n → Bool)
    {fuel introduced : Nat} {first : Bool} {P Q : PartialMachine n}
    (path : SlimLeaf bound fuel introduced first P Q)
    (h : checkSlimTree bound leaf fuel introduced first P = true) : leaf Q = true := by
  induction path with
  | @stop fuel introduced first P hq =>
    cases fuel <;> simpa [checkSlimTree, hq] using h
  | halt hq =>
    simp only [checkSlimTree, hq, Bool.and_eq_true] at h
    exact h.1
  | live hf hq ha child ih =>
    simp only [checkSlimTree, hq, Bool.and_eq_true, hf, ↓reduceIte] at h
    exact ih (every_sound _ _ h.2 _ ha)

/-- This assembly lemma consumes separately proved child checks. Its proof does
not reduce any child checker, allowing arbitrary prefix/declaration splitting. -/
theorem checkSlimTree_of_children {n : Nat} [NeZero n] (bound : Nat)
    (leaf : PartialMachine n → Bool) (fuel introduced : Nat) (first : Bool) (P : PartialMachine n)
    (stop : firstQuery P bound initial = none → leaf P = true)
    (halt : ∀ q b, firstQuery P bound initial = some (q, b) →
      leaf (defineAction P q b (true, .R, none)) = true)
    (live : ∀ q b, firstQuery P bound initial = some (q, b) → fuel ≠ 0 →
      ∀ a ∈ slimLiveActions n introduced first,
        checkSlimTree bound leaf fuel (nextIntroduced introduced a) false (defineAction P q b a) = true) :
    checkSlimTree bound leaf (fuel + 1) introduced first P = true := by
  simp only [checkSlimTree]
  cases hq : firstQuery P bound initial with
  | none => exact stop hq
  | some qb =>
    obtain ⟨q, b⟩ := qb
    simp only [halt q b hq, Bool.true_and]
    split
    · rfl
    · have hl := live q b hq ‹fuel ≠ 0›
      clear live
      generalize slimLiveActions n introduced first = actions at *
      induction actions with
      | nil => rfl
      | cons a actions ih =>
        simp only [every, Bool.and_eq_true]
        exact ⟨hl a (by simp), ih (fun b hb => hl b (by simp [hb]))⟩

/-- Any sound leaf checker can be attached later, including a table of split
kernel-checked certificate theorems. Coverage itself assumes no leaf verdicts. -/
theorem checkSlimTree_sound {n : Nat} [NeZero n] (bound : Nat)
    (leaf : PartialMachine n → Bool) (verdict : Nat → Prop)
    (leaf_sound : ∀ P, leaf P = true → ∀ M, Extends M P → ∀ k, HaltsIn M k → verdict k)
    (checked : checkSlimTree bound leaf (2 * n) 1 true emptyPartial = true) :
    ∀ (M : Machine n) (k : Nat), HaltsIn M k → verdict k := by
  intro M k hk
  rcases slimTree_coverage bound M with hn | ⟨N, Q, path, he, eq⟩
  · exact False.elim (hn k hk)
  · exact leaf_sound Q (checkSlimTree_leaf bound leaf path checked) N he k ((eq k).mpr hk)

noncomputable def checkSlim4 (leaf : PartialMachine 4 → Bool) : Bool :=
  checkSlimTree 107 leaf 8 1 true emptyPartial

theorem checkSlim4_sound (leaf : PartialMachine 4 → Bool)
    (leaf_sound : ∀ P, leaf P = true → ∀ M, Extends M P → ∀ k, HaltsIn M k → k ≤ 107)
    (checked : checkSlim4 leaf = true) :
    ∀ (M : Machine 4) (k : Nat), HaltsIn M k → k ≤ 107 :=
  checkSlimTree_sound 107 leaf (fun k => k ≤ 107) leaf_sound checked


/-- Diagnostic/certificate target for the number of leaves. The same branch
layout as checkSlimTree, with one leaf for each selected halt instruction. -/
noncomputable def slimLeafCount {n : Nat} [NeZero n] (bound : Nat) :
    Nat → Nat → Bool → PartialMachine n → Nat
  | 0, _, _, P => if (firstQuery P bound initial).isNone then 1 else 0
  | fuel + 1, introduced, first, P =>
    match firstQuery P bound initial with
    | none => 1
    | some (q, b) => 1 + if fuel = 0 then 0 else
      ((slimLiveActions n introduced first).map (fun a =>
        slimLeafCount bound fuel (nextIntroduced introduced a) false (defineAction P q b a))).sum

end SchneewolfMath.BusyBeaver
