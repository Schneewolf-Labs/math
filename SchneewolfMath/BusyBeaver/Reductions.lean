import SchneewolfMath.BusyBeaver.Defs

namespace SchneewolfMath.BusyBeaver

/-! Runtime reductions for arbitrary numbers of states. These preserve exact
halting times under the trusted write/move/then-halt semantics. -/

theorem haltsFrom_sameLive {n : Nat} (M N : Machine n)
    (halts : ∀ q b, (M q b).2.2 = none ↔ (N q b).2.2 = none)
    (live : ∀ q b, (M q b).2.2 ≠ none → M q b = N q b)
    (k : Nat) (c : Config n) : HaltsFrom M k c ↔ HaltsFrom N k c := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    cases hq : c.state with
    | none => simp [HaltsFrom, step, hq]
    | some q =>
      by_cases ht : (M q (c.tape c.head)).2.2 = none
      · have hn := (halts q (c.tape c.head)).mp ht
        cases k <;> simp [HaltsFrom, step, hq, ht, hn]
      · simpa only [HaltsFrom, step, hq, live q _ ht] using
          ih (⟨(N q (c.tape c.head)).2.2, move (N q (c.tape c.head)).2.1 c.head,
            fun p => if p = c.head then (N q (c.tape c.head)).1 else c.tape p⟩)

theorem haltsIn_sameLive {n : Nat} [NeZero n] (M N : Machine n)
    (halts : ∀ q b, (M q b).2.2 = none ↔ (N q b).2.2 = none)
    (live : ∀ q b, (M q b).2.2 ≠ none → M q b = N q b)
    (k : Nat) : HaltsIn M k ↔ HaltsIn N k :=
  haltsFrom_sameLive M N halts live k initial

/-- Normalize all halting instructions to 1RZ. The last step still counts. -/
noncomputable def canonicalHalt {n : Nat} (M : Machine n) : Machine n :=
  fun q b => if (M q b).2.2 = none then (true, .R, none) else M q b

theorem canonicalHalt_haltsIn {n : Nat} [NeZero n] (M : Machine n) (k : Nat) :
    HaltsIn (canonicalHalt M) k ↔ HaltsIn M k := by
  apply haltsIn_sameLive
  · intro q b
    by_cases h : (M q b).2.2 = none <;> simp [canonicalHalt, h]
  · intro q b h
    by_cases ht : (M q b).2.2 = none
    · simp [canonicalHalt, ht] at h
    · simp [canonicalHalt, ht]

theorem allLive_neverHaltsFrom {n : Nat} (M : Machine n)
    (live : ∀ q b, (M q b).2.2 ≠ none) (c : Config n) (hc : c.state ≠ none) :
    ∀ k, ¬ HaltsFrom M k c := by
  intro k
  induction k generalizing c with
  | zero => exact hc
  | succ k ih =>
    cases hq : c.state with
    | none => exact False.elim (hc hq)
    | some q =>
      simpa only [HaltsFrom, step, hq] using ih _ (live q (c.tape c.head))

theorem allLive_neverHalts {n : Nat} [NeZero n] (M : Machine n)
    (live : ∀ q b, (M q b).2.2 ≠ none) : ∀ k, ¬ HaltsIn M k :=
  allLive_neverHaltsFrom M live initial (by simp [initial])

/-- A configuration map commuting with steps and detecting the halted state
preserves exact runtimes. It need not be surjective. -/
theorem haltsFrom_map {n m : Nat} (M : Machine n) (N : Machine m)
    (f : Config n → Config m)
    (halt : ∀ c, (f c).state = none ↔ c.state = none)
    (commute : ∀ c, step N (f c) = (step M c).map f)
    (k : Nat) (c : Config n) : HaltsFrom N k (f c) ↔ HaltsFrom M k c := by
  induction k generalizing c with
  | zero => exact halt c
  | succ k ih =>
    simp only [HaltsFrom, commute]
    cases step M c with
    | none => rfl
    | some d => exact ih d

def reflectDir : Dir → Dir
  | .L => .R
  | .R => .L

def reflectMachine {n : Nat} (M : Machine n) : Machine n :=
  fun q b => ((M q b).1, reflectDir (M q b).2.1, (M q b).2.2)

noncomputable def reflectConfig {n : Nat} (c : Config n) : Config n :=
  ⟨c.state, -c.head, fun p => c.tape (-p)⟩

theorem reflect_move (d : Dir) (p : Int) : move (reflectDir d) (-p) = -(move d p) := by
  cases d <;> simp only [reflectDir, move] <;> omega

theorem reflect_step {n : Nat} (M : Machine n) (c : Config n) :
    step (reflectMachine M) (reflectConfig c) = (step M c).map reflectConfig := by
  cases hq : c.state with
  | none => simp [step, reflectConfig, hq]
  | some q =>
    simp only [step, reflectConfig, hq, Int.neg_neg, reflectMachine, reflect_move,
      Option.map_some]
    congr 2
    funext p
    have h : p = -c.head ↔ -p = c.head := by omega
    simp only [h]

theorem reflectConfig_initial {n : Nat} [NeZero n] :
    reflectConfig (initial : Config n) = initial := by
  rfl

theorem reflect_haltsFrom {n : Nat} (M : Machine n) (k : Nat) (c : Config n) :
    HaltsFrom (reflectMachine M) k (reflectConfig c) ↔ HaltsFrom M k c :=
  haltsFrom_map M (reflectMachine M) reflectConfig (fun _ => Iff.rfl)
    (reflect_step M) k c

theorem reflect_haltsIn {n : Nat} [NeZero n] (M : Machine n) (k : Nat) :
    HaltsIn (reflectMachine M) k ↔ HaltsIn M k :=
  reflect_haltsFrom M k initial

/-- A permutation with an explicit inverse; no finite-choice principle or
external equivalence library is needed. -/
structure StatePerm (n : Nat) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ q, invFun (toFun q) = q
  right_inv : ∀ q, toFun (invFun q) = q

def renameAction {n : Nat} (σ : StatePerm n) (a : Action n) : Action n :=
  (a.1, a.2.1, a.2.2.map σ.toFun)

def renameMachine {n : Nat} (σ : StatePerm n) (M : Machine n) : Machine n :=
  fun q b => renameAction σ (M (σ.invFun q) b)

noncomputable def renameConfig {n : Nat} (σ : StatePerm n) (c : Config n) : Config n :=
  ⟨c.state.map σ.toFun, c.head, c.tape⟩

theorem rename_step {n : Nat} (σ : StatePerm n) (M : Machine n) (c : Config n) :
    step (renameMachine σ M) (renameConfig σ c) = (step M c).map (renameConfig σ) := by
  cases hq : c.state with
  | none => simp [step, renameConfig, hq]
  | some q => simp [step, renameConfig, renameMachine, renameAction, hq, σ.left_inv]

theorem rename_haltsFrom {n : Nat} (σ : StatePerm n) (M : Machine n)
    (k : Nat) (c : Config n) :
    HaltsFrom (renameMachine σ M) k (renameConfig σ c) ↔ HaltsFrom M k c :=
  haltsFrom_map M (renameMachine σ M) (renameConfig σ)
    (fun c => by simp [renameConfig]) (rename_step σ M) k c

theorem renameConfig_initial {n : Nat} [NeZero n] (σ : StatePerm n)
    (fixZero : σ.toFun 0 = 0) : renameConfig σ (initial : Config n) = initial := by
  have h0 : (⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ : Fin n) = 0 := by
    apply Fin.ext
    simp
  change Config.mk (some (σ.toFun ⟨0, _⟩)) 0 blankTape = Config.mk (some ⟨0, _⟩) 0 blankTape
  rw [h0, fixZero]

theorem rename_haltsIn {n : Nat} [NeZero n] (σ : StatePerm n)
    (fixZero : σ.toFun 0 = 0) (M : Machine n) (k : Nat) :
    HaltsIn (renameMachine σ M) k ↔ HaltsIn M k := by
  simpa only [HaltsIn, renameConfig_initial σ fixZero] using rename_haltsFrom σ M k initial

noncomputable def StatePerm.refl (n : Nat) : StatePerm n := ⟨id, id, fun _ => rfl, fun _ => rfl⟩

/-- Composition applies σ first and τ second. -/
noncomputable def StatePerm.then {n : Nat} (σ τ : StatePerm n) : StatePerm n :=
  ⟨fun q => τ.toFun (σ.toFun q), fun q => σ.invFun (τ.invFun q),
    fun q => by simp [τ.left_inv, σ.left_inv],
    fun q => by simp [σ.right_inv, τ.right_inv]⟩

def swapState {n : Nat} (a b q : Fin n) : Fin n :=
  if q = a then b else if q = b then a else q

theorem swapState_involution {n : Nat} (a b q : Fin n) :
    swapState a b (swapState a b q) = q := by
  by_cases ha : q = a
  · subst q
    by_cases hab : a = b <;> simp [swapState, hab, Ne.symm]
  · by_cases hb : q = b
    · subst q
      simp [swapState, ha]
    · simp [swapState, ha, hb]

noncomputable def StatePerm.swap {n : Nat} (a b : Fin n) : StatePerm n :=
  ⟨swapState a b, swapState a b, swapState_involution a b, swapState_involution a b⟩

theorem StatePerm.inv_eq_of_fixed {n : Nat} (σ : StatePerm n) (q : Fin n)
    (h : σ.toFun q = q) : σ.invFun q = q := by
  simpa only [h] using σ.left_inv q

/-- At any state-introduction stage, an unseen target can be moved to the next
label without changing any earlier label. The witness is already a permutation
of ALL states, so repeated introductions never need a final choice extension. -/
theorem exists_introductionPerm {n : Nat} (introduced : Nat) (target : Fin n) :
    ∃ σ : StatePerm n,
      (∀ q : Fin n, q.val < introduced → σ.toFun q = q) ∧
      (σ.toFun target).val ≤ introduced := by
  by_cases ht : target.val < introduced
  · exact ⟨StatePerm.refl n, fun _ _ => rfl, Nat.le_of_lt ht⟩
  · have hi : introduced < n := by omega
    let next : Fin n := ⟨introduced, hi⟩
    refine ⟨StatePerm.swap next target, ?_, ?_⟩
    · intro q hq
      have hn : q ≠ next := by intro h; have := congrArg Fin.val h; simp [next] at this; omega
      have hr : q ≠ target := by intro h; subst q; omega
      simp [StatePerm.swap, swapState, hn, hr]
    · change (swapState next target target).val ≤ introduced
      by_cases h : target = next
      · simp [swapState, h, next]
      · simp [swapState, h, next]

theorem renameMachine_then {n : Nat} (σ τ : StatePerm n) (M : Machine n) :
    renameMachine τ (renameMachine σ M) = renameMachine (σ.then τ) M := by
  funext q b
  simp [renameMachine, renameAction, StatePerm.then, Option.map_map, Function.comp_def]

end SchneewolfMath.BusyBeaver
