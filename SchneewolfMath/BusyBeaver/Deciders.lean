import SchneewolfMath.BusyBeaver.Abstract

namespace SchneewolfMath.BusyBeaver

/-!
# Deciders and their soundness

* `simHalt`: exact simulation (abstract configurations that never branch).
  `simHalt M d f (initA n) = some k → HaltsIn M k`.
* `closedB`: a finite set `S` of abstract configurations containing the start,
  with no halting transition and closed under `succs`. Then `M` never halts.
  `S` is produced by the untrusted search `explore`; only the check matters.
-/

theorem run_succ {n : Nat} (M : Machine (n + 1)) (j : Nat) (c : Config (n + 1))
    (h : run M j = some c) : run M (j + 1) = step M c := by
  simp [run, h]

theorem run_none_mono {n : Nat} (M : Machine (n + 1)) (j : Nat) (h : run M j = none) :
    ∀ m, run M (j + m) = none := by
  intro m
  induction m with
  | zero => exact h
  | succ m ih => rw [← Nat.add_assoc]; simp [run, ih]

/-- The halting time is unique. -/
theorem HaltsIn.unique {n : Nat} {M : Machine (n + 1)} {k k' : Nat}
    (h : HaltsIn M k) (h' : HaltsIn M k') : k = k' := by
  obtain ⟨j, c, rfl, hr, hs⟩ := h
  obtain ⟨j', c', rfl, hr', hs'⟩ := h'
  have n1 : run M (j + 1) = none := by rw [run_succ M j c hr, hs]
  have n2 : run M (j' + 1) = none := by rw [run_succ M j' c' hr', hs']
  rcases Nat.lt_trichotomy j j' with hl | hl | hl
  · have := run_none_mono M (j + 1) n1 (j' - (j + 1))
    rw [show j + 1 + (j' - (j + 1)) = j' by omega, hr'] at this
    cases this
  · rw [hl]
  · have := run_none_mono M (j' + 1) n2 (j - (j' + 1))
    rw [show j' + 1 + (j - (j' + 1)) = j by omega, hr] at this
    cases this

/-! ## Halting by simulation -/

/-- Simulate for at most `f` steps; `some k` = halts at step `k`. Gives up
(`none`) if an abstract step ever branches. -/
def simHalt {n : Nat} (M : Machine n) (d : Nat) : Nat → ACfg n → Option Nat
  | 0, _ => none
  | f + 1, a =>
    match (M a.q a.cur).next with
    | none => some 1
    | some _ =>
      match succs M d a with
      | [a'] =>
        match simHalt M d f a' with
        | some k => some (k + 1)
        | none => none
      | _ => none

theorem simHalt_sound_aux {n : Nat} (M : Machine (n + 1)) (d : Nat) :
    ∀ (f : Nat) (a : ACfg (n + 1)) (c : Config (n + 1)) (j k : Nat),
      Abs a c → run M j = some c → simHalt M d f a = some k → HaltsIn M (j + k) := by
  intro f
  induction f with
  | zero => intro a c j k _ _ h; simp [simHalt] at h
  | succ f ih =>
    intro a c j k ha hr h
    unfold simHalt at h
    cases hn : (M a.q a.cur).next with
    | none =>
      rw [hn] at h
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨j, c, rfl, hr, (step_none_iff M ha).2 hn⟩
    | some q =>
      rw [hn] at h
      simp only at h
      split at h
      · rename_i a' hsu
        split at h
        · rename_i k' hk'
          simp only [Option.some.injEq] at h
          subst h
          cases hst : step M c with
          | none => rw [(step_none_iff M ha).1 hst] at hn; cases hn
          | some c' =>
            obtain ⟨a'', hmem, habs⟩ := succs_sound M d ha hst
            rw [hsu] at hmem
            simp only [List.mem_singleton] at hmem
            subst hmem
            have := ih a'' c' (j + 1) k' habs (by rw [run_succ M j c hr, hst]) hk'
            rw [show j + (k' + 1) = j + 1 + k' by omega]
            exact this
        · cases h
      · cases h

theorem simHalt_sound {n : Nat} (M : Machine (n + 1)) (d f k : Nat)
    (h : simHalt M d f (initA n) = some k) : HaltsIn M k := by
  have := simHalt_sound_aux M d f (initA n) (init n) 0 k (abs_init n) rfl h
  simpa using this

/-! ## Non-halting by a closed set of abstract configurations -/

/-- Every element of `l` is in `S`. -/
def allMem {n : Nat} (S : List (ACfg n)) : List (ACfg n) → Bool
  | [] => true
  | a :: l => memA a S && allMem S l

theorem allMem_sound {n : Nat} (S : List (ACfg n)) :
    ∀ l, allMem S l = true → ∀ a ∈ l, a ∈ S
  | [], _, a, ha => by simp at ha
  | b :: l, h, a, ha => by
    simp only [allMem, Bool.and_eq_true] at h
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact memA_sound _ _ h.1
    · exact allMem_sound S l h.2 a ha

/-- Every `a ∈ T` has a non-halting transition and all its successors in `S`. -/
def closedB {n : Nat} (M : Machine n) (d : Nat) (S : List (ACfg n)) : List (ACfg n) → Bool
  | [] => true
  | a :: T => (M a.q a.cur).next.isSome && allMem S (succs M d a) && closedB M d S T

theorem closedB_sound {n : Nat} (M : Machine n) (d : Nat) (S : List (ACfg n)) :
    ∀ T, closedB M d S T = true → ∀ a ∈ T,
      (M a.q a.cur).next.isSome = true ∧ ∀ b ∈ succs M d a, b ∈ S
  | [], _, a, ha => by simp at ha
  | b :: T, h, a, ha => by
    simp only [closedB, Bool.and_eq_true] at h
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact ⟨h.1.1, allMem_sound S _ h.1.2⟩
    · exact closedB_sound M d S T h.2 a ha

/-- `S` certifies that `M` never halts. -/
def certNonHalt {n : Nat} (M : Machine (n + 1)) (d : Nat) (S : List (ACfg (n + 1))) : Bool :=
  memA (initA n) S && closedB M d S S

theorem certNonHalt_sound {n : Nat} (M : Machine (n + 1)) (d : Nat) (S : List (ACfg (n + 1)))
    (h : certNonHalt M d S = true) : ∀ k, ¬ HaltsIn M k := by
  simp only [certNonHalt, Bool.and_eq_true] at h
  obtain ⟨hi, hc⟩ := h
  have hi := memA_sound _ _ hi
  have inv : ∀ j c, run M j = some c → ∃ a ∈ S, Abs a c := by
    intro j
    induction j with
    | zero =>
      intro c hc
      simp only [run, Option.some.injEq] at hc
      subst hc
      exact ⟨initA n, hi, abs_init n⟩
    | succ j ih =>
      intro c' hc'
      cases hr : run M j with
      | none => simp [run, hr] at hc'
      | some c =>
        rw [run_succ M j c hr] at hc'
        obtain ⟨a, haS, ha⟩ := ih c hr
        obtain ⟨a', hm, ha'⟩ := succs_sound M d ha hc'
        exact ⟨a', (closedB_sound M d S S hc a haS).2 a' hm, ha'⟩
  intro k ⟨j, c, _, hr, hs⟩
  obtain ⟨a, haS, ha⟩ := inv j c hr
  have h1 := (closedB_sound M d S S hc a haS).1
  rw [(step_none_iff M ha).1 hs] at h1
  cases h1

/-- Add the elements of `bs` not yet in `seen` to both `todo` and `seen`. -/
def addNew {n : Nat} : List (ACfg n) → List (ACfg n) → List (ACfg n) → List (ACfg n) × List (ACfg n)
  | [], todo, seen => (todo, seen)
  | b :: bs, todo, seen =>
    if memA b seen then addNew bs todo seen else addNew bs (b :: todo) (b :: seen)

/-- Untrusted search for a closed set: worklist exploration with fuel.
Its output is only ever used through the checked `certNonHalt`. -/
def explore {n : Nat} (M : Machine n) (d : Nat) :
    Nat → List (ACfg n) → List (ACfg n) → List (ACfg n)
  | 0, _, seen => seen
  | _ + 1, [], seen => seen
  | f + 1, a :: todo, seen =>
    explore M d f (addNew (succs M d a) todo seen).1 (addNew (succs M d a) todo seen).2

/-- Combined decider: `true` if `M` provably halts within `bound` steps or
provably never halts. -/
def decideBounded {n : Nat} (M : Machine (n + 1)) (bound d fuel : Nat) : Bool :=
  match simHalt M (bound + 1) (bound + 1) (initA n) with
  | some k => decide (k ≤ bound)
  | none => certNonHalt M d (explore M d fuel [initA n] [initA n])

theorem decideBounded_sound {n : Nat} (M : Machine (n + 1)) (bound d fuel : Nat)
    (h : decideBounded M bound d fuel = true) : ∀ k, HaltsIn M k → k ≤ bound := by
  intro k hk
  unfold decideBounded at h
  split at h
  · rename_i k' hk'
    rw [HaltsIn.unique hk (simHalt_sound M _ _ _ hk')]
    simpa using h
  · exact absurd hk (certNonHalt_sound M d _ h k)

end SchneewolfMath.BusyBeaver
