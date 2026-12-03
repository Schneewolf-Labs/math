import SchneewolfMath.BusyBeaver.Abstract

namespace SchneewolfMath.BusyBeaver

/-- Certificate search is untrusted: its result is independently checked below. -/
def pushSuccessor {n : Nat} (M : Machine n) (a : AbstractConfig n) (b : Bool)
    (todo : List (AbstractConfig n)) : List (AbstractConfig n) :=
  if allows a.here b then
    match abstractStep M a b with
    | none => todo
    | some d => d :: todo
  else todo

noncomputable def explore {n : Nat} (M : Machine n) :
    Nat → List (AbstractConfig n) → List (AbstractConfig n) → List (AbstractConfig n)
  | 0, _, seen => seen
  | _ + 1, [], seen => seen
  | fuel + 1, a :: todo, seen =>
    if memberAbstract a seen then explore M fuel todo seen
    else explore M fuel (pushSuccessor M a false (pushSuccessor M a true todo)) (a :: seen)

noncomputable def checkNonhalting {n : Nat} [NeZero n] (M : Machine n) : Bool :=
  let cert := explore M 64 [abstractInitial] []
  memberAbstract abstractInitial cert && checkClosed M cert

theorem checkNonhalting_sound {n : Nat} [NeZero n] (M : Machine n)
    (h : checkNonhalting M = true) : ∀ k, ¬ HaltsIn M k := by
  simp only [checkNonhalting, Bool.and_eq_true] at h
  exact checkClosed_neverHalts M _ h.2 abstractInitial
    (memberAbstract_sound _ _ h.1) initial initial_matches

def haltsWithin {n : Nat} (M : Machine n) : Nat → Config n → Bool
  | 0, c => c.state.isNone
  | fuel + 1, c => c.state.isNone || match step M c with
    | none => false
    | some d => haltsWithin M fuel d

theorem haltsWithin_sound {n : Nat} (M : Machine n) (fuel : Nat) (c : Config n)
    (h : haltsWithin M fuel c = true) : ∃ k, k ≤ fuel ∧ HaltsFrom M k c := by
  induction fuel generalizing c with
  | zero =>
    simp only [haltsWithin, Option.isNone_iff_eq_none] at h
    exact ⟨0, Nat.le_refl _, h⟩
  | succ fuel ih =>
    simp only [haltsWithin, Bool.or_eq_true, Option.isNone_iff_eq_none] at h
    rcases h with h | h
    · exact ⟨0, Nat.zero_le _, h⟩
    · cases hs : step M c with
      | none => simp [hs] at h
      | some d =>
        rw [hs] at h
        obtain ⟨k, hk, hh⟩ := ih d h
        exact ⟨k + 1, Nat.succ_le_succ hk, by simp only [HaltsFrom, hs]; exact hh⟩

noncomputable def checkBound {n : Nat} [NeZero n] (M : Machine n) (bound : Nat) : Bool :=
  haltsWithin M bound initial || checkNonhalting M

theorem checkBound_sound {n : Nat} [NeZero n] (M : Machine n) (bound : Nat)
    (h : checkBound M bound = true) (k : Nat) (hk : HaltsIn M k) : k ≤ bound := by
  simp only [checkBound, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨j, hj, hh⟩ := haltsWithin_sound M bound initial h
    have := haltsFrom_unique M j k initial hh hk
    omega
  · exact False.elim (checkNonhalting_sound M h k hk)

end SchneewolfMath.BusyBeaver
