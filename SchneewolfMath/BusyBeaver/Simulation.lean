import SchneewolfMath.BusyBeaver.Defs

namespace SchneewolfMath.BusyBeaver

/-- Structurally recursive exact-time simulator. -/
def haltsAt {n : Nat} (M : Machine n) : Nat → Config n → Bool
  | 0, c => c.state.isNone
  | k + 1, c => match step M c with
    | none => false
    | some c' => haltsAt M k c'

theorem haltsAt_iff {n : Nat} (M : Machine n) (k : Nat) (c : Config n) :
    haltsAt M k c = true ↔ HaltsFrom M k c := by
  induction k generalizing c with
  | zero => simp [haltsAt, HaltsFrom, Option.isNone_iff_eq_none]
  | succ k ih =>
    simp only [haltsAt, HaltsFrom]
    cases step M c with
    | none => simp
    | some c' => exact ih c'

theorem haltsAt_sound {n : Nat} [NeZero n] (M : Machine n) (k : Nat)
    (h : haltsAt M k initial = true) : HaltsIn M k :=
  (haltsAt_iff M k initial).mp h

/-- Exact halting time is unique, from any configuration. -/
theorem haltsFrom_unique {n : Nat} (M : Machine n) (a b : Nat) (c : Config n)
    (ha : HaltsFrom M a c) (hb : HaltsFrom M b c) : a = b := by
  induction a generalizing b c with
  | zero =>
    cases b with
    | zero => rfl
    | succ b => simp [HaltsFrom, step, show c.state = none from ha] at hb
  | succ a ih =>
    cases b with
    | zero => simp [HaltsFrom, step, show c.state = none from hb] at ha
    | succ b =>
      simp only [HaltsFrom] at ha hb
      cases h : step M c with
      | none => simp [h] at ha
      | some c' =>
        rw [h] at ha hb
        exact congrArg Nat.succ (ih b c' ha hb)

end SchneewolfMath.BusyBeaver
