import SchneewolfMath.BusyBeaver.Simulation

namespace SchneewolfMath.BusyBeaver

/-- Any set of active configurations closed under stepping proves nonhalting. -/
theorem invariant_neverHalts {n : Nat} (M : Machine n) (P : Config n → Prop)
    (active : ∀ c, P c → c.state ≠ none)
    (closed : ∀ c d, P c → step M c = some d → P d)
    (c : Config n) (hc : P c) : ∀ k, ¬ HaltsFrom M k c := by
  intro k
  induction k generalizing c with
  | zero => exact active c hc
  | succ k ih =>
    intro h
    simp only [HaltsFrom] at h
    cases hs : step M c with
    | none => simp [hs] at h
    | some d =>
      rw [hs] at h
      exact ih d (closed c d hc hs) h

/-- Execute exactly `k` transitions. A request to step past a halt fails. -/
def run {n : Nat} (M : Machine n) : Nat → Config n → Option (Config n)
  | 0, c => some c
  | k + 1, c => match step M c with
    | none => none
    | some d => run M k d

theorem run_halting_suffix {n : Nat} (M : Machine n) (p : Nat) (c d : Config n)
    (h : run M p c = some d) (k : Nat) (hk : HaltsFrom M k d) :
    HaltsFrom M (p + k) c := by
  induction p generalizing c with
  | zero => cases Option.some.inj h; simpa only [Nat.zero_add] using hk
  | succ p ih =>
    simp only [run] at h
    cases hs : step M c with
    | none => simp [hs] at h
    | some e =>
      rw [hs] at h
      simpa only [Nat.succ_add, HaltsFrom, hs] using ih e h

/-- Repetition of an entire configuration after a positive number of steps
rules out every halting time. Equality here includes the entire infinite tape. -/
theorem cycle_neverHalts {n : Nat} (M : Machine n) (c : Config n) (p : Nat)
    (hp : 0 < p) (cycle : run M p c = some c) : ∀ k, ¬ HaltsFrom M k c := by
  intro k hk
  have later := run_halting_suffix M p c c cycle k hk
  have := haltsFrom_unique M (p + k) k c later hk
  omega

end SchneewolfMath.BusyBeaver
