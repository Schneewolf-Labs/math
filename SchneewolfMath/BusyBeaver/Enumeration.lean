import SchneewolfMath.BusyBeaver.Decider

namespace SchneewolfMath.BusyBeaver

/-- All twelve actions, retaining the four distinct final write/move actions. -/
def actions2 : List (Action 2) := [
  (false, .L, none), (false, .L, some 0), (false, .L, some 1),
  (false, .R, none), (false, .R, some 0), (false, .R, some 1),
  (true, .L, none), (true, .L, some 0), (true, .L, some 1),
  (true, .R, none), (true, .R, some 0), (true, .R, some 1)]

theorem fin2_cases (q : Fin 2) : q = 0 ∨ q = 1 := by
  have h := q.isLt
  have hq : q.val = 0 ∨ q.val = 1 := by omega
  rcases hq with hq | hq
  · exact Or.inl (Fin.ext hq)
  · exact Or.inr (Fin.ext hq)

theorem actions2_complete (a : Action 2) : a ∈ actions2 := by
  rcases a with ⟨w, d, q⟩
  cases q with
  | none => cases w <;> cases d <;> simp [actions2]
  | some q =>
    rcases fin2_cases q with rfl | rfl <;> cases w <;> cases d <;> simp [actions2]

def table2 (a b c d : Action 2) : Machine 2 := fun q s =>
  if q.val = 0 then (if s then b else a) else (if s then d else c)

theorem table2_complete (M : Machine 2) :
    table2 (M 0 false) (M 0 true) (M 1 false) (M 1 true) = M := by
  funext q s
  rcases fin2_cases q with rfl | rfl <;> cases s <;> rfl

/-- Exhaustive enumeration: 12^4 = 20736 tables, no symmetry pruning. -/
noncomputable def checkAll2 : Bool :=
  every (fun a => every (fun b => every (fun c => every (fun d =>
    checkBound (table2 a b c d) 6) actions2) actions2) actions2) actions2

theorem checkAll2_sound (h : checkAll2 = true) (M : Machine 2) (k : Nat)
    (hk : HaltsIn M k) : k ≤ 6 := by
  have h1 := every_sound _ actions2 h (M 0 false) (actions2_complete _)
  have h2 := every_sound _ actions2 h1 (M 0 true) (actions2_complete _)
  have h3 := every_sound _ actions2 h2 (M 1 false) (actions2_complete _)
  have h4 := every_sound _ actions2 h3 (M 1 true) (actions2_complete _)
  rw [table2_complete] at h4
  exact checkBound_sound M 6 h4 k hk

end SchneewolfMath.BusyBeaver
