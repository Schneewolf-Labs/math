import SchneewolfMath.Sat.Cnf
import SchneewolfMath.Sat.VdWDefs

namespace SchneewolfMath.Sat

/-- A clause forbidding one of the two monochromatic values on an AP.
DIMACS variables are one-based; the mathematical indices are zero-based. -/
def apClause (a d : Nat) (value : Bool) : Clause :=
  [(a + 1, value), (a + d + 1, value), (a + 2 * d + 1, value)]

def encodeAt (n a : Nat) : Nat → Cnf
  | 0 => []
  | d + 1 =>
    if a + 2 * (d + 1) < n then
      apClause a (d + 1) true :: apClause a (d + 1) false :: encodeAt n a d
    else encodeAt n a d

def encodeStarts (n : Nat) : Nat → Cnf
  | 0 => []
  | a + 1 => encodeAt n a n ++ encodeStarts n a

/-- Two clauses per nonconstant three-term AP, with no symmetry cuts. -/
def encodeVdW2_3 (n : Nat) : Cnf := encodeStarts n n

def extendColoring {n : Nat} (coloring : Fin n → Bool) : Assignment :=
  fun v => if h : v - 1 < n then coloring ⟨v - 1, h⟩ else false

private theorem apClause_holds {n : Nat} (coloring : Fin n → Bool)
    (hn : ¬ HasMonoAP coloring) (a d : Nat) (hd : 0 < d)
    (hbound : a + 2 * d < n) (value : Bool) :
    Clause.Holds (extendColoring coloring) (apClause a d value) := by
  have ha : a < n := by omega
  have hb : a + d < n := by omega
  let x : Fin n := ⟨a, ha⟩
  let y : Fin n := ⟨a + d, hb⟩
  let z : Fin n := ⟨a + 2 * d, hbound⟩
  have hne : ¬ (coloring x = coloring y ∧ coloring y = coloring z) := by
    intro h
    exact hn ⟨x, y, z, by dsimp [x, y]; omega, by dsimp [y, z]; omega,
      by dsimp [x, y, z]; omega, h⟩
  have someValue : coloring x = value ∨ coloring y = value ∨ coloring z = value := by
    cases hx : coloring x <;> cases hy : coloring y <;> cases hz : coloring z <;>
      cases value <;> simp_all
  simpa [Clause.Holds, apClause, Lit.Holds, extendColoring, ha, hb, hbound, x, y, z]
    using someValue

theorem encodeVdW2_3_model {n : Nat} (coloring : Fin n → Bool)
    (hn : ¬ HasMonoAP coloring) : satisfies (extendColoring coloring) (encodeVdW2_3 n) := by
  have atSat : ∀ a fuel, satisfies (extendColoring coloring) (encodeAt n a fuel) := by
    intro a fuel
    induction fuel with
    | zero => simp [encodeAt, satisfies]
    | succ d ih =>
      intro c hc
      simp only [encodeAt] at hc
      split at hc
      next hbound =>
        rcases List.mem_cons.mp hc with rfl | hc
        · exact apClause_holds coloring hn a (d + 1) (by omega) hbound true
        rcases List.mem_cons.mp hc with rfl | hc
        · exact apClause_holds coloring hn a (d + 1) (by omega) hbound false
        · exact ih c hc
      next => exact ih c hc
  have startsSat : ∀ fuel, satisfies (extendColoring coloring) (encodeStarts n fuel) := by
    intro fuel
    induction fuel with
    | zero => simp [encodeStarts, satisfies]
    | succ a ih =>
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact atSat a n c hc
      · exact ih c hc
  exact startsSat n

/-- UNSAT of this encoding implies the mathematical coloring statement. -/
theorem encodeVdW2_3_sound (n : Nat) :
    (encodeVdW2_3 n).Unsat → ForcesMonoAP n := by
  intro hu coloring
  apply Classical.byContradiction
  intro hn
  exact hu (extendColoring coloring) (encodeVdW2_3_model coloring hn)

end SchneewolfMath.Sat
