import SchneewolfMath.Sat.VdWEncoding
import SchneewolfMath.Sat.VdW4Defs

namespace SchneewolfMath.Sat

/-- DIMACS variables are one-based; the mathematical indices are zero-based. -/
def ap4Clause (a d : Nat) (value : Bool) : Clause :=
  [(a + 1, value), (a + d + 1, value), (a + 2 * d + 1, value),
    (a + 3 * d + 1, value)]

def encode4At (n a : Nat) : Nat → Cnf
  | 0 => []
  | d + 1 =>
    if a + 3 * (d + 1) < n then
      encode4At n a d ++ [ap4Clause a (d + 1) false, ap4Clause a (d + 1) true]
    else encode4At n a d

def encode4Starts (n : Nat) : Nat → Cnf
  | 0 => []
  | a + 1 => encode4Starts n a ++ encode4At n a n

/-- Two clauses per nonconstant four-term AP, with no symmetry cuts.
Starts and positive steps ascend; the negative clause precedes the positive. -/
def encodeVdW2_4 (n : Nat) : Cnf := encode4Starts n n

private theorem ap4Clause_holds {n : Nat} (coloring : Fin n → Bool)
    (hn : ¬ HasMonoAP4 coloring) (a d : Nat) (hd : 0 < d)
    (hbound : a + 3 * d < n) (value : Bool) :
    Clause.Holds (extendColoring coloring) (ap4Clause a d value) := by
  have ha : a < n := by omega
  have hb : a + d < n := by omega
  have hc : a + 2 * d < n := by omega
  let w : Fin n := ⟨a, ha⟩
  let x : Fin n := ⟨a + d, hb⟩
  let y : Fin n := ⟨a + 2 * d, hc⟩
  let z : Fin n := ⟨a + 3 * d, hbound⟩
  have hne : ¬ (coloring w = coloring x ∧ coloring x = coloring y ∧
      coloring y = coloring z) := by
    intro h
    exact hn ⟨w, x, y, z, by dsimp [w, x]; omega, by dsimp [x, y]; omega,
      by dsimp [y, z]; omega, by dsimp [w, x, y]; omega,
      by dsimp [x, y, z]; omega, h⟩
  have someValue : coloring w = value ∨ coloring x = value ∨
      coloring y = value ∨ coloring z = value := by
    cases hw : coloring w <;> cases hx : coloring x <;> cases hy : coloring y <;>
      cases hz : coloring z <;> cases value <;> simp_all
  simpa [Clause.Holds, ap4Clause, Lit.Holds, extendColoring, ha, hb, hc, hbound,
    w, x, y, z] using someValue

theorem encodeVdW2_4_model {n : Nat} (coloring : Fin n → Bool)
    (hn : ¬ HasMonoAP4 coloring) : satisfies (extendColoring coloring) (encodeVdW2_4 n) := by
  have atSat : ∀ a fuel, satisfies (extendColoring coloring) (encode4At n a fuel) := by
    intro a fuel
    induction fuel with
    | zero => simp [encode4At, satisfies]
    | succ d ih =>
      intro c hc
      simp only [encode4At] at hc
      split at hc
      next hbound =>
        rcases List.mem_append.mp hc with hc | hc
        · exact ih c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact ap4Clause_holds coloring hn a (d + 1) (by omega) hbound false
        rcases List.mem_cons.mp hc with rfl | hc
        · exact ap4Clause_holds coloring hn a (d + 1) (by omega) hbound true
        · contradiction
      next => exact ih c hc
  have startsSat : ∀ fuel, satisfies (extendColoring coloring) (encode4Starts n fuel) := by
    intro fuel
    induction fuel with
    | zero => simp [encode4Starts, satisfies]
    | succ a ih =>
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact ih c hc
      · exact atSat a n c hc
  exact startsSat n

/-- UNSAT of the encoding implies the mathematical four-term coloring statement. -/
theorem encodeVdW2_4_sound (n : Nat) :
    (encodeVdW2_4 n).Unsat → ForcesMonoAP4 n := by
  intro hu coloring
  apply Classical.byContradiction
  intro hn
  exact hu (extendColoring coloring) (encodeVdW2_4_model coloring hn)

end SchneewolfMath.Sat
