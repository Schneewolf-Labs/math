import SchneewolfMath.Sat.Cnf
import SchneewolfMath.Sat.VdW3Defs

namespace SchneewolfMath.Sat

/-- One-based DIMACS variable for zero-based position and color. -/
def color3Var (i c : Nat) : Nat := 3 * i + c + 1

def color3Clause (i : Nat) : Clause :=
  [(color3Var i 0, true), (color3Var i 1, true), (color3Var i 2, true)]

def color3Clauses : Nat → Cnf
  | 0 => []
  | i + 1 => color3Clauses i ++ [color3Clause i]

def ap3ColorClause (a d c : Nat) : Clause :=
  [(color3Var a c, false), (color3Var (a + d) c, false),
    (color3Var (a + 2 * d) c, false)]

def encode3At (n a : Nat) : Nat → Cnf
  | 0 => []
  | d + 1 =>
    if a + 2 * (d + 1) < n then
      encode3At n a d ++ [ap3ColorClause a (d + 1) 0,
        ap3ColorClause a (d + 1) 1, ap3ColorClause a (d + 1) 2]
    else encode3At n a d

def encode3Starts (n : Nat) : Nat → Cnf
  | 0 => []
  | a + 1 => encode3Starts n a ++ encode3At n a n

/-- At least one color at each position, then no monochromatic 3-AP in each
color. No at-most-one clauses or symmetry cuts are needed for soundness. -/
def encodeVdW3_3 (n : Nat) : Cnf := color3Clauses n ++ encode3Starts n n

def extendColoring3 {n : Nat} (coloring : Fin n → Fin 3) : Assignment :=
  fun v => if h : (v - 1) / 3 < n then
    decide ((coloring ⟨(v - 1) / 3, h⟩).val = (v - 1) % 3) else false

private theorem extendColoring3_var {n : Nat} (coloring : Fin n → Fin 3)
    (i : Fin n) (c : Nat) (hc : c < 3) :
    extendColoring3 coloring (color3Var i.val c) = decide ((coloring i).val = c) := by
  have hdiv : (3 * i.val + c) / 3 = i.val := by omega
  have hmod : (3 * i.val + c) % 3 = c := by omega
  simp [extendColoring3, color3Var, hdiv, hmod, i.isLt]

private theorem color3Clause_holds {n : Nat} (coloring : Fin n → Fin 3)
    (i : Fin n) : Clause.Holds (extendColoring3 coloring) (color3Clause i.val) := by
  have h := (coloring i).isLt
  have cases : (coloring i).val = 0 ∨ (coloring i).val = 1 ∨ (coloring i).val = 2 := by omega
  simpa [Clause.Holds, color3Clause, Lit.Holds,
    extendColoring3_var coloring i 0 (by decide),
    extendColoring3_var coloring i 1 (by decide),
    extendColoring3_var coloring i 2 (by decide)] using cases

private theorem ap3ColorClause_holds {n : Nat} (coloring : Fin n → Fin 3)
    (hn : ¬ HasMonoAP3 coloring) (a d c : Nat) (hd : 0 < d)
    (hbound : a + 2 * d < n) (hc : c < 3) :
    Clause.Holds (extendColoring3 coloring) (ap3ColorClause a d c) := by
  let x : Fin n := ⟨a, by omega⟩
  let y : Fin n := ⟨a + d, by omega⟩
  let z : Fin n := ⟨a + 2 * d, hbound⟩
  have hne : (coloring x).val ≠ c ∨ (coloring y).val ≠ c ∨ (coloring z).val ≠ c := by
    apply Classical.byContradiction
    intro h
    have hall : (coloring x).val = c ∧ (coloring y).val = c ∧ (coloring z).val = c := by
      simpa only [not_or, Decidable.not_not] using h
    exact hn ⟨x, y, z, by dsimp [x, y]; omega, by dsimp [y, z]; omega,
      by dsimp [x, y, z]; omega,
      Fin.ext (hall.1.trans hall.2.1.symm), Fin.ext (hall.2.1.trans hall.2.2.symm)⟩
  change Clause.Holds (extendColoring3 coloring)
    [(color3Var x.val c, false), (color3Var y.val c, false), (color3Var z.val c, false)]
  simpa [Clause.Holds, Lit.Holds, extendColoring3_var coloring x c hc,
    extendColoring3_var coloring y c hc, extendColoring3_var coloring z c hc] using hne

theorem encodeVdW3_3_model {n : Nat} (coloring : Fin n → Fin 3)
    (hn : ¬ HasMonoAP3 coloring) :
    satisfies (extendColoring3 coloring) (encodeVdW3_3 n) := by
  have colorsSat : ∀ fuel, fuel ≤ n →
      satisfies (extendColoring3 coloring) (color3Clauses fuel) := by
    intro fuel
    induction fuel with
    | zero => simp [color3Clauses, satisfies]
    | succ i ih =>
      intro hi c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact ih (by omega) c hc
      · have heq : c = color3Clause i := by simpa using hc
        subst c
        exact color3Clause_holds coloring ⟨i, by omega⟩
  have atSat : ∀ a fuel, satisfies (extendColoring3 coloring) (encode3At n a fuel) := by
    intro a fuel
    induction fuel with
    | zero => simp [encode3At, satisfies]
    | succ d ih =>
      intro c hc
      simp only [encode3At] at hc
      split at hc
      next hbound =>
        rcases List.mem_append.mp hc with hc | hc
        · exact ih c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl
        · exact ap3ColorClause_holds coloring hn a (d + 1) 0 (by omega) hbound (by decide)
        · exact ap3ColorClause_holds coloring hn a (d + 1) 1 (by omega) hbound (by decide)
        · exact ap3ColorClause_holds coloring hn a (d + 1) 2 (by omega) hbound (by decide)
      next => exact ih c hc
  have startsSat : ∀ fuel, satisfies (extendColoring3 coloring) (encode3Starts n fuel) := by
    intro fuel
    induction fuel with
    | zero => simp [encode3Starts, satisfies]
    | succ a ih =>
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact ih c hc
      · exact atSat a n c hc
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact colorsSat n (by omega) c hc
  · exact startsSat n c hc

/-- UNSAT of the encoding forces a monochromatic three-term AP in every
proper three-coloring. -/
theorem encodeVdW3_3_sound (n : Nat) :
    (encodeVdW3_3 n).Unsat → ForcesMonoAP3 n := by
  intro hu coloring
  apply Classical.byContradiction
  intro hn
  exact hu (extendColoring3 coloring) (encodeVdW3_3_model coloring hn)

end SchneewolfMath.Sat
