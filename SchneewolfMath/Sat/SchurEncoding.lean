import SchneewolfMath.Sat.Cnf

namespace SchneewolfMath.Sat

/-- `Fin n` represents 1..n by adding one; summands need not be distinct. -/
def HasMonoSchur {n : Nat} (coloring : Fin n → Fin 4) : Prop :=
  ∃ a b c : Fin n, (a.val + 1) + (b.val + 1) = c.val + 1 ∧
    coloring a = coloring b ∧ coloring b = coloring c

def ForcesMonoSchur (n : Nat) : Prop :=
  ∀ coloring : Fin n → Fin 4, HasMonoSchur coloring

/-- One-based position and color, in the requested DIMACS order. -/
def schurVar (i color : Nat) : Nat := (i - 1) * 4 + color

def schurColorClause (i : Nat) : Clause :=
  [(schurVar i 1, true), (schurVar i 2, true),
    (schurVar i 3, true), (schurVar i 4, true)]

def schurColorClauses : Nat → Cnf
  | 0 => []
  | i + 1 => schurColorClauses i ++ [schurColorClause (i + 1)]

/-- Repeated summands give a binary clause, rather than a repeated literal. -/
def schurSumClause (a b color : Nat) : Clause :=
  if a = b then [(schurVar a color, false), (schurVar (a + b) color, false)]
  else [(schurVar a color, false), (schurVar b color, false),
    (schurVar (a + b) color, false)]

def encodeSchurAt (n a : Nat) : Nat → Cnf
  | 0 => []
  | b + 1 =>
    if a ≤ b + 1 ∧ a + (b + 1) ≤ n then
      encodeSchurAt n a b ++ [schurSumClause a (b + 1) 1,
        schurSumClause a (b + 1) 2, schurSumClause a (b + 1) 3,
        schurSumClause a (b + 1) 4]
    else encodeSchurAt n a b

def encodeSchurStarts (n : Nat) : Nat → Cnf
  | 0 => []
  | a + 1 => encodeSchurStarts n a ++ encodeSchurAt n (a + 1) n

/-- Occupancy first, then all a+b=c with 1 ≤ a ≤ b and c ≤ n, four
negative clauses per sum. No at-most-one clauses or symmetry assumptions. -/
def encodeSchur (n : Nat) : Cnf := schurColorClauses n ++ encodeSchurStarts n n

def extendSchurColoring {n : Nat} (coloring : Fin n → Fin 4) : Assignment :=
  fun v => if h : (v - 1) / 4 < n then
    decide ((coloring ⟨(v - 1) / 4, h⟩).val = (v - 1) % 4) else false

private theorem extendSchurColoring_var {n : Nat} (coloring : Fin n → Fin 4)
    (i : Fin n) (color : Nat) (hcolor : color < 4) :
    extendSchurColoring coloring (schurVar (i.val + 1) (color + 1)) =
      decide ((coloring i).val = color) := by
  have hdiv : (i.val * 4 + color) / 4 = i.val := by omega
  have hmod : (i.val * 4 + color) % 4 = color := by omega
  have hsub : i.val * 4 + (color + 1) - 1 = i.val * 4 + color := by omega
  simp [extendSchurColoring, schurVar, hsub, hdiv, hmod, i.isLt]

private theorem schurColorClause_holds {n : Nat} (coloring : Fin n → Fin 4)
    (i : Fin n) : Clause.Holds (extendSchurColoring coloring) (schurColorClause (i.val + 1)) := by
  have h := (coloring i).isLt
  have cases : (coloring i).val = 0 ∨ (coloring i).val = 1 ∨
      (coloring i).val = 2 ∨ (coloring i).val = 3 := by omega
  simpa [Clause.Holds, schurColorClause, Lit.Holds,
    extendSchurColoring_var coloring i 0 (by decide),
    extendSchurColoring_var coloring i 1 (by decide),
    extendSchurColoring_var coloring i 2 (by decide),
    extendSchurColoring_var coloring i 3 (by decide)] using cases

private theorem schurSumClause_holds {n : Nat} (coloring : Fin n → Fin 4)
    (hn : ¬ HasMonoSchur coloring) (a b color : Nat)
    (ha : 0 < a) (hb : 0 < b) (hbound : a + b ≤ n) (hcolor : color < 4) :
    Clause.Holds (extendSchurColoring coloring) (schurSumClause a b (color + 1)) := by
  let x : Fin n := ⟨a - 1, by omega⟩
  let y : Fin n := ⟨b - 1, by omega⟩
  let z : Fin n := ⟨a + b - 1, by omega⟩
  have hne : (coloring x).val ≠ color ∨ (coloring y).val ≠ color ∨
      (coloring z).val ≠ color := by
    apply Classical.byContradiction
    intro h
    have hall : (coloring x).val = color ∧ (coloring y).val = color ∧
        (coloring z).val = color := by
      simpa only [not_or, Decidable.not_not] using h
    exact hn ⟨x, y, z, by dsimp [x, y, z]; omega,
      Fin.ext (hall.1.trans hall.2.1.symm), Fin.ext (hall.2.1.trans hall.2.2.symm)⟩
  have hx : x.val + 1 = a := by dsimp [x]; omega
  have hy : y.val + 1 = b := by dsimp [y]; omega
  have hz : z.val + 1 = a + b := by dsimp [z]; omega
  have ex := extendSchurColoring_var coloring x color hcolor
  have ey := extendSchurColoring_var coloring y color hcolor
  have ez := extendSchurColoring_var coloring z color hcolor
  rw [hx] at ex
  rw [hy] at ey
  rw [hz] at ez
  by_cases heq : a = b
  · have hxy : x = y := by apply Fin.ext; dsimp [x, y]; omega
    rw [schurSumClause, if_pos heq]
    simpa [Clause.Holds, Lit.Holds, ex, ez, hxy] using hne
  · simpa [schurSumClause, heq, Clause.Holds, Lit.Holds, ex, ey, ez] using hne

theorem encodeSchur_model {n : Nat} (coloring : Fin n → Fin 4)
    (hn : ¬ HasMonoSchur coloring) : satisfies (extendSchurColoring coloring) (encodeSchur n) := by
  have colorsSat : ∀ fuel, fuel ≤ n →
      satisfies (extendSchurColoring coloring) (schurColorClauses fuel) := by
    intro fuel
    induction fuel with
    | zero => simp [schurColorClauses, satisfies]
    | succ i ih =>
      intro hi clause hc
      rcases List.mem_append.mp hc with hc | hc
      · exact ih (by omega) clause hc
      · have heq : clause = schurColorClause (i + 1) := by simpa using hc
        subst clause
        exact schurColorClause_holds coloring ⟨i, by omega⟩
  have atSat : ∀ a fuel, 0 < a →
      satisfies (extendSchurColoring coloring) (encodeSchurAt n a fuel) := by
    intro a fuel ha
    induction fuel with
    | zero => simp [encodeSchurAt, satisfies]
    | succ b ih =>
      intro clause hc
      simp only [encodeSchurAt] at hc
      split at hc
      next hbound =>
        rcases List.mem_append.mp hc with hc | hc
        · exact ih clause hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl
        · exact schurSumClause_holds coloring hn a (b + 1) 0 ha (by omega) hbound.2 (by decide)
        · exact schurSumClause_holds coloring hn a (b + 1) 1 ha (by omega) hbound.2 (by decide)
        · exact schurSumClause_holds coloring hn a (b + 1) 2 ha (by omega) hbound.2 (by decide)
        · exact schurSumClause_holds coloring hn a (b + 1) 3 ha (by omega) hbound.2 (by decide)
      next => exact ih clause hc
  have startsSat : ∀ fuel, satisfies (extendSchurColoring coloring) (encodeSchurStarts n fuel) := by
    intro fuel
    induction fuel with
    | zero => simp [encodeSchurStarts, satisfies]
    | succ a ih =>
      intro clause hc
      rcases List.mem_append.mp hc with hc | hc
      · exact ih clause hc
      · exact atSat (a + 1) n (by omega) clause hc
  intro clause hc
  rcases List.mem_append.mp hc with hc | hc
  · exact colorsSat n (by omega) clause hc
  · exact startsSat n clause hc

/-- In particular, UNSAT at 45 would establish the desired Schur upper bound. -/
theorem encodeSchur_sound (n : Nat) : (encodeSchur n).Unsat → ForcesMonoSchur n := by
  intro hu coloring
  apply Classical.byContradiction
  intro hn
  exact hu (extendSchurColoring coloring) (encodeSchur_model coloring hn)

end SchneewolfMath.Sat
