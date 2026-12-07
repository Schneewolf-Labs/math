/-!
The trusted statement vocabulary for propositional certificates. Variables are
natural numbers (including zero); a literal's Boolean is its required value.
-/
namespace SchneewolfMath.Sat

abbrev Lit := Nat × Bool
abbrev Clause := List Lit
abbrev Cnf := List Clause
abbrev Assignment := Nat → Bool

def Lit.Holds (a : Assignment) (l : Lit) : Prop := a l.1 = l.2

def Clause.Holds (a : Assignment) (c : Clause) : Prop :=
  ∃ l ∈ c, Lit.Holds a l

def satisfies (a : Assignment) (c : Cnf) : Prop :=
  ∀ clause ∈ c, Clause.Holds a clause

def Cnf.Unsat (c : Cnf) : Prop := ∀ a, ¬ satisfies a c

end SchneewolfMath.Sat
