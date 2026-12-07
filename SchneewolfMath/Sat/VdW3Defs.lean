/-! Three-color, three-term van der Waerden vocabulary. `Fin n` represents
{1,...,n} by subtracting one; translating indices preserves progressions. -/
namespace SchneewolfMath.Sat

/-- Three distinct increasing equally spaced indices of one color. -/
def HasMonoAP3 {n : Nat} (coloring : Fin n → Fin 3) : Prop :=
  ∃ a b c : Fin n, a.val < b.val ∧ b.val < c.val ∧
    a.val + c.val = 2 * b.val ∧ coloring a = coloring b ∧ coloring b = coloring c

def ForcesMonoAP3 (n : Nat) : Prop := ∀ coloring : Fin n → Fin 3, HasMonoAP3 coloring

def IsVdW33 (n : Nat) : Prop := ForcesMonoAP3 n ∧ ∀ m, m < n → ¬ ForcesMonoAP3 m

/-- The least forcing length, or zero if none exists. No bound or certificate
is built into this definition. -/
noncomputable def W3_3 : Nat := by
  classical
  exact if h : ∃ n, IsVdW33 n then Classical.choose h else 0

end SchneewolfMath.Sat
