/-! Elementary definitions for W(2,4). As in `VdWDefs`, `Fin n` represents
{1,...,n} by subtracting one; this translation preserves arithmetic progressions. -/
namespace SchneewolfMath.Sat

/-- Four distinct, increasing, equally spaced indices of one color. -/
def HasMonoAP4 {n : Nat} (coloring : Fin n → Bool) : Prop :=
  ∃ a b c d : Fin n, a.val < b.val ∧ b.val < c.val ∧ c.val < d.val ∧
    a.val + c.val = 2 * b.val ∧ b.val + d.val = 2 * c.val ∧
    coloring a = coloring b ∧ coloring b = coloring c ∧ coloring c = coloring d

def ForcesMonoAP4 (n : Nat) : Prop := ∀ coloring : Fin n → Bool, HasMonoAP4 coloring

/-- The defining least-number property of W(2,4). -/
def IsVdW24 (n : Nat) : Prop := ForcesMonoAP4 n ∧ ∀ m, m < n → ¬ ForcesMonoAP4 m

/-- The least forcing length, or zero if none exists. The theorem `vdw2_4`
proves existence and the value; this definition contains no bound or certificate. -/
noncomputable def W2_4 : Nat := by
  classical
  exact if h : ∃ n, IsVdW24 n then Classical.choose h else 0

end SchneewolfMath.Sat
