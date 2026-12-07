/-! Elementary statement vocabulary for the two-color, three-term case.
`Fin n` represents {1,...,n} by subtracting one; shifting indices preserves APs.
-/
namespace SchneewolfMath.Sat

/-- Three distinct, increasing, equally spaced indices of one color. -/
def HasMonoAP {n : Nat} (coloring : Fin n → Bool) : Prop :=
  ∃ a b c : Fin n, a.val < b.val ∧ b.val < c.val ∧
    a.val + c.val = 2 * b.val ∧ coloring a = coloring b ∧ coloring b = coloring c

def ForcesMonoAP (n : Nat) : Prop := ∀ coloring : Fin n → Bool, HasMonoAP coloring

/-- The defining least-number property of W(2,3). -/
def IsVdW23 (n : Nat) : Prop := ForcesMonoAP n ∧ ∀ m, m < n → ¬ ForcesMonoAP m

/-- The least forcing length, with zero as a fallback if it does not exist.
The theorem `vdw_2_3` proves existence as well as the value, so the fallback
is not used. This definition contains no bound or certificate. -/
noncomputable def W2_3 : Nat := by
  classical
  exact if h : ∃ n, IsVdW23 n then Classical.choose h else 0

end SchneewolfMath.Sat
