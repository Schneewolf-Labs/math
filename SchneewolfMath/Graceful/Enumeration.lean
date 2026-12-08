import SchneewolfMath.Graceful.Defs

namespace SchneewolfMath.Graceful

/-- Structural enumeration of every possible choice of each preceding parent.
For n ≥ 1 this has (n-1)! entries; no symmetry pruning is used. -/
noncomputable def allParentArrays : (n : Nat) → List (ParentArray n)
  | 0 => [.empty]
  | 1 => [.root]
  | n + 2 => (allParentArrays (n + 1)).flatMap fun par =>
      (List.finRange (n + 1)).map (ParentArray.snoc par)

/-- Completeness for every n, independently of any generated certificates. -/
theorem allParentArrays_complete {n : Nat} (par : ParentArray n) :
    par ∈ allParentArrays n := by
  induction par with
  | empty => simp [allParentArrays]
  | root => simp [allParentArrays]
  | snoc par p ih =>
    simp only [allParentArrays, List.mem_flatMap, List.mem_map]
    exact ⟨par, ih, p, by simp only [List.finRange, List.mem_ofFn]; exact ⟨p, rfl⟩, rfl⟩

end SchneewolfMath.Graceful
