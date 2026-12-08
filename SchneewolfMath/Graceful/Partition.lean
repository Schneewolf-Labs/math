import SchneewolfMath.Graceful.Checker

namespace SchneewolfMath.Graceful

/-- Extend every prefix by all possible choices of the next `k` parents. -/
noncomputable def extendBy {n : Nat} (pars : List (ParentArray (n + 1))) :
    (k : Nat) → List (ParentArray (n + k + 1))
  | 0 => pars
  | k + 1 => (extendBy pars k).flatMap fun par =>
      (List.finRange (n + k + 1)).map (ParentArray.snoc par)

theorem extendBy_all (n k : Nat) :
    extendBy (allParentArrays (n + 1)) k = allParentArrays (n + k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [extendBy, ih, allParentArrays]; rfl

theorem extendBy_append {n : Nat} (xs ys : List (ParentArray (n + 1))) (k : Nat) :
    extendBy (xs ++ ys) k = extendBy xs k ++ extendBy ys k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [extendBy, ih, List.flatMap_append]

theorem extendBy_nil (n k : Nat) : extendBy ([] : List (ParentArray (n + 1))) k = [] := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [extendBy, ih, List.flatMap_nil]

/-- The chunks concatenate to the original enumeration, for every prefix size
and extension depth. No factorial count is a premise of coverage. -/
theorem extendBy_partition {n : Nat} (prefixes : List (ParentArray (n + 1))) (k : Nat) :
    (prefixes.map (fun p => extendBy [p] k)).flatten = extendBy prefixes k := by
  induction prefixes with
  | nil => simp only [List.map_nil, List.flatten_nil, extendBy_nil]
  | cons p ps ih =>
      rw [List.map_cons, List.flatten_cons, ih]
      exact (extendBy_append [p] ps k).symm

theorem graceful_append {n : Nat} {xs ys : List (ParentArray n)}
    (hx : ∀ par ∈ xs, TreeIsGraceful par) (hy : ∀ par ∈ ys, TreeIsGraceful par) :
    ∀ par ∈ xs ++ ys, TreeIsGraceful par := by
  intro par hp
  exact (List.mem_append.mp hp).elim (hx par) (hy par)

theorem graceful_nil (n : Nat) : ∀ par ∈ ([] : List (ParentArray n)), TreeIsGraceful par := by
  simp

end SchneewolfMath.Graceful
