import SchneewolfMath.Graceful.Partition

namespace SchneewolfMath.Graceful

/-- Grouping adjacent prefixes changes only module size, not coverage. -/
theorem extendBy_groups {n : Nat} (groups : List (List (ParentArray (n + 1))))
    (k : Nat) :
    (groups.map (fun ps => extendBy ps k)).flatten = extendBy groups.flatten k := by
  induction groups with
  | nil => simp only [List.map_nil, List.flatten_nil, extendBy_nil]
  | cons ps groups ih =>
      rw [List.map_cons, List.flatten_cons, List.flatten_cons, ih, extendBy_append]

end SchneewolfMath.Graceful
