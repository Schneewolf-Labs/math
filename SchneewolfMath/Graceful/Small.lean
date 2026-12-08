import SchneewolfMath.Graceful.Certificates6

namespace SchneewolfMath.Graceful

/-- Every tree in the preceding-parent representation, through six vertices.
Coverage is allParentArrays_complete, not a Python count or a symmetry claim. -/
theorem every_tree_graceful_le_6 :
    ∀ n ≤ 6, ∀ par : ParentArray n, TreeIsGraceful par := by
  intro n hn
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact allTrees_graceful_of_check 0 certificates0 certificates0_checked
  · exact allTrees_graceful_of_check 1 certificates1 certificates1_checked
  · exact allTrees_graceful_of_check 2 certificates2 certificates2_checked
  · exact allTrees_graceful_of_check 3 certificates3 certificates3_checked
  · exact allTrees_graceful_of_check 4 certificates4 certificates4_checked
  · exact allTrees_graceful_of_check 5 certificates5 certificates5_checked
  · exact allTrees_graceful_of_check 6 certificates6 certificates6_checked

/-- Current kernel-verified bound (the numeral is deliberately explicit). -/
theorem every_tree_graceful_le_N :
    ∀ n ≤ 6, ∀ par : ParentArray n, TreeIsGraceful par :=
  every_tree_graceful_le_6

theorem allTrees_graceful (n : Nat) (h : n ≤ 6) :
    ∀ par : ParentArray n, TreeIsGraceful par :=
  every_tree_graceful_le_N n h

end SchneewolfMath.Graceful
