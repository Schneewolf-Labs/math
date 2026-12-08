import SchneewolfMath.Graceful.Certificates7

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

/-- Extension of the committed six-vertex milestone by 720 checked arrays. -/
theorem every_tree_graceful_le_7 :
    ∀ n ≤ 7, ∀ par : ParentArray n, TreeIsGraceful par := by
  intro n hn
  by_cases h6 : n ≤ 6
  · exact every_tree_graceful_le_6 n h6
  · have heq : n = 7 := by omega
    subst n
    exact allTrees_graceful_of_check 7 certificates7 certificates7_checked

/-- Current kernel-verified bound (the numeral is deliberately explicit). -/
theorem every_tree_graceful_le_N :
    ∀ n ≤ 7, ∀ par : ParentArray n, TreeIsGraceful par :=
  every_tree_graceful_le_7

theorem allTrees_graceful (n : Nat) (h : n ≤ 7) :
    ∀ par : ParentArray n, TreeIsGraceful par :=
  every_tree_graceful_le_N n h

end SchneewolfMath.Graceful
