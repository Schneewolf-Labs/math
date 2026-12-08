import SchneewolfMath.Graceful.Small8
import SchneewolfMath.Graceful.Statement
import SchneewolfMath.Graceful.Certificates9

namespace SchneewolfMath.Graceful

/-- Offline extension: 40,320 arrays in 240 independent checked chunks. -/
theorem every_tree_graceful_le_9 :
    ∀ n ≤ 9, ∀ par : ParentArray n, TreeIsGraceful par := by
  intro n hn
  by_cases h8 : n ≤ 8
  · exact every_tree_graceful_le_8 n h8
  · have heq : n = 9 := by omega
    subst n
    exact allParentArrays9_graceful

/-- Current kernel-verified bound; the proof is built by the offline target. -/
theorem every_tree_graceful_le_N :
    ∀ n ≤ 9, ∀ par : ParentArray n, TreeIsGraceful par :=
  every_tree_graceful_le_9

theorem allTrees_graceful (n : Nat) (h : n ≤ 9) :
    ∀ par : ParentArray n, TreeIsGraceful par :=
  every_tree_graceful_le_N n h

/-- Connect the CI-compiled proposition with its offline proof. -/
theorem currentGracefulBound_proved : CurrentGracefulBound :=
  every_tree_graceful_le_N

end SchneewolfMath.Graceful
