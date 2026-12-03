import SchneewolfMath.BusyBeaver.Enumeration
import SchneewolfMath.BusyBeaver.Champions

set_option maxHeartbeats 0
set_option maxRecDepth 10000

namespace SchneewolfMath.BusyBeaver

-- One closed computation, reduced by Lean's kernel.
theorem all2_checked : checkAll2 = true := by decide +kernel

theorem bb2 : (∃ M : Machine 2, HaltsIn M 6) ∧
    ∀ (M : Machine 2) (k : Nat), HaltsIn M k → k ≤ 6 :=
  ⟨⟨champion2, champion2_halts⟩, checkAll2_sound all2_checked⟩

end SchneewolfMath.BusyBeaver
