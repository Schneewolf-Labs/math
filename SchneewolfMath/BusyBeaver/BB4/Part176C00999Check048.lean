import SchneewolfMath.BusyBeaver.BB4.Part176C00999Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
theorem c999trllrllll_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trllrllll.values = true := by
  decide +kernel
theorem c999trllrlllr_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trllrlllr.values = true := by
  decide +kernel
theorem c999trllrlll_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trllrlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 6089770868723285) c999trllrllll c999trllrlllr (by decide +kernel) c999trllrllll_closed c999trllrlllr_closed
theorem c999trllrllrl_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trllrllrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part176
