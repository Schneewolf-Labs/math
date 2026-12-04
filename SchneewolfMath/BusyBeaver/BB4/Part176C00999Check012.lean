import SchneewolfMath.BusyBeaver.BB4.Part176C00999Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
theorem c999tllrllrll_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tllrllrll.values = true := by
  decide +kernel
theorem c999tllrllrlr_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tllrllrlr.values = true := by
  decide +kernel
theorem c999tllrllrl_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tllrllrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1885309023626302264) c999tllrllrll c999tllrllrlr (by decide +kernel) c999tllrllrll_closed c999tllrllrlr_closed
theorem c999tllrllrrl_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tllrllrrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part176
