import SchneewolfMath.BusyBeaver.BB4.Part176C00999Check021
import SchneewolfMath.BusyBeaver.BB4.Part176C00999Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
theorem c999tlrllllrl_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tlrllllrl.values = true := by
  decide +kernel
theorem c999tlrllllrr_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tlrllllrr.values = true := by
  decide +kernel
theorem c999tlrllllr_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tlrllllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 960853991382897961) c999tlrllllrl c999tlrllllrr (by decide +kernel) c999tlrllllrl_closed c999tlrllllrr_closed
theorem c999tlrllll_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tlrllll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1542856282290312489) c999tlrlllll c999tlrllllr (by decide +kernel) c999tlrlllll_closed c999tlrllllr_closed
theorem c999tlrlllrll_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tlrlllrll.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part176
