import SchneewolfMath.BusyBeaver.BB4.Part176C00999Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
theorem c999trllllrll_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trllllrll.values = true := by
  decide +kernel
theorem c999trllllrlr_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trllllrlr.values = true := by
  decide +kernel
theorem c999trllllrl_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trllllrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 736711898251496013) c999trllllrll c999trllllrlr (by decide +kernel) c999trllllrll_closed c999trllllrlr_closed
theorem c999trllllrrl_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trllllrrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part176
