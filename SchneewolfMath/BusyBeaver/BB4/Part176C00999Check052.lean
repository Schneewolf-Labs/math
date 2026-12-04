import SchneewolfMath.BusyBeaver.BB4.Part176C00999Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
theorem c999trllrrrll_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trllrrrll.values = true := by
  decide +kernel
theorem c999trllrrrlr_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trllrrrlr.values = true := by
  decide +kernel
theorem c999trllrrrl_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trllrrrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1885129853970468437) c999trllrrrll c999trllrrrlr (by decide +kernel) c999trllrrrll_closed c999trllrrrlr_closed
theorem c999trllrrrrl_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trllrrrrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part176
