import SchneewolfMath.BusyBeaver.BB4.Part176C00999Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
theorem c999trrrllrll_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trrrllrll.values = true := by
  decide +kernel
theorem c999trrrllrlr_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trrrllrlr.values = true := by
  decide +kernel
theorem c999trrrllrl_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trrrllrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1897516626351590734) c999trrrllrll c999trrrllrlr (by decide +kernel) c999trrrllrll_closed c999trrrllrlr_closed
theorem c999trrrllrrl_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trrrllrrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part176
