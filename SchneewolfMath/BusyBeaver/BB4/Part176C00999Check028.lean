import SchneewolfMath.BusyBeaver.BB4.Part176C00999Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
theorem c999tlrlrlrll_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tlrlrlrll.values = true := by
  decide +kernel
theorem c999tlrlrlrlr_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tlrlrlrlr.values = true := by
  decide +kernel
theorem c999tlrlrlrl_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tlrlrlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 249165101978937) c999tlrlrlrll c999tlrlrlrlr (by decide +kernel) c999tlrlrlrll_closed c999tlrlrlrlr_closed
theorem c999tlrlrlrrl_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tlrlrlrrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part176
