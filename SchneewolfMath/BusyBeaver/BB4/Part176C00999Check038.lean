import SchneewolfMath.BusyBeaver.BB4.Part176C00999Check037
import SchneewolfMath.BusyBeaver.BB4.Part176C00999Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
theorem c999tlrrrllrl_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tlrrrllrl.values = true := by
  decide +kernel
theorem c999tlrrrllrr_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tlrrrllrr.values = true := by
  decide +kernel
theorem c999tlrrrllr_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tlrrrllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2257804647280727353) c999tlrrrllrl c999tlrrrllrr (by decide +kernel) c999tlrrrllrl_closed c999tlrrrllrr_closed
theorem c999tlrrrll_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tlrrrll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2249923347932828985) c999tlrrrlll c999tlrrrllr (by decide +kernel) c999tlrrrlll_closed c999tlrrrllr_closed
theorem c999tlrrrlrll_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tlrrrlrll.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part176
