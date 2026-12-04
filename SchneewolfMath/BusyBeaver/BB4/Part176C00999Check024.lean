import SchneewolfMath.BusyBeaver.BB4.Part176C00999Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
theorem c999tlrllrlll_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tlrllrlll.values = true := by
  decide +kernel
theorem c999tlrllrllr_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tlrllrllr.values = true := by
  decide +kernel
theorem c999tlrllrll_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tlrllrll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 93859084556853) c999tlrllrlll c999tlrllrllr (by decide +kernel) c999tlrllrlll_closed c999tlrllrllr_closed
theorem c999tlrllrlrl_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tlrllrlrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part176
