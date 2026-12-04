import SchneewolfMath.BusyBeaver.BB4.Part176C00999Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
theorem c999tlrrrrlll_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tlrrrrlll.values = true := by
  decide +kernel
theorem c999tlrrrrllr_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tlrrrrllr.values = true := by
  decide +kernel
theorem c999tlrrrrll_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tlrrrrll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1542859580825195833) c999tlrrrrlll c999tlrrrrllr (by decide +kernel) c999tlrrrrlll_closed c999tlrrrrllr_closed
theorem c999tlrrrrlrl_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tlrrrrlrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part176
