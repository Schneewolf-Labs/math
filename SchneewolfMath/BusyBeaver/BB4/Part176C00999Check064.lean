import SchneewolfMath.BusyBeaver.BB4.Part176C00999Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
theorem c999trrllllll_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trrllllll.values = true := by
  decide +kernel
theorem c999trrlllllr_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trrlllllr.values = true := by
  decide +kernel
theorem c999trrlllll_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trrlllll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 5881688293168489) c999trrllllll c999trrlllllr (by decide +kernel) c999trrllllll_closed c999trrlllllr_closed
theorem c999trrllllrl_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trrllllrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part176
