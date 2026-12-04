import SchneewolfMath.BusyBeaver.BB4.Part176C00999Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
theorem c999trrrrllll_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trrrrllll.values = true := by
  decide +kernel
theorem c999trrrrlllr_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trrrrlllr.values = true := by
  decide +kernel
theorem c999trrrrlll_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trrrrlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 744593149561951787) c999trrrrllll c999trrrrlllr (by decide +kernel) c999trrrrllll_closed c999trrrrlllr_closed
theorem c999trrrrllrl_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trrrrllrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part176
