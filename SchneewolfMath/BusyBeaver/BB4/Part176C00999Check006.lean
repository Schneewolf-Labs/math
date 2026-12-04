import SchneewolfMath.BusyBeaver.BB4.Part176C00999Check005
import SchneewolfMath.BusyBeaver.BB4.Part176C00999Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
theorem c999tlllrllrl_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tlllrllrl.values = true := by
  decide +kernel
theorem c999tlllrllrr_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tlllrllrr.values = true := by
  decide +kernel
theorem c999tlllrllr_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tlllrllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 972024978781606712) c999tlllrllrl c999tlllrllrr (by decide +kernel) c999tlllrllrl_closed c999tlllrllrr_closed
theorem c999tlllrll_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tlllrll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1032823573751108408) c999tlllrlll c999tlllrllr (by decide +kernel) c999tlllrlll_closed c999tlllrllr_closed
theorem c999tlllrlrll_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tlllrlrll.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part176
