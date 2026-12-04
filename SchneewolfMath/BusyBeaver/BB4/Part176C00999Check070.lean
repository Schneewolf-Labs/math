import SchneewolfMath.BusyBeaver.BB4.Part176C00999Check069
import SchneewolfMath.BusyBeaver.BB4.Part176C00999Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
theorem c999trrlrllrl_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trrlrllrl.values = true := by
  decide +kernel
theorem c999trrlrllrr_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trrlrllrr.values = true := by
  decide +kernel
theorem c999trrlrllr_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trrlrllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 16135733733805693) c999trrlrllrl c999trrlrllrr (by decide +kernel) c999trrlrllrl_closed c999trrlrllrr_closed
theorem c999trrlrll_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trrlrll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 972111890939694717) c999trrlrlll c999trrlrllr (by decide +kernel) c999trrlrlll_closed c999trrlrllr_closed
theorem c999trrlrlrll_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trrlrlrll.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part176
