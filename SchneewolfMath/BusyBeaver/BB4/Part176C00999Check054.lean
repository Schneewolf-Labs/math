import SchneewolfMath.BusyBeaver.BB4.Part176C00999Check053
import SchneewolfMath.BusyBeaver.BB4.Part176C00999Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
theorem c999trlrlllrl_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trlrlllrl.values = true := by
  decide +kernel
theorem c999trlrlllrr_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trlrlllrr.values = true := by
  decide +kernel
theorem c999trlrlllr_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trlrlllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1529153893507059285) c999trlrlllrl c999trlrlllrr (by decide +kernel) c999trlrlllrl_closed c999trlrlllrr_closed
theorem c999trlrlll_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trlrlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1528395505361800789) c999trlrllll c999trlrlllr (by decide +kernel) c999trlrllll_closed c999trlrlllr_closed
theorem c999trlrllrll_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trlrllrll.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part176
