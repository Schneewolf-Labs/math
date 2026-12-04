import SchneewolfMath.BusyBeaver.BB4.Part176C00999Check002
import SchneewolfMath.BusyBeaver.BB4.Part176C00999Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
theorem c999tllllrllr_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tllllrllr.values = true := by
  decide +kernel
theorem c999tllllrll_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tllllrll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 755851921789915960) c999tllllrlll c999tllllrllr (by decide +kernel) c999tllllrlll_closed c999tllllrllr_closed
theorem c999tllllrlrl_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tllllrlrl.values = true := by
  decide +kernel
theorem c999tllllrlrr_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tllllrlrr.values = true := by
  decide +kernel
theorem c999tllllrlr_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tllllrlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 23876519731761976) c999tllllrlrl c999tllllrlrr (by decide +kernel) c999tllllrlrl_closed c999tllllrlrr_closed
theorem c999tllllrl_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tllllrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1024748760356721464) c999tllllrll c999tllllrlr (by decide +kernel) c999tllllrll_closed c999tllllrlr_closed
end SchneewolfMath.BusyBeaver.BB4.Part176
