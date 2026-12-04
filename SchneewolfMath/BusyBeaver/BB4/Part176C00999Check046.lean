import SchneewolfMath.BusyBeaver.BB4.Part176C00999Check045
import SchneewolfMath.BusyBeaver.BB4.Part176C00999Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
theorem c999trlllrlrl_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trlllrlrl.values = true := by
  decide +kernel
theorem c999trlllrlrr_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trlllrlrr.values = true := by
  decide +kernel
theorem c999trlllrlr_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trlllrlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1529348731203586637) c999trlllrlrl c999trlllrlrr (by decide +kernel) c999trlllrlrl_closed c999trlllrlrr_closed
theorem c999trlllrl_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trlllrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1885133101765855821) c999trlllrll c999trlllrlr (by decide +kernel) c999trlllrll_closed c999trlllrlr_closed
theorem c999trlllrrll_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trlllrrll.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part176
