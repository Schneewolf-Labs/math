import SchneewolfMath.BusyBeaver.BB4.Part176C00999Check061
import SchneewolfMath.BusyBeaver.BB4.Part176C00999Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
theorem c999trlrrrlrl_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trlrrrlrl.values = true := by
  decide +kernel
theorem c999trlrrrlrr_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trlrrrlrr.values = true := by
  decide +kernel
theorem c999trlrrrlr_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trlrrrlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 16135634956869465) c999trlrrrlrl c999trlrrrlrr (by decide +kernel) c999trlrrrlrl_closed c999trlrrrlrr_closed
theorem c999trlrrrl_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trlrrrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2257889485777035097) c999trlrrrll c999trlrrrlr (by decide +kernel) c999trlrrrll_closed c999trlrrrlr_closed
theorem c999trlrrrrll_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trlrrrrll.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part176
