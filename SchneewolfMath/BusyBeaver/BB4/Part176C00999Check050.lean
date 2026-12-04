import SchneewolfMath.BusyBeaver.BB4.Part176C00999Check049
import SchneewolfMath.BusyBeaver.BB4.Part176C00999Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
theorem c999trllrlrrl_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trllrlrrl.values = true := by
  decide +kernel
theorem c999trllrlrrr_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trllrlrrr.values = true := by
  decide +kernel
theorem c999trllrlrr_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trllrlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1529151969361710677) c999trllrlrrl c999trllrlrrr (by decide +kernel) c999trllrlrrl_closed c999trllrlrrr_closed
theorem c999trllrlr_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trllrlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 972024754643193429) c999trllrlrl c999trllrlrr (by decide +kernel) c999trllrlrl_closed c999trllrlrr_closed
theorem c999trllrl_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trllrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1529345208530292309) c999trllrll c999trllrlr (by decide +kernel) c999trllrll_closed c999trllrlr_closed
theorem c999trllrrlll_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trllrrlll.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part176
