import SchneewolfMath.BusyBeaver.BB4.Part176C00999Check013
import SchneewolfMath.BusyBeaver.BB4.Part176C00999Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
theorem c999tllrlrlrl_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tllrlrlrl.values = true := by
  decide +kernel
theorem c999tllrlrlrr_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tllrlrlrr.values = true := by
  decide +kernel
theorem c999tllrlrlr_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tllrlrlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2257663859052876648) c999tllrlrlrl c999tllrlrlrr (by decide +kernel) c999tllrlrlrl_closed c999tllrlrlrr_closed
theorem c999tllrlrl_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tllrlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 5864045367628648) c999tllrlrll c999tllrlrlr (by decide +kernel) c999tllrlrll_closed c999tllrlrlr_closed
theorem c999tllrlrrll_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tllrlrrll.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part176
