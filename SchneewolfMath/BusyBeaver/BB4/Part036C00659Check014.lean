import SchneewolfMath.BusyBeaver.BB4.Part036C00659Check013
import SchneewolfMath.BusyBeaver.BB4.Part036C00659Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part036
theorem c659tllrlrlrl_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tllrlrlrl.values = true := by
  decide +kernel
theorem c659tllrlrlrr_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tllrlrlrr.values = true := by
  decide +kernel
theorem c659tllrlrlr_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tllrlrlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2700370721717625666) c659tllrlrlrl c659tllrlrlrr (by decide +kernel) c659tllrlrlrl_closed c659tllrlrlrr_closed
theorem c659tllrlrl_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tllrlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2684608123021828930) c659tllrlrll c659tllrlrlr (by decide +kernel) c659tllrlrll_closed c659tllrlrlr_closed
theorem c659tllrlrrll_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tllrlrrll.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part036
