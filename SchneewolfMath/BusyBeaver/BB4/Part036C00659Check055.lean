import SchneewolfMath.BusyBeaver.BB4.Part036C00659Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part036
theorem c659trlrllrll_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trlrllrll.values = true := by
  decide +kernel
theorem c659trlrllrlr_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trlrllrlr.values = true := by
  decide +kernel
theorem c659trlrllrl_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trlrllrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1182537466461611387) c659trlrllrll c659trlrllrlr (by decide +kernel) c659trlrllrll_closed c659trlrllrlr_closed
theorem c659trlrllrrl_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trlrllrrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part036
