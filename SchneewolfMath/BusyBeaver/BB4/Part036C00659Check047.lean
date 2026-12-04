import SchneewolfMath.BusyBeaver.BB4.Part036C00659Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part036
theorem c659trlllrrll_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trlllrrll.values = true := by
  decide +kernel
theorem c659trlllrrlr_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trlllrrlr.values = true := by
  decide +kernel
theorem c659trlllrrl_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trlllrrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1387644763553457515) c659trlllrrll c659trlllrrlr (by decide +kernel) c659trlllrrll_closed c659trlllrrlr_closed
theorem c659trlllrrrl_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trlllrrrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part036
