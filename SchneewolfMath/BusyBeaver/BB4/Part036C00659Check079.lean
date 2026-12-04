import SchneewolfMath.BusyBeaver.BB4.Part036C00659Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part036
theorem c659trrrlrrll_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trrrlrrll.values = true := by
  decide +kernel
theorem c659trrrlrrlr_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trrrlrrlr.values = true := by
  decide +kernel
theorem c659trrrlrrl_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trrrlrrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1403336993505074839) c659trrrlrrll c659trrrlrrlr (by decide +kernel) c659trrrlrrll_closed c659trrrlrrlr_closed
theorem c659trrrlrrrl_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trrrlrrrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part036
