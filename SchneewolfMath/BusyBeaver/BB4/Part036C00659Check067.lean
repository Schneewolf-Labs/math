import SchneewolfMath.BusyBeaver.BB4.Part036C00659Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part036
theorem c659trrllrlll_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trrllrlll.values = true := by
  decide +kernel
theorem c659trrllrllr_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trrllrllr.values = true := by
  decide +kernel
theorem c659trrllrll_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trrllrll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1907809399510356867) c659trrllrlll c659trrllrllr (by decide +kernel) c659trrllrlll_closed c659trrllrllr_closed
theorem c659trrllrlrl_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trrllrlrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part036
