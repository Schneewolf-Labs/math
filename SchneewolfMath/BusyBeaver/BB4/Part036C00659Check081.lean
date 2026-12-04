import SchneewolfMath.BusyBeaver.BB4.Part036C00659Check080
import SchneewolfMath.BusyBeaver.BB4.Part036C00659Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part036
theorem c659trrrrllrl_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trrrrllrl.values = true := by
  decide +kernel
theorem c659trrrrllrr_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trrrrllrr.values = true := by
  decide +kernel
theorem c659trrrrllr_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trrrrllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1835876071779131031) c659trrrrllrl c659trrrrllrr (by decide +kernel) c659trrrrllrl_closed c659trrrrllrr_closed
theorem c659trrrrll_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trrrrll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 677325067638070935) c659trrrrlll c659trrrrllr (by decide +kernel) c659trrrrlll_closed c659trrrrllr_closed
theorem c659trrrrlrll_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trrrrlrll.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part036
