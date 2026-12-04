import SchneewolfMath.BusyBeaver.BB4.Part036C00659Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part036
theorem c659trrrrrlll_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trrrrrlll.values = true := by
  decide +kernel
theorem c659trrrrrllr_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trrrrrllr.values = true := by
  decide +kernel
theorem c659trrrrrll_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trrrrrll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2700375610333126295) c659trrrrrlll c659trrrrrllr (by decide +kernel) c659trrrrrlll_closed c659trrrrrllr_closed
theorem c659trrrrrlrl_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trrrrrlrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part036
