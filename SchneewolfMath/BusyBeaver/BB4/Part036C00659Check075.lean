import SchneewolfMath.BusyBeaver.BB4.Part036C00659Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part036
theorem c659trrrlllll_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trrrlllll.values = true := by
  decide +kernel
theorem c659trrrllllr_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trrrllllr.values = true := by
  decide +kernel
theorem c659trrrllll_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trrrllll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 10790948397702807) c659trrrlllll c659trrrllllr (by decide +kernel) c659trrrlllll_closed c659trrrllllr_closed
theorem c659trrrlllrl_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trrrlllrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part036
