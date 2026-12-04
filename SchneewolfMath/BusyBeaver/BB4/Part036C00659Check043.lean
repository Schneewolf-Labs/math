import SchneewolfMath.BusyBeaver.BB4.Part036C00659Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part036
theorem c659trlllllll_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trlllllll.values = true := by
  decide +kernel
theorem c659trllllllr_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trllllllr.values = true := by
  decide +kernel
theorem c659trllllll_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trllllll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1387769833001111655) c659trlllllll c659trllllllr (by decide +kernel) c659trlllllll_closed c659trllllllr_closed
theorem c659trlllllrl_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trlllllrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part036
