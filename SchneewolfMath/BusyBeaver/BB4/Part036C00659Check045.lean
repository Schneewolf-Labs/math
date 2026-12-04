import SchneewolfMath.BusyBeaver.BB4.Part036C00659Check044
import SchneewolfMath.BusyBeaver.BB4.Part036C00659Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part036
theorem c659trllllrrl_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trllllrrl.values = true := by
  decide +kernel
theorem c659trllllrrr_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trllllrrr.values = true := by
  decide +kernel
theorem c659trllllrr_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trllllrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 42313671888135531) c659trllllrrl c659trllllrrr (by decide +kernel) c659trllllrrl_closed c659trllllrrr_closed
theorem c659trllllr_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trllllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 34432372540237163) c659trllllrl c659trllllrr (by decide +kernel) c659trllllrl_closed c659trllllrr_closed
theorem c659trllll_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trllll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 162794125714795) c659trlllll c659trllllr (by decide +kernel) c659trlllll_closed c659trllllr_closed
theorem c659trlllrlll_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trlllrlll.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part036
