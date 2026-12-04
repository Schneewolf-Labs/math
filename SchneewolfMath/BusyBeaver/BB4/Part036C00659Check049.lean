import SchneewolfMath.BusyBeaver.BB4.Part036C00659Check048
import SchneewolfMath.BusyBeaver.BB4.Part036C00659Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part036
theorem c659trllrllrl_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trllrllrl.values = true := by
  decide +kernel
theorem c659trllrllrr_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trllrllrr.values = true := by
  decide +kernel
theorem c659trllrllr_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trllrllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1843757371127031147) c659trllrllrl c659trllrllrr (by decide +kernel) c659trllrllrl_closed c659trllrllrr_closed
theorem c659trllrll_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trllrll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1835876071779132779) c659trllrlll c659trllrllr (by decide +kernel) c659trllrlll_closed c659trllrllr_closed
theorem c659trllrlrll_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trllrlrll.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part036
