import SchneewolfMath.BusyBeaver.BB4.Part036C00659Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part036
theorem c659tllrllrll_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tllrllrll.values = true := by
  decide +kernel
theorem c659tllrllrlr_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tllrllrlr.values = true := by
  decide +kernel
theorem c659tllrllrl_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tllrllrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 10792266934739049) c659tllrllrll c659tllrllrlr (by decide +kernel) c659tllrllrll_closed c659tllrllrlr_closed
theorem c659tllrllrrl_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tllrllrrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part036
