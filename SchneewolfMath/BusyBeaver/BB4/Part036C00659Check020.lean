import SchneewolfMath.BusyBeaver.BB4.Part036C00659Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part036
theorem c659tllrrrrll_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tllrrrrll.values = true := by
  decide +kernel
theorem c659tllrrrrlr_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tllrrrrlr.values = true := by
  decide +kernel
theorem c659tllrrrrl_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tllrrrrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 682758088655643514) c659tllrrrrll c659tllrrrrlr (by decide +kernel) c659tllrrrrll_closed c659tllrrrrlr_closed
theorem c659tllrrrrrl_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tllrrrrrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part036
