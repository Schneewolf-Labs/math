import SchneewolfMath.BusyBeaver.BB4.Part036C00659Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part036
theorem c659tllllrrll_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tllllrrll.values = true := by
  decide +kernel
theorem c659tllllrrlr_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tllllrrlr.values = true := by
  decide +kernel
theorem c659tllllrrl_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tllllrrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 690714704550041996) c659tllllrrll c659tllllrrlr (by decide +kernel) c659tllllrrll_closed c659tllllrrlr_closed
theorem c659tllllrrrl_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tllllrrrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part036
