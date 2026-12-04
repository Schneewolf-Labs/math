import SchneewolfMath.BusyBeaver.BB4.Part036C00659Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part036
theorem c659trlrrllll_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trlrrllll.values = true := by
  decide +kernel
theorem c659trlrrlllr_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trlrrlllr.values = true := by
  decide +kernel
theorem c659trlrrlll_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trlrrlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 690626684432999803) c659trlrrllll c659trlrrlllr (by decide +kernel) c659trlrrllll_closed c659trlrrlllr_closed
theorem c659trlrrllrl_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trlrrllrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part036
