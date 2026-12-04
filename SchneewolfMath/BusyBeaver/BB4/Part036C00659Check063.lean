import SchneewolfMath.BusyBeaver.BB4.Part036C00659Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part036
theorem c659trlrrrrll_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trlrrrrll.values = true := by
  decide +kernel
theorem c659trlrrrrlr_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trlrrrrlr.values = true := by
  decide +kernel
theorem c659trlrrrrl_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trlrrrrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1195237594543641475) c659trlrrrrll c659trlrrrrlr (by decide +kernel) c659trlrrrrll_closed c659trlrrrrlr_closed
theorem c659trlrrrrrl_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trlrrrrrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part036
