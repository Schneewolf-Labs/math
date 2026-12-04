import SchneewolfMath.BusyBeaver.BB4.Part036C00659Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part036
theorem c659tlrlrlrll_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tlrlrlrll.values = true := by
  decide +kernel
theorem c659tlrlrlrlr_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tlrlrlrlr.values = true := by
  decide +kernel
theorem c659tlrlrlrl_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tlrlrlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 667000437762171770) c659tlrlrlrll c659tlrlrlrlr (by decide +kernel) c659tlrlrlrll_closed c659tlrlrlrlr_closed
theorem c659tlrlrlrrl_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tlrlrlrrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part036
