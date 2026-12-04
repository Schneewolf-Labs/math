import SchneewolfMath.BusyBeaver.BB4.Part036C00659Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part036
theorem c659trrlrlrll_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trrlrlrll.values = true := by
  decide +kernel
theorem c659trrlrlrlr_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trrlrlrlr.values = true := by
  decide +kernel
theorem c659trrlrlrl_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trrlrlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1835752985663642255) c659trrlrlrll c659trrlrlrlr (by decide +kernel) c659trrlrlrll_closed c659trrlrlrlr_closed
theorem c659trrlrlrrl_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trrlrlrrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part036
