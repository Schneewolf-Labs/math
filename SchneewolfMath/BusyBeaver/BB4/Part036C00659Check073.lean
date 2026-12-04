import SchneewolfMath.BusyBeaver.BB4.Part036C00659Check072
import SchneewolfMath.BusyBeaver.BB4.Part036C00659Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part036
theorem c659trrlrrlrl_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trrlrrlrl.values = true := by
  decide +kernel
theorem c659trrlrrlrr_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trrlrrlrr.values = true := by
  decide +kernel
theorem c659trrlrrlr_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trrlrrlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 667188120185790103) c659trrlrrlrl c659trrlrrlrr (by decide +kernel) c659trrlrrlrl_closed c659trrlrrlrr_closed
theorem c659trrlrrl_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trrlrrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2540305964695) c659trrlrrll c659trrlrrlr (by decide +kernel) c659trrlrrll_closed c659trrlrrlr_closed
theorem c659trrlrrrll_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trrlrrrll.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part036
