import SchneewolfMath.BusyBeaver.BB4.Part176C00999Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
theorem c999tlrrlrrll_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tlrrlrrll.values = true := by
  decide +kernel
theorem c999tlrrlrrlr_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tlrrlrrlr.values = true := by
  decide +kernel
theorem c999tlrrlrrl_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tlrrlrrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1020317504358372665) c999tlrrlrrll c999tlrrlrrlr (by decide +kernel) c999tlrrlrrll_closed c999tlrrlrrlr_closed
theorem c999tlrrlrrrl_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tlrrlrrrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part176
