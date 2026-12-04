import SchneewolfMath.BusyBeaver.BB4.Part176C00999Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
theorem c999trrllrrll_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trrllrrll.values = true := by
  decide +kernel
theorem c999trrllrrlr_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trrllrrlr.values = true := by
  decide +kernel
theorem c999trrllrrl_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trrllrrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1528401152086138997) c999trrllrrll c999trrllrrlr (by decide +kernel) c999trrllrrll_closed c999trrllrrlr_closed
theorem c999trrllrrrl_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trrllrrrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part176
