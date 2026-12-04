import SchneewolfMath.BusyBeaver.BB4.Part176C00999Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
theorem c999trrrrrrll_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trrrrrrll.values = true := by
  decide +kernel
theorem c999trrrrrrlr_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trrrrrrlr.values = true := by
  decide +kernel
theorem c999trrrrrrl_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trrrrrrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 384392014270517631) c999trrrrrrll c999trrrrrrlr (by decide +kernel) c999trrrrrrll_closed c999trrrrrrlr_closed
theorem c999trrrrrrrl_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trrrrrrrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part176
