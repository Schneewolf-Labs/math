import SchneewolfMath.BusyBeaver.BB4.Part176C00999Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
theorem c999tllrrrrll_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tllrrrrll.values = true := by
  decide +kernel
theorem c999tllrrrrlr_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tllrrrrlr.values = true := by
  decide +kernel
theorem c999tllrrrrl_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tllrrrrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1889510308295529769) c999tllrrrrll c999tllrrrrlr (by decide +kernel) c999tllrrrrll_closed c999tllrrrrlr_closed
theorem c999tllrrrrrl_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tllrrrrrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part176
