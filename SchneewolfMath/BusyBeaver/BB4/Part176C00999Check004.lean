import SchneewolfMath.BusyBeaver.BB4.Part176C00999Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
theorem c999tllllrrll_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tllllrrll.values = true := by
  decide +kernel
theorem c999tllllrrlr_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tllllrrlr.values = true := by
  decide +kernel
theorem c999tllllrrl_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tllllrrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 376300782759547704) c999tllllrrll c999tllllrrlr (by decide +kernel) c999tllllrrll_closed c999tllllrrlr_closed
theorem c999tllllrrrl_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tllllrrrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part176
