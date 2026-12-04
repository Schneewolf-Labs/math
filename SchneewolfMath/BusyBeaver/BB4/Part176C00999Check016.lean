import SchneewolfMath.BusyBeaver.BB4.Part176C00999Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
theorem c999tllrrllll_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tllrrllll.values = true := by
  decide +kernel
theorem c999tllrrlllr_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tllrrlllr.values = true := by
  decide +kernel
theorem c999tllrrlll_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tllrrlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 960767903858529128) c999tllrrllll c999tllrrlllr (by decide +kernel) c999tllrrllll_closed c999tllrrlllr_closed
theorem c999tllrrllrl_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tllrrllrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part176
