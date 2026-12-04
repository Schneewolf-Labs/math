import SchneewolfMath.BusyBeaver.BB4.Part176C00999Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
theorem c999tlllrrlll_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tlllrrlll.values = true := by
  decide +kernel
theorem c999tlllrrllr_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tlllrrllr.values = true := by
  decide +kernel
theorem c999tlllrrll_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tlllrrll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 376302706904896312) c999tlllrrlll c999tlllrrllr (by decide +kernel) c999tlllrrlll_closed c999tlllrrllr_closed
theorem c999tlllrrlrl_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tlllrrlrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part176
