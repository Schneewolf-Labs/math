import SchneewolfMath.BusyBeaver.BB4.Part176C00999Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
theorem c999trrlrrlll_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trrlrrlll.values = true := by
  decide +kernel
theorem c999trrlrrllr_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trrlrrllr.values = true := by
  decide +kernel
theorem c999trrlrrll_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trrlrrll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1449368096014) c999trrlrrlll c999trrlrrllr (by decide +kernel) c999trrlrrlll_closed c999trrlrrllr_closed
theorem c999trrlrrlrl_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trrlrrlrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part176
