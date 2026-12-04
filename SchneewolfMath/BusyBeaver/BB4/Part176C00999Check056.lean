import SchneewolfMath.BusyBeaver.BB4.Part176C00999Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
theorem c999trlrlrlll_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trlrlrlll.values = true := by
  decide +kernel
theorem c999trlrlrllr_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trlrlrllr.values = true := by
  decide +kernel
theorem c999trlrlrll_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trlrlrll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1885131778115817045) c999trlrlrlll c999trlrlrllr (by decide +kernel) c999trlrlrlll_closed c999trlrlrllr_closed
theorem c999trlrlrlrl_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trlrlrlrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part176
