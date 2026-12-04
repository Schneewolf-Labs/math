import SchneewolfMath.BusyBeaver.BB4.Part176C00999Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
theorem c999trlrrlrll_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trlrrlrll.values = true := by
  decide +kernel
theorem c999trlrrlrlr_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trlrrlrlr.values = true := by
  decide +kernel
theorem c999trlrrlrl_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trlrrlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 755938983114202969) c999trlrrlrll c999trlrrlrlr (by decide +kernel) c999trlrrlrll_closed c999trlrrlrlr_closed
theorem c999trlrrlrrl_closed : every (GhostNGram.checkLocal c999M c999S 3) c999trlrrlrrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part176
