import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089trlrrlrll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trlrrlrll.values = true := by
  decide +kernel
theorem c2089trlrrlrlr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trlrrlrlr.values = true := by
  decide +kernel
theorem c2089trlrrlrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trlrrlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1402349658089853038) c2089trlrrlrll c2089trlrrlrlr (by decide +kernel) c2089trlrrlrll_closed c2089trlrrlrlr_closed
theorem c2089trlrrlrrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trlrrlrrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part079
