import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089trlrlrlll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trlrlrlll.values = true := by
  decide +kernel
theorem c2089trlrlrllr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trlrlrllr.values = true := by
  decide +kernel
theorem c2089trlrlrll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trlrlrll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1603484327798509678) c2089trlrlrlll c2089trlrlrllr (by decide +kernel) c2089trlrlrlll_closed c2089trlrlrllr_closed
theorem c2089trlrlrlrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trlrlrlrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part079
