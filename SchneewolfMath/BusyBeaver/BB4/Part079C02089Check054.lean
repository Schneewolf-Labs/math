import SchneewolfMath.BusyBeaver.BB4.Part079C02089Check053
import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089trlrlllrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trlrlllrl.values = true := by
  decide +kernel
theorem c2089trlrlllrr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trlrlllrr.values = true := by
  decide +kernel
theorem c2089trlrlllr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trlrlllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1185964063848745826) c2089trlrlllrl c2089trlrlllrr (by decide +kernel) c2089trlrlllrl_closed c2089trlrlllrr_closed
theorem c2089trlrlll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trlrlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1178082764500847458) c2089trlrllll c2089trlrlllr (by decide +kernel) c2089trlrllll_closed c2089trlrlllr_closed
theorem c2089trlrllrll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trlrllrll.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part079
