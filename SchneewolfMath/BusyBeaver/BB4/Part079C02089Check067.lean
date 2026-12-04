import SchneewolfMath.BusyBeaver.BB4.Part079C02089Check066
import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089trrllrllr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrllrllr.values = true := by
  decide +kernel
theorem c2089trrllrll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrllrll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2468365814374782582) c2089trrllrlll c2089trrllrllr (by decide +kernel) c2089trrllrlll_closed c2089trrllrllr_closed
theorem c2089trrllrlrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrllrlrl.values = true := by
  decide +kernel
theorem c2089trrllrlrr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrllrlrr.values = true := by
  decide +kernel
theorem c2089trrllrlr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrllrlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1618311384708601462) c2089trrllrlrl c2089trrllrlrr (by decide +kernel) c2089trrllrlrl_closed c2089trrllrlrr_closed
theorem c2089trrllrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrllrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1610430085360703094) c2089trrllrll c2089trrllrlr (by decide +kernel) c2089trrllrll_closed c2089trrllrlr_closed
end SchneewolfMath.BusyBeaver.BB4.Part079
