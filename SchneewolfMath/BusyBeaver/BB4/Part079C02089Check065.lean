import SchneewolfMath.BusyBeaver.BB4.Part079C02089Check064
import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089trrllllrr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrllllrr.values = true := by
  decide +kernel
theorem c2089trrllllr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrllllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1610552406029293174) c2089trrllllrl c2089trrllllrr (by decide +kernel) c2089trrllllrl_closed c2089trrllllrr_closed
theorem c2089trrllll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrllll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2468488135043372662) c2089trrlllll c2089trrllllr (by decide +kernel) c2089trrlllll_closed c2089trrllllr_closed
theorem c2089trrlllrll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrlllrll.values = true := by
  decide +kernel
theorem c2089trrlllrlr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrlllrlr.values = true := by
  decide +kernel
theorem c2089trrlllrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrlllrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 129335785084534) c2089trrlllrll c2089trrlllrlr (by decide +kernel) c2089trrlllrll_closed c2089trrlllrlr_closed
end SchneewolfMath.BusyBeaver.BB4.Part079
