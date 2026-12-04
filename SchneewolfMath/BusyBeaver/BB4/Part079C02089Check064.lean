import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089trrllllll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrllllll.values = true := by
  decide +kernel
theorem c2089trrlllllr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrlllllr.values = true := by
  decide +kernel
theorem c2089trrlllll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrlllll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2122923999939188342) c2089trrllllll c2089trrlllllr (by decide +kernel) c2089trrllllll_closed c2089trrlllllr_closed
theorem c2089trrllllrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrllllrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part079
