import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089trllrllll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trllrllll.values = true := by
  decide +kernel
theorem c2089trllrlllr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trllrlllr.values = true := by
  decide +kernel
theorem c2089trllrlll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trllrlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 529462545820867930) c2089trllrllll c2089trllrlllr (by decide +kernel) c2089trllrllll_closed c2089trllrlllr_closed
theorem c2089trllrllrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trllrllrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part079
