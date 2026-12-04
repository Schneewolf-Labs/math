import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089trllllrll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trllllrll.values = true := by
  decide +kernel
theorem c2089trllllrlr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trllllrlr.values = true := by
  decide +kernel
theorem c2089trllllrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trllllrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 529460621675519322) c2089trllllrll c2089trllllrlr (by decide +kernel) c2089trllllrll_closed c2089trllllrlr_closed
theorem c2089trllllrrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trllllrrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part079
