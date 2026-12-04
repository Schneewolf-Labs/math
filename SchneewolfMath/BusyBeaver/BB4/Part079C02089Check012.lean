import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089tllrllrll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tllrllrll.values = true := by
  decide +kernel
theorem c2089tllrllrlr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tllrllrlr.values = true := by
  decide +kernel
theorem c2089tllrllrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tllrllrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2111261979121687385) c2089tllrllrll c2089tllrllrlr (by decide +kernel) c2089tllrllrll_closed c2089tllrllrlr_closed
theorem c2089tllrllrrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tllrllrrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part079
