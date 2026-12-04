import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089tllrrllll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tllrrllll.values = true := by
  decide +kernel
theorem c2089tllrrlllr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tllrrlllr.values = true := by
  decide +kernel
theorem c2089tllrrlll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tllrrlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 525996834432621401) c2089tllrrllll c2089tllrrlllr (by decide +kernel) c2089tllrrllll_closed c2089tllrrlllr_closed
theorem c2089tllrrllrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tllrrllrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part079
