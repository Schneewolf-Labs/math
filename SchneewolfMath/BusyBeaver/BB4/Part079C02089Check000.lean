import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089tllllllll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tllllllll.values = true := by
  decide +kernel
theorem c2089tlllllllr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlllllllr.values = true := by
  decide +kernel
theorem c2089tlllllll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlllllll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1381870612394825004) c2089tllllllll c2089tlllllllr (by decide +kernel) c2089tllllllll_closed c2089tlllllllr_closed
theorem c2089tllllllrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tllllllrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part079
