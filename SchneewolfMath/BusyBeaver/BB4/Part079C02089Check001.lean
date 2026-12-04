import SchneewolfMath.BusyBeaver.BB4.Part079C02089Check000
import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089tllllllrr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tllllllrr.values = true := by
  decide +kernel
theorem c2089tllllllr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tllllllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1185964028604208428) c2089tllllllrl c2089tllllllrr (by decide +kernel) c2089tllllllrl_closed c2089tllllllrr_closed
theorem c2089tllllll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tllllll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1178082729256310060) c2089tlllllll c2089tllllllr (by decide +kernel) c2089tlllllll_closed c2089tllllllr_closed
theorem c2089tlllllrll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlllllrll.values = true := by
  decide +kernel
theorem c2089tlllllrlr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlllllrlr.values = true := by
  decide +kernel
theorem c2089tlllllrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlllllrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1402347916950525228) c2089tlllllrll c2089tlllllrlr (by decide +kernel) c2089tlllllrll_closed c2089tlllllrlr_closed
end SchneewolfMath.BusyBeaver.BB4.Part079
