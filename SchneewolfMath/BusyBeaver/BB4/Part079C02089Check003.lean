import SchneewolfMath.BusyBeaver.BB4.Part079C02089Check002
import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089tllllrllr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tllllrllr.values = true := by
  decide +kernel
theorem c2089tllllrll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tllllrll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2475015553334728768) c2089tllllrlll c2089tllllrllr (by decide +kernel) c2089tllllrlll_closed c2089tllllrllr_closed
theorem c2089tllllrlrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tllllrlrl.values = true := by
  decide +kernel
theorem c2089tllllrlrr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tllllrlrr.values = true := by
  decide +kernel
theorem c2089tllllrlr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tllllrlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1381872296906807360) c2089tllllrlrl c2089tllllrlrr (by decide +kernel) c2089tllllrlrl_closed c2089tllllrlrr_closed
theorem c2089tllllrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tllllrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1185912936558057536) c2089tllllrll c2089tllllrlr (by decide +kernel) c2089tllllrll_closed c2089tllllrlr_closed
end SchneewolfMath.BusyBeaver.BB4.Part079
