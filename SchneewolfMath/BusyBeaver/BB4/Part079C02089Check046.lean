import SchneewolfMath.BusyBeaver.BB4.Part079C02089Check045
import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089trlllrlrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trlllrlrl.values = true := by
  decide +kernel
theorem c2089trlllrlrr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trlllrlrr.values = true := by
  decide +kernel
theorem c2089trlllrlr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trlllrlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 516363878063450) c2089trlllrlrl c2089trlllrlrr (by decide +kernel) c2089trlllrlrl_closed c2089trlllrlrr_closed
theorem c2089trlllrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trlllrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1185965820481035610) c2089trlllrll c2089trlllrlr (by decide +kernel) c2089trlllrll_closed c2089trlllrlr_closed
theorem c2089trlllrrll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trlllrrll.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part079
