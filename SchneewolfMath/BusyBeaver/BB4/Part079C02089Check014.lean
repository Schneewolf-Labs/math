import SchneewolfMath.BusyBeaver.BB4.Part079C02089Check013
import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089tllrlrlrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tllrlrlrl.values = true := by
  decide +kernel
theorem c2089tllrlrlrr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tllrlrlrr.values = true := by
  decide +kernel
theorem c2089tllrlrlr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tllrlrlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 543076922936400729) c2089tllrlrlrl c2089tllrlrlrr (by decide +kernel) c2089tllrlrlrl_closed c2089tllrlrlrr_closed
theorem c2089tllrlrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tllrlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 33044265136692057) c2089tllrlrll c2089tllrlrlr (by decide +kernel) c2089tllrlrll_closed c2089tllrlrlr_closed
theorem c2089tllrlrrll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tllrlrrll.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part079
