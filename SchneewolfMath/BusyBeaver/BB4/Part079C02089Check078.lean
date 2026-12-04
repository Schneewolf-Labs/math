import SchneewolfMath.BusyBeaver.BB4.Part079C02089Check077
import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089trrrlrlrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrrlrlrl.values = true := by
  decide +kernel
theorem c2089trrrlrlrr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrrlrlrr.values = true := by
  decide +kernel
theorem c2089trrrlrlr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrrlrlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 543078897819245962) c2089trrrlrlrl c2089trrrlrlrr (by decide +kernel) c2089trrrlrlrl_closed c2089trrrlrlrr_closed
theorem c2089trrrlrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrrlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 33046240019537290) c2089trrrlrll c2089trrrlrlr (by decide +kernel) c2089trrrlrll_closed c2089trrrlrlr_closed
theorem c2089trrrlrrll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrrlrrll.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part079
