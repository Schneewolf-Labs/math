import SchneewolfMath.BusyBeaver.BB4.Part079C02089Check017
import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089tllrrlrrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tllrrlrrl.values = true := by
  decide +kernel
theorem c2089tllrrlrrr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tllrrlrrr.values = true := by
  decide +kernel
theorem c2089tllrrlrr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tllrrlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 543078847081749337) c2089tllrrlrrl c2089tllrrlrrr (by decide +kernel) c2089tllrrlrrl_closed c2089tllrrlrrr_closed
theorem c2089tllrrlr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tllrrlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 33046189282040665) c2089tllrrlrl c2089tllrrlrr (by decide +kernel) c2089tllrrlrl_closed c2089tllrrlrr_closed
theorem c2089tllrrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tllrrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 8276391331502937) c2089tllrrll c2089tllrrlr (by decide +kernel) c2089tllrrll_closed c2089tllrrlr_closed
theorem c2089tllrrrlll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tllrrrlll.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part079
