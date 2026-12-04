import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089tllllrrll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tllllrrll.values = true := by
  decide +kernel
theorem c2089tllllrrlr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tllllrrlr.values = true := by
  decide +kernel
theorem c2089tllllrrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tllllrrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 825677742926551104) c2089tllllrrll c2089tllllrrlr (by decide +kernel) c2089tllllrrll_closed c2089tllllrrlr_closed
theorem c2089tllllrrrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tllllrrrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part079
