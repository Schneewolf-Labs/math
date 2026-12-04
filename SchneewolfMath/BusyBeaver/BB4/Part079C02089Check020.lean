import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089tllrrrrll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tllrrrrll.values = true := by
  decide +kernel
theorem c2089tllrrrrlr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tllrrrrlr.values = true := by
  decide +kernel
theorem c2089tllrrrrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tllrrrrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2111265277656570713) c2089tllrrrrll c2089tllrrrrlr (by decide +kernel) c2089tllrrrrll_closed c2089tllrrrrlr_closed
theorem c2089tllrrrrrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tllrrrrrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part079
