import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089trllrrrll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trllrrrll.values = true := by
  decide +kernel
theorem c2089trllrrrlr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trllrrrlr.values = true := by
  decide +kernel
theorem c2089trllrrrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trllrrrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1165826065995062618) c2089trllrrrll c2089trllrrrlr (by decide +kernel) c2089trllrrrll_closed c2089trllrrrlr_closed
theorem c2089trllrrrrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trllrrrrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part079
