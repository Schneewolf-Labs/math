import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089trrrrrrll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrrrrrll.values = true := by
  decide +kernel
theorem c2089trrrrrrlr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrrrrrlr.values = true := by
  decide +kernel
theorem c2089trrrrrrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrrrrrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 33169334584349551) c2089trrrrrrll c2089trrrrrrlr (by decide +kernel) c2089trrrrrrll_closed c2089trrrrrrlr_closed
theorem c2089trrrrrrrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrrrrrrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part079
