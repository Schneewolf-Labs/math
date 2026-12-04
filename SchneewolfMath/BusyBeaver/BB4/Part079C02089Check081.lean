import SchneewolfMath.BusyBeaver.BB4.Part079C02089Check080
import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089trrrrllrr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrrrllrr.values = true := by
  decide +kernel
theorem c2089trrrrllr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrrrllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1185909877656538967) c2089trrrrllrl c2089trrrrllrr (by decide +kernel) c2089trrrrllrl_closed c2089trrrrllrr_closed
theorem c2089trrrrll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrrrll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2114724524243570519) c2089trrrrlll c2089trrrrllr (by decide +kernel) c2089trrrrlll_closed c2089trrrrllr_closed
theorem c2089trrrrlrll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrrrlrll.values = true := by
  decide +kernel
theorem c2089trrrrlrlr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrrrlrlr.values = true := by
  decide +kernel
theorem c2089trrrrlrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrrrlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1177980841424720751) c2089trrrrlrll c2089trrrrlrlr (by decide +kernel) c2089trrrrlrll_closed c2089trrrrlrlr_closed
end SchneewolfMath.BusyBeaver.BB4.Part079
