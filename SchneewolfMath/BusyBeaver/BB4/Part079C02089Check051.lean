import SchneewolfMath.BusyBeaver.BB4.Part079C02089Check050
import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089trllrrllr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trllrrllr.values = true := by
  decide +kernel
theorem c2089trllrrll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trllrrll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2475246283263499610) c2089trllrrlll c2089trllrrllr (by decide +kernel) c2089trllrrlll_closed c2089trllrrllr_closed
theorem c2089trllrrlrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trllrrlrl.values = true := by
  decide +kernel
theorem c2089trllrrlrr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trllrrlrr.values = true := by
  decide +kernel
theorem c2089trllrrlr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trllrrlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 33257346252070234) c2089trllrrlrl c2089trllrrlrr (by decide +kernel) c2089trllrrlrl_closed c2089trllrrlrr_closed
theorem c2089trllrrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trllrrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2122839612421758298) c2089trllrrll c2089trllrrlr (by decide +kernel) c2089trllrrll_closed c2089trllrrlr_closed
end SchneewolfMath.BusyBeaver.BB4.Part079
