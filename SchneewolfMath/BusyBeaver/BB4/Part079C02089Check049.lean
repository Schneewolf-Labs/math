import SchneewolfMath.BusyBeaver.BB4.Part079C02089Check048
import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089trllrllrr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trllrllrr.values = true := by
  decide +kernel
theorem c2089trllrllr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trllrllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1618260532295818586) c2089trllrllrl c2089trllrllrr (by decide +kernel) c2089trllrllrl_closed c2089trllrllrr_closed
theorem c2089trllrll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trllrll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 831203720854691162) c2089trllrlll c2089trllrllr (by decide +kernel) c2089trllrlll_closed c2089trllrllr_closed
theorem c2089trllrlrll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trllrlrll.values = true := by
  decide +kernel
theorem c2089trllrlrlr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trllrlrlr.values = true := by
  decide +kernel
theorem c2089trllrlrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trllrlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1394259227392269658) c2089trllrlrll c2089trllrlrlr (by decide +kernel) c2089trllrlrll_closed c2089trllrlrlr_closed
end SchneewolfMath.BusyBeaver.BB4.Part079
