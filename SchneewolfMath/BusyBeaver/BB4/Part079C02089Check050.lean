import SchneewolfMath.BusyBeaver.BB4.Part079C02089Check049
import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089trllrlrrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trllrlrrl.values = true := by
  decide +kernel
theorem c2089trllrlrrr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trllrlrrr.values = true := by
  decide +kernel
theorem c2089trllrlrr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trllrlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 518288023412058) c2089trllrlrrl c2089trllrlrrr (by decide +kernel) c2089trllrlrrl_closed c2089trllrlrrr_closed
theorem c2089trllrlr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trllrlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1185967744626384218) c2089trllrlrl c2089trllrlrr (by decide +kernel) c2089trllrlrl_closed c2089trllrlrr_closed
theorem c2089trllrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trllrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1603676610064997722) c2089trllrll c2089trllrlr (by decide +kernel) c2089trllrll_closed c2089trllrlr_closed
theorem c2089trllrrlll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trllrrlll.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part079
