import SchneewolfMath.BusyBeaver.BB4.Part138C04975Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
theorem c4975trllrlrll_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trllrlrll.values = true := by
  decide +kernel
theorem c4975trllrlrlr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trllrlrlr.values = true := by
  decide +kernel
theorem c4975trllrlrl_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trllrlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 4501754894817638) c4975trllrlrll c4975trllrlrlr (by decide +kernel) c4975trllrlrll_closed c4975trllrlrlr_closed
theorem c4975trllrlrrl_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trllrlrrl.values = true := by
  decide +kernel
theorem c4975trllrlrrr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trllrlrrr.values = true := by
  decide +kernel
theorem c4975trllrlrr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trllrlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1806714456185190) c4975trllrlrrl c4975trllrlrrr (by decide +kernel) c4975trllrlrrl_closed c4975trllrlrrr_closed
end SchneewolfMath.BusyBeaver.BB4.Part138
