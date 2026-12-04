import SchneewolfMath.BusyBeaver.BB4.Part138C04975Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
theorem c4975trrlrlrll_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trrlrlrll.values = true := by
  decide +kernel
theorem c4975trrlrlrlr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trrlrlrlr.values = true := by
  decide +kernel
theorem c4975trrlrlrl_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trrlrlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 111712139987326) c4975trrlrlrll c4975trrlrlrlr (by decide +kernel) c4975trrlrlrll_closed c4975trrlrlrlr_closed
theorem c4975trrlrlrrl_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trrlrlrrl.values = true := by
  decide +kernel
theorem c4975trrlrlrrr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trrlrlrrr.values = true := by
  decide +kernel
theorem c4975trrlrlrr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trrlrlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3797275075675267) c4975trrlrlrrl c4975trrlrlrrr (by decide +kernel) c4975trrlrlrrl_closed c4975trrlrlrrr_closed
end SchneewolfMath.BusyBeaver.BB4.Part138
