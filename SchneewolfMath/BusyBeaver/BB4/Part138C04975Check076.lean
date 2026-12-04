import SchneewolfMath.BusyBeaver.BB4.Part138C04975Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
theorem c4975trrrrlrll_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trrrrlrll.values = true := by
  decide +kernel
theorem c4975trrrrlrlr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trrrrlrlr.values = true := by
  decide +kernel
theorem c4975trrrrlrl_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trrrrlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 81773180442587) c4975trrrrlrll c4975trrrrlrlr (by decide +kernel) c4975trrrrlrll_closed c4975trrrrlrlr_closed
theorem c4975trrrrlrrl_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trrrrlrrl.values = true := by
  decide +kernel
theorem c4975trrrrlrrr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trrrrlrrr.values = true := by
  decide +kernel
theorem c4975trrrrlrr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trrrrlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2672222575482843) c4975trrrrlrrl c4975trrrrlrrr (by decide +kernel) c4975trrrrlrrl_closed c4975trrrrlrrr_closed
end SchneewolfMath.BusyBeaver.BB4.Part138
