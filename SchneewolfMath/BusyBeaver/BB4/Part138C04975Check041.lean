import SchneewolfMath.BusyBeaver.BB4.Part138C04975Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
theorem c4975trllllrll_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trllllrll.values = true := by
  decide +kernel
theorem c4975trllllrlr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trllllrlr.values = true := by
  decide +kernel
theorem c4975trllllrl_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trllllrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3742709619563722) c4975trllllrll c4975trllllrlr (by decide +kernel) c4975trllllrll_closed c4975trllllrlr_closed
theorem c4975trllllrrl_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trllllrrl.values = true := by
  decide +kernel
theorem c4975trllllrrr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trllllrrr.values = true := by
  decide +kernel
theorem c4975trllllrr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trllllrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 80927877176522) c4975trllllrrl c4975trllllrrr (by decide +kernel) c4975trllllrrl_closed c4975trllllrrr_closed
end SchneewolfMath.BusyBeaver.BB4.Part138
