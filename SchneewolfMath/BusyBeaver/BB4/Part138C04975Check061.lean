import SchneewolfMath.BusyBeaver.BB4.Part138C04975Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
theorem c4975trrlllrll_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trrlllrll.values = true := by
  decide +kernel
theorem c4975trrlllrlr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trrlllrlr.values = true := by
  decide +kernel
theorem c4975trrlllrl_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trrlllrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 4476358753196414) c4975trrlllrll c4975trrlllrlr (by decide +kernel) c4975trrlllrll_closed c4975trrlllrlr_closed
theorem c4975trrlllrrl_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trrlllrrl.values = true := by
  decide +kernel
theorem c4975trrlllrrr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trrlllrrr.values = true := by
  decide +kernel
theorem c4975trrlllrr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trrlllrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3601972131207550) c4975trrlllrrl c4975trrlllrrr (by decide +kernel) c4975trrlllrrl_closed c4975trrlllrrr_closed
end SchneewolfMath.BusyBeaver.BB4.Part138
