import SchneewolfMath.BusyBeaver.BB4.Part138C04975Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
theorem c4975trrrllrll_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trrrllrll.values = true := by
  decide +kernel
theorem c4975trrrllrlr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trrrllrlr.values = true := by
  decide +kernel
theorem c4975trrrllrl_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trrrllrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2646742120724039) c4975trrrllrll c4975trrrllrlr (by decide +kernel) c4975trrrllrll_closed c4975trrrllrlr_closed
theorem c4975trrrllrrl_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trrrllrrl.values = true := by
  decide +kernel
theorem c4975trrrllrrr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trrrllrrr.values = true := by
  decide +kernel
theorem c4975trrrllrr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trrrllrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 83505638471239) c4975trrrllrrl c4975trrrllrrr (by decide +kernel) c4975trrrllrrl_closed c4975trrrllrrr_closed
end SchneewolfMath.BusyBeaver.BB4.Part138
