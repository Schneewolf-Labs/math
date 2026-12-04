import SchneewolfMath.BusyBeaver.BB4.Part138C04975Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
theorem c4975tllrllrll_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tllrllrll.values = true := by
  decide +kernel
theorem c4975tllrllrlr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tllrllrlr.values = true := by
  decide +kernel
theorem c4975tllrllrl_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tllrllrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3742736170285308) c4975tllrllrll c4975tllrllrlr (by decide +kernel) c4975tllrllrll_closed c4975tllrllrlr_closed
theorem c4975tllrllrrl_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tllrllrrl.values = true := by
  decide +kernel
theorem c4975tllrllrrr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tllrllrrr.values = true := by
  decide +kernel
theorem c4975tllrllrr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tllrllrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1804685129506345) c4975tllrllrrl c4975tllrllrrr (by decide +kernel) c4975tllrllrrl_closed c4975tllrllrrr_closed
end SchneewolfMath.BusyBeaver.BB4.Part138
