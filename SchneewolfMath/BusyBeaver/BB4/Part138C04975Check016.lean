import SchneewolfMath.BusyBeaver.BB4.Part138C04975Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
theorem c4975tllrrlrll_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tllrrlrll.values = true := by
  decide +kernel
theorem c4975tllrrlrlr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tllrrlrlr.values = true := by
  decide +kernel
theorem c4975tllrrlrl_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tllrrlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2671375170084778) c4975tllrrlrll c4975tllrrlrlr (by decide +kernel) c4975tllrrlrll_closed c4975tllrrlrlr_closed
theorem c4975tllrrlrrl_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tllrrlrrl.values = true := by
  decide +kernel
theorem c4975tllrrlrrr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tllrrlrrr.values = true := by
  decide +kernel
theorem c4975tllrrlrr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tllrrlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3630150606331818) c4975tllrrlrrl c4975tllrrlrrr (by decide +kernel) c4975tllrrlrrl_closed c4975tllrrlrrr_closed
end SchneewolfMath.BusyBeaver.BB4.Part138
