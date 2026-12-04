import SchneewolfMath.BusyBeaver.BB4.Part138C04975Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
theorem c4975tlllrlrll_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tlllrlrll.values = true := by
  decide +kernel
theorem c4975tlllrlrlr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tlllrlrlr.values = true := by
  decide +kernel
theorem c4975tlllrlrl_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tlllrlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2673955033512188) c4975tlllrlrll c4975tlllrlrlr (by decide +kernel) c4975tlllrlrll_closed c4975tlllrlrlr_closed
theorem c4975tlllrlrrl_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tlllrlrrl.values = true := by
  decide +kernel
theorem c4975tlllrlrrr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tlllrlrrr.values = true := by
  decide +kernel
theorem c4975tlllrlrr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tlllrlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1097697740912892) c4975tlllrlrrl c4975tlllrlrrr (by decide +kernel) c4975tlllrlrrl_closed c4975tlllrlrrr_closed
end SchneewolfMath.BusyBeaver.BB4.Part138
