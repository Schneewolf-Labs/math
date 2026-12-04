import SchneewolfMath.BusyBeaver.BB4.Part138C04975Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
theorem c4975tlrlrlrll_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tlrlrlrll.values = true := by
  decide +kernel
theorem c4975tlrlrlrlr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tlrlrlrlr.values = true := by
  decide +kernel
theorem c4975tlrlrlrl_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tlrlrlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3657330745634738) c4975tlrlrlrll c4975tlrlrlrlr (by decide +kernel) c4975tlrlrlrll_closed c4975tlrlrlrlr_closed
theorem c4975tlrlrlrrl_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tlrlrlrrl.values = true := by
  decide +kernel
theorem c4975tlrlrlrrr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tlrlrlrrr.values = true := by
  decide +kernel
theorem c4975tlrlrlrr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tlrlrlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3631904539242418) c4975tlrlrlrrl c4975tlrlrlrrr (by decide +kernel) c4975tlrlrlrrl_closed c4975tlrlrlrrr_closed
end SchneewolfMath.BusyBeaver.BB4.Part138
