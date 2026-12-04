import SchneewolfMath.BusyBeaver.BB4.Part138C04975Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
theorem c4975trlrrlrll_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trlrrlrll.values = true := by
  decide +kernel
theorem c4975trlrrlrlr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trlrrlrlr.values = true := by
  decide +kernel
theorem c4975trlrrlrl_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trlrrlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1068639443471594) c4975trlrrlrll c4975trlrrlrlr (by decide +kernel) c4975trlrrlrll_closed c4975trlrrlrlr_closed
theorem c4975trlrrlrrl_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trlrrlrrl.values = true := by
  decide +kernel
theorem c4975trlrrlrrr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trlrrlrrr.values = true := by
  decide +kernel
theorem c4975trlrrlrr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trlrrlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3659088838511850) c4975trlrrlrrl c4975trlrrlrrr (by decide +kernel) c4975trlrrlrrl_closed c4975trlrrlrrr_closed
end SchneewolfMath.BusyBeaver.BB4.Part138
