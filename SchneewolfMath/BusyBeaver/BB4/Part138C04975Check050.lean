import SchneewolfMath.BusyBeaver.BB4.Part138C04975Check049
import SchneewolfMath.BusyBeaver.BB4.Part138C04975Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
theorem c4975trlrllllr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trlrllllr.values = true := by
  decide +kernel
theorem c4975trlrllll_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trlrllll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 4419321587505510) c4975trlrlllll c4975trlrllllr (by decide +kernel) c4975trlrlllll_closed c4975trlrllllr_closed
theorem c4975trlrlllrl_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trlrlllrl.values = true := by
  decide +kernel
theorem c4975trlrlllrr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trlrlllrr.values = true := by
  decide +kernel
theorem c4975trlrlllr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trlrlllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1125871945455974) c4975trlrlllrl c4975trlrlllrr (by decide +kernel) c4975trlrlllrl_closed c4975trlrlllrr_closed
theorem c4975trlrlll_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trlrlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 4446397061339494) c4975trlrllll c4975trlrlllr (by decide +kernel) c4975trlrllll_closed c4975trlrlllr_closed
end SchneewolfMath.BusyBeaver.BB4.Part138
