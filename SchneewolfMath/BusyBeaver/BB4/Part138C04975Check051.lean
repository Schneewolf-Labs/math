import SchneewolfMath.BusyBeaver.BB4.Part138C04975Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
theorem c4975trlrllrll_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trlrllrll.values = true := by
  decide +kernel
theorem c4975trlrllrlr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trlrllrlr.values = true := by
  decide +kernel
theorem c4975trlrllrl_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trlrllrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3630151411636582) c4975trlrllrll c4975trlrllrlr (by decide +kernel) c4975trlrllrll_closed c4975trlrllrlr_closed
theorem c4975trlrllrrl_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trlrllrrl.values = true := by
  decide +kernel
theorem c4975trlrllrrr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trlrllrrr.values = true := by
  decide +kernel
theorem c4975trlrllrr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trlrllrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3740948682971494) c4975trlrllrrl c4975trlrllrrr (by decide +kernel) c4975trlrllrrl_closed c4975trlrllrrr_closed
end SchneewolfMath.BusyBeaver.BB4.Part138
