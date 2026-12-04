import SchneewolfMath.BusyBeaver.BB4.Part138C04975Check022
import SchneewolfMath.BusyBeaver.BB4.Part138C04975Check023
import SchneewolfMath.BusyBeaver.BB4.Part138C04975Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
theorem c4975tlrllrrrl_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tlrllrrrl.values = true := by
  decide +kernel
theorem c4975tlrllrrrr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tlrllrrrr.values = true := by
  decide +kernel
theorem c4975tlrllrrr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tlrllrrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3799084554985394) c4975tlrllrrrl c4975tlrllrrrr (by decide +kernel) c4975tlrllrrrl_closed c4975tlrllrrrr_closed
theorem c4975tlrllrr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tlrllrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3631958787563442) c4975tlrllrrl c4975tlrllrrr (by decide +kernel) c4975tlrllrrl_closed c4975tlrllrrr_closed
theorem c4975tlrllr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tlrllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2672222575468466) c4975tlrllrl c4975tlrllrr (by decide +kernel) c4975tlrllrl_closed c4975tlrllrr_closed
theorem c4975tlrll_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tlrll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 4446396256034738) c4975tlrlll c4975tlrllr (by decide +kernel) c4975tlrlll_closed c4975tlrllr_closed
theorem c4975tlrlrllll_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tlrlrllll.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part138
