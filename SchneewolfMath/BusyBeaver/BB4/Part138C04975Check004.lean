import SchneewolfMath.BusyBeaver.BB4.Part138C04975Check002
import SchneewolfMath.BusyBeaver.BB4.Part138C04975Check003
import SchneewolfMath.BusyBeaver.BB4.Part138C04975Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
theorem c4975tllllrrrl_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tllllrrrl.values = true := by
  decide +kernel
theorem c4975tllllrrrr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tllllrrrr.values = true := by
  decide +kernel
theorem c4975tllllrrr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tllllrrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1805753164429564) c4975tllllrrrl c4975tllllrrrr (by decide +kernel) c4975tllllrrrl_closed c4975tllllrrrr_closed
theorem c4975tllllrr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tllllrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 4444581071091964) c4975tllllrrl c4975tllllrrr (by decide +kernel) c4975tllllrrl_closed c4975tllllrrr_closed
theorem c4975tllllr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tllllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1041555339123432) c4975tllllrl c4975tllllrr (by decide +kernel) c4975tllllrl_closed c4975tllllrr_closed
theorem c4975tllll_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tllll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2646713507182820) c4975tlllll c4975tllllr (by decide +kernel) c4975tlllll_closed c4975tllllr_closed
theorem c4975tlllrllll_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tlllrllll.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part138
