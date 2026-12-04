import SchneewolfMath.BusyBeaver.BB4.Part138C04975Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
theorem c4975tllllllll_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tllllllll.values = true := by
  decide +kernel
theorem c4975tlllllllr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tlllllllr.values = true := by
  decide +kernel
theorem c4975tlllllll_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tlllllll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 80925814356680) c4975tllllllll c4975tlllllllr (by decide +kernel) c4975tllllllll_closed c4975tlllllllr_closed
theorem c4975tllllllrl_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tllllllrl.values = true := by
  decide +kernel
theorem c4975tllllllrr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tllllllrr.values = true := by
  decide +kernel
theorem c4975tllllllr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tllllllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3797275116239560) c4975tllllllrl c4975tllllllrr (by decide +kernel) c4975tllllllrl_closed c4975tllllllrr_closed
end SchneewolfMath.BusyBeaver.BB4.Part138
