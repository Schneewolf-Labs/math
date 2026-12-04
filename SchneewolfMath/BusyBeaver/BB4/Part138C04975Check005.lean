import SchneewolfMath.BusyBeaver.BB4.Part138C04975Check004
import SchneewolfMath.BusyBeaver.BB4.Part138C04975Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
theorem c4975tlllrlllr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tlllrlllr.values = true := by
  decide +kernel
theorem c4975tlllrlll_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tlllrlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1098629748816124) c4975tlllrllll c4975tlllrlllr (by decide +kernel) c4975tlllrllll_closed c4975tlllrlllr_closed
theorem c4975tlllrllrl_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tlllrllrl.values = true := by
  decide +kernel
theorem c4975tlllrllrr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tlllrllrr.values = true := by
  decide +kernel
theorem c4975tlllrllr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tlllrllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 35127126849788) c4975tlllrllrl c4975tlllrllrr (by decide +kernel) c4975tlllrllrl_closed c4975tlllrllrr_closed
theorem c4975tlllrll_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tlllrll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2673130399791356) c4975tlllrlll c4975tlllrllr (by decide +kernel) c4975tlllrlll_closed c4975tlllrllr_closed
end SchneewolfMath.BusyBeaver.BB4.Part138
