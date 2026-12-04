import SchneewolfMath.BusyBeaver.BB4.Part036C00659Check005
import SchneewolfMath.BusyBeaver.BB4.Part036C00659Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part036
theorem c659tlllrllrl_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tlllrllrl.values = true := by
  decide +kernel
theorem c659tlllrllrr_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tlllrllrr.values = true := by
  decide +kernel
theorem c659tlllrllr_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tlllrllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1411041205240978765) c659tlllrllrl c659tlllrllrr (by decide +kernel) c659tlllrllrl_closed c659tlllrllrr_closed
theorem c659tlllrll_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tlllrll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1393131260171296053) c659tlllrlll c659tlllrllr (by decide +kernel) c659tlllrlll_closed c659tlllrllr_closed
theorem c659tlllrlrll_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tlllrlrll.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part036
