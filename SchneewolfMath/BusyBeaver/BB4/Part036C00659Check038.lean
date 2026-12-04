import SchneewolfMath.BusyBeaver.BB4.Part036C00659Check037
import SchneewolfMath.BusyBeaver.BB4.Part036C00659Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part036
theorem c659tlrrrllrl_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tlrrrllrl.values = true := by
  decide +kernel
theorem c659tlrrrllrr_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tlrrrllrr.values = true := by
  decide +kernel
theorem c659tlrrrllr_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tlrrrllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2684680356724530767) c659tlrrrllrl c659tlrrrllrr (by decide +kernel) c659tlrrrllrl_closed c659tlrrrllrr_closed
theorem c659tlrrrll_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tlrrrll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1843386835708468815) c659tlrrrlll c659tlrrrllr (by decide +kernel) c659tlrrrlll_closed c659tlrrrllr_closed
theorem c659tlrrrlrll_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tlrrrlrll.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part036
