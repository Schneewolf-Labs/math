import SchneewolfMath.BusyBeaver.BB4.Part036C00659Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part036
theorem c659tlrllrlll_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tlrllrlll.values = true := by
  decide +kernel
theorem c659tlrllrllr_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tlrllrllr.values = true := by
  decide +kernel
theorem c659tlrllrll_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tlrllrll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1843546324081320826) c659tlrllrlll c659tlrllrllr (by decide +kernel) c659tlrllrlll_closed c659tlrllrllr_closed
theorem c659tlrllrlrl_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tlrllrlrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part036
