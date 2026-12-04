import SchneewolfMath.BusyBeaver.BB4.Part036C00659Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part036
theorem c659tlrrlllll_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tlrrlllll.values = true := by
  decide +kernel
theorem c659tlrrllllr_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tlrrllllr.values = true := by
  decide +kernel
theorem c659tlrrllll_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tlrrllll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2684608063835006275) c659tlrrlllll c659tlrrllllr (by decide +kernel) c659tlrrlllll_closed c659tlrrllllr_closed
theorem c659tlrrlllrl_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tlrrlllrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part036
