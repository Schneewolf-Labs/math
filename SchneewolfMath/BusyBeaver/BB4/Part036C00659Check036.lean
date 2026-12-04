import SchneewolfMath.BusyBeaver.BB4.Part036C00659Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part036
theorem c659tlrrlrrll_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tlrrlrrll.values = true := by
  decide +kernel
theorem c659tlrrlrrlr_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tlrrlrrlr.values = true := by
  decide +kernel
theorem c659tlrrlrrl_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tlrrlrrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1843759295272379715) c659tlrrlrrll c659tlrrlrrlr (by decide +kernel) c659tlrrlrrll_closed c659tlrrlrrlr_closed
theorem c659tlrrlrrrl_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tlrrlrrrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part036
