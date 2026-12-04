import SchneewolfMath.BusyBeaver.BB4.Part036C00659Check029
import SchneewolfMath.BusyBeaver.BB4.Part036C00659Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part036
theorem c659tlrlrrlrl_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tlrlrrlrl.values = true := by
  decide +kernel
theorem c659tlrlrrlrr_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tlrlrrlrr.values = true := by
  decide +kernel
theorem c659tlrlrrlr_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tlrlrrlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2191662425673573242) c659tlrlrrlrl c659tlrlrrlrr (by decide +kernel) c659tlrlrrlrl_closed c659tlrlrrlrr_closed
theorem c659tlrlrrl_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tlrlrrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 667193951808660346) c659tlrlrrll c659tlrlrrlr (by decide +kernel) c659tlrlrrll_closed c659tlrlrrlr_closed
theorem c659tlrlrrrll_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tlrlrrrll.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part036
