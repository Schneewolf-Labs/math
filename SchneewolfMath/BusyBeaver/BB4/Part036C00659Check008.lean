import SchneewolfMath.BusyBeaver.BB4.Part036C00659Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part036
theorem c659tlllrrlll_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tlllrrlll.values = true := by
  decide +kernel
theorem c659tlllrrllr_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tlllrrllr.values = true := by
  decide +kernel
theorem c659tlllrrll_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tlllrrll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2694617137208057961) c659tlllrrlll c659tlllrrllr (by decide +kernel) c659tlllrrlll_closed c659tlllrrllr_closed
theorem c659tlllrrlrl_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tlllrrlrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part036
