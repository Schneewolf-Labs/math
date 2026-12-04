import SchneewolfMath.BusyBeaver.BB4.Part036C00659Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part036
theorem c659trllrrlll_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trllrrlll.values = true := by
  decide +kernel
theorem c659trllrrllr_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trllrrllr.values = true := by
  decide +kernel
theorem c659trllrrll_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trllrrll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1915600835275449723) c659trllrrlll c659trllrrllr (by decide +kernel) c659trllrrlll_closed c659trllrrllr_closed
theorem c659trllrrlrl_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trllrrlrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part036
