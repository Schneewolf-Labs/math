import SchneewolfMath.BusyBeaver.BB4.Part079C02089Check024
import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089tlrllrlrr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrllrlrr.values = true := by
  decide +kernel
theorem c2089tlrllrlr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrllrlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2468490833084947337) c2089tlrllrlrl c2089tlrllrlrr (by decide +kernel) c2089tlrllrlrl_closed c2089tlrllrlrr_closed
theorem c2089tlrllrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrllrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 543078847081749385) c2089tlrllrll c2089tlrllrlr (by decide +kernel) c2089tlrllrll_closed c2089tlrllrlr_closed
theorem c2089tlrllrrll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrllrrll.values = true := by
  decide +kernel
theorem c2089tlrllrrlr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrllrrlr.values = true := by
  decide +kernel
theorem c2089tlrllrrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrllrrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1402263621304982409) c2089tlrllrrll c2089tlrllrrlr (by decide +kernel) c2089tlrllrrll_closed c2089tlrllrrlr_closed
end SchneewolfMath.BusyBeaver.BB4.Part079
