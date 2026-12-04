import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089tlrllrlll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrllrlll.values = true := by
  decide +kernel
theorem c2089tlrllrllr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrllrllr.values = true := by
  decide +kernel
theorem c2089tlrllrll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrllrll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 33046189282040713) c2089tlrllrlll c2089tlrllrllr (by decide +kernel) c2089tlrllrlll_closed c2089tlrllrllr_closed
theorem c2089tlrllrlrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrllrlrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part079
