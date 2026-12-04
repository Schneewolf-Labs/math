import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089tlrrlllll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrrlllll.values = true := by
  decide +kernel
theorem c2089tlrrllllr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrrllllr.values = true := by
  decide +kernel
theorem c2089tlrrllll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrrllll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1610430085360704834) c2089tlrrlllll c2089tlrrllllr (by decide +kernel) c2089tlrrlllll_closed c2089tlrrllllr_closed
theorem c2089tlrrlllrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrrlllrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part079
