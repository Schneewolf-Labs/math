import SchneewolfMath.BusyBeaver.BB4.Part079C02089Check032
import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089tlrrlllrr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrrlllrr.values = true := by
  decide +kernel
theorem c2089tlrrlllr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrrlllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1165822767460179266) c2089tlrrlllrl c2089tlrrlllrr (by decide +kernel) c2089tlrrlllrl_closed c2089tlrrlllrr_closed
theorem c2089tlrrlll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrrlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1618311384708603202) c2089tlrrllll c2089tlrrlllr (by decide +kernel) c2089tlrrllll_closed c2089tlrrlllr_closed
theorem c2089tlrrllrll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrrllrll.values = true := by
  decide +kernel
theorem c2089tlrrllrlr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrrllrlr.values = true := by
  decide +kernel
theorem c2089tlrrllrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrrllrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 537570619441995074) c2089tlrrllrll c2089tlrrllrlr (by decide +kernel) c2089tlrrllrll_closed c2089tlrrllrlr_closed
end SchneewolfMath.BusyBeaver.BB4.Part079
