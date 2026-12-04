import SchneewolfMath.BusyBeaver.BB4.Part079C02089Check022
import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089tlrlllrlr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrlllrlr.values = true := by
  decide +kernel
theorem c2089tlrlllrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrlllrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2114729563917785993) c2089tlrlllrll c2089tlrlllrlr (by decide +kernel) c2089tlrlllrll_closed c2089tlrlllrlr_closed
theorem c2089tlrlllrrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrlllrrl.values = true := by
  decide +kernel
theorem c2089tlrlllrrr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrlllrrr.values = true := by
  decide +kernel
theorem c2089tlrlllrr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrlllrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 8276391331502985) c2089tlrlllrrl c2089tlrlllrrr (by decide +kernel) c2089tlrlllrrl_closed c2089tlrlllrrr_closed
theorem c2089tlrlllr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrlllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 537396570989403017) c2089tlrlllrl c2089tlrlllrr (by decide +kernel) c2089tlrlllrl_closed c2089tlrlllrr_closed
theorem c2089tlrlll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 525996834432621449) c2089tlrllll c2089tlrlllr (by decide +kernel) c2089tlrllll_closed c2089tlrlllr_closed
end SchneewolfMath.BusyBeaver.BB4.Part079
