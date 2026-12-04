import SchneewolfMath.BusyBeaver.BB4.Part079C02089Check021
import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089tlrllllrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrllllrl.values = true := by
  decide +kernel
theorem c2089tlrllllrr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrllllrr.values = true := by
  decide +kernel
theorem c2089tlrllllr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrllllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1618255533755997065) c2089tlrllllrl c2089tlrllllrr (by decide +kernel) c2089tlrllllrl_closed c2089tlrllllrr_closed
theorem c2089tlrllll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrllll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 831198722314869641) c2089tlrlllll c2089tlrllllr (by decide +kernel) c2089tlrlllll_closed c2089tlrllllr_closed
theorem c2089tlrlllrll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrlllrll.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part079
