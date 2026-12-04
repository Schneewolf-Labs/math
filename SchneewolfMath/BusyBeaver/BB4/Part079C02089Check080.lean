import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089trrrrllll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrrrllll.values = true := by
  decide +kernel
theorem c2089trrrrlllr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrrrlllr.values = true := by
  decide +kernel
theorem c2089trrrrlll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrrrlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2016576312087) c2089trrrrllll c2089trrrrlllr (by decide +kernel) c2089trrrrllll_closed c2089trrrrlllr_closed
theorem c2089trrrrllrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrrrllrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part079
