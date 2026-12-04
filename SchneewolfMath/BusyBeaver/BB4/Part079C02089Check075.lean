import SchneewolfMath.BusyBeaver.BB4.Part079C02089Check074
import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089trrrllllr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrrllllr.values = true := by
  decide +kernel
theorem c2089trrrllll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrrllll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2128470486345504374) c2089trrrlllll c2089trrrllllr (by decide +kernel) c2089trrrlllll_closed c2089trrrllllr_closed
theorem c2089trrrlllrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrrlllrl.values = true := by
  decide +kernel
theorem c2089trrrlllrr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrrlllrr.values = true := by
  decide +kernel
theorem c2089trrrlllr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrrlllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2128235465735069066) c2089trrrlllrl c2089trrrlllrr (by decide +kernel) c2089trrrlllrl_closed c2089trrrlllrr_closed
theorem c2089trrrlll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrrlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 817687974170254730) c2089trrrllll c2089trrrlllr (by decide +kernel) c2089trrrllll_closed c2089trrrlllr_closed
end SchneewolfMath.BusyBeaver.BB4.Part079
