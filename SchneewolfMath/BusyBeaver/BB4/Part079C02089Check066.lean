import SchneewolfMath.BusyBeaver.BB4.Part079C02089Check065
import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089trrlllrrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrlllrrl.values = true := by
  decide +kernel
theorem c2089trrlllrrr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrlllrrr.values = true := by
  decide +kernel
theorem c2089trrlllrr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrlllrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2128238489392043638) c2089trrlllrrl c2089trrlllrrr (by decide +kernel) c2089trrlllrrl_closed c2089trrlllrrr_closed
theorem c2089trrlllr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrlllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 817690997827229302) c2089trrlllrl c2089trrlllrr (by decide +kernel) c2089trrlllrl_closed c2089trrlllrr_closed
theorem c2089trrlll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1402260923263407734) c2089trrllll c2089trrlllr (by decide +kernel) c2089trrllll_closed c2089trrlllr_closed
theorem c2089trrllrlll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrllrlll.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part079
