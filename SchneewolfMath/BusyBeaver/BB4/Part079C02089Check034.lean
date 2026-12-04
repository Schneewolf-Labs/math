import SchneewolfMath.BusyBeaver.BB4.Part079C02089Check033
import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089tlrrllrrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrrllrrl.values = true := by
  decide +kernel
theorem c2089tlrrllrrr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrrllrrr.values = true := by
  decide +kernel
theorem c2089tlrrllrr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrrllrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 825888956523928898) c2089tlrrllrrl c2089tlrrllrrr (by decide +kernel) c2089tlrrllrrl_closed c2089tlrrllrrr_closed
theorem c2089tlrrllr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrrllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 543200118976208194) c2089tlrrllrl c2089tlrrllrr (by decide +kernel) c2089tlrrllrl_closed c2089tlrrllrr_closed
theorem c2089tlrrll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrrll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 529689320094096706) c2089tlrrlll c2089tlrrllr (by decide +kernel) c2089tlrrlll_closed c2089tlrrllr_closed
theorem c2089tlrrlrlll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrrlrlll.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part079
