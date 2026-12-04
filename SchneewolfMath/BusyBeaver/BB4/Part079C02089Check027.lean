import SchneewolfMath.BusyBeaver.BB4.Part079C02089Check026
import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089tlrlrlllr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrlrlllr.values = true := by
  decide +kernel
theorem c2089tlrlrlll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrlrlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1603673036652205614) c2089tlrlrllll c2089tlrlrlllr (by decide +kernel) c2089tlrlrllll_closed c2089tlrlrlllr_closed
theorem c2089tlrlrllrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrlrllrl.values = true := by
  decide +kernel
theorem c2089tlrlrllrr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrlrllrr.values = true := by
  decide +kernel
theorem c2089tlrlrllr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrlrllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1402136953327375918) c2089tlrlrllrl c2089tlrlrllrr (by decide +kernel) c2089tlrlrllrl_closed c2089tlrlrllrr_closed
theorem c2089tlrlrll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrlrll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1394255653979477550) c2089tlrlrlll c2089tlrlrllr (by decide +kernel) c2089tlrlrlll_closed c2089tlrlrllr_closed
end SchneewolfMath.BusyBeaver.BB4.Part079
