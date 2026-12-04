import SchneewolfMath.BusyBeaver.BB4.Part079C02089Check010
import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089tllrllllr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tllrllllr.values = true := by
  decide +kernel
theorem c2089tllrllll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tllrllll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 8396787854744409) c2089tllrlllll c2089tllrllllr (by decide +kernel) c2089tllrlllll_closed c2089tllrllllr_closed
theorem c2089tllrlllrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tllrlllrl.values = true := by
  decide +kernel
theorem c2089tllrlllrr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tllrlllrr.values = true := by
  decide +kernel
theorem c2089tllrlllr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tllrlllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 537569744070777689) c2089tllrlllrl c2089tllrlllrr (by decide +kernel) c2089tllrlllrl_closed c2089tllrlllrr_closed
theorem c2089tllrlll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tllrlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 529688444722879321) c2089tllrllll c2089tllrlllr (by decide +kernel) c2089tllrllll_closed c2089tllrlllr_closed
end SchneewolfMath.BusyBeaver.BB4.Part079
