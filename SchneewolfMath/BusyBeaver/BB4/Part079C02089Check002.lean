import SchneewolfMath.BusyBeaver.BB4.Part079C02089Check001
import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089tlllllrrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlllllrrl.values = true := by
  decide +kernel
theorem c2089tlllllrrr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlllllrrr.values = true := by
  decide +kernel
theorem c2089tlllllrr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlllllrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 831198629892284732) c2089tlllllrrl c2089tlllllrrr (by decide +kernel) c2089tlllllrrl_closed c2089tlllllrrr_closed
theorem c2089tlllllr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlllllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 529457454858461500) c2089tlllllrl c2089tlllllrr (by decide +kernel) c2089tlllllrl_closed c2089tlllllrr_closed
theorem c2089tlllll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlllll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2128342250631484716) c2089tllllll c2089tlllllr (by decide +kernel) c2089tllllll_closed c2089tlllllr_closed
theorem c2089tllllrlll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tllllrlll.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part079
