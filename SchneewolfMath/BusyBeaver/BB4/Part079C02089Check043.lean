import SchneewolfMath.BusyBeaver.BB4.Part079C02089Check042
import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089trllllllr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trllllllr.values = true := by
  decide +kernel
theorem c2089trllllll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trllllll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1381994724940242266) c2089trlllllll c2089trllllllr (by decide +kernel) c2089trlllllll_closed c2089trllllllr_closed
theorem c2089trlllllrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trlllllrl.values = true := by
  decide +kernel
theorem c2089trlllllrr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trlllllrr.values = true := by
  decide +kernel
theorem c2089trlllllr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trlllllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1186088141149625690) c2089trlllllrl c2089trlllllrr (by decide +kernel) c2089trlllllrl_closed c2089trlllllrr_closed
theorem c2089trlllll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trlllll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1178206841801727322) c2089trllllll c2089trlllllr (by decide +kernel) c2089trllllll_closed c2089trlllllr_closed
end SchneewolfMath.BusyBeaver.BB4.Part079
