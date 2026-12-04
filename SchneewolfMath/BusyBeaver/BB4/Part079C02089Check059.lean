import SchneewolfMath.BusyBeaver.BB4.Part079C02089Check058
import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089trlrrlllr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trlrrlllr.values = true := by
  decide +kernel
theorem c2089trlrrlll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trlrrlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1381995498836463726) c2089trlrrllll c2089trlrrlllr (by decide +kernel) c2089trlrrllll_closed c2089trlrrlllr_closed
theorem c2089trlrrllrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trlrrllrl.values = true := by
  decide +kernel
theorem c2089trlrrllrr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trlrrllrr.values = true := by
  decide +kernel
theorem c2089trlrrllr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trlrrllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1186088915045847150) c2089trlrrllrl c2089trlrrllrr (by decide +kernel) c2089trlrrllrl_closed c2089trlrrllrr_closed
theorem c2089trlrrll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trlrrll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1178207615697948782) c2089trlrrlll c2089trlrrllr (by decide +kernel) c2089trlrrlll_closed c2089trlrrllr_closed
end SchneewolfMath.BusyBeaver.BB4.Part079
