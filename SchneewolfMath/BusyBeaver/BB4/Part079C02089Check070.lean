import SchneewolfMath.BusyBeaver.BB4.Part079C02089Check069
import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089trrlrllrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrlrllrl.values = true := by
  decide +kernel
theorem c2089trrlrllrr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrlrllrr.values = true := by
  decide +kernel
theorem c2089trrlrllr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrlrllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 8223665510864502) c2089trrlrllrl c2089trrlrllrr (by decide +kernel) c2089trrlrllrl_closed c2089trrlrllrr_closed
theorem c2089trrlrll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrlrll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1177980892162217590) c2089trrlrlll c2089trrlrllr (by decide +kernel) c2089trrlrlll_closed c2089trrlrllr_closed
theorem c2089trrlrlrll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrlrlrll.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part079
