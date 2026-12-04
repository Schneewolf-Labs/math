import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089trrlrrlll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrlrrlll.values = true := by
  decide +kernel
theorem c2089trrlrrllr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrlrrllr.values = true := by
  decide +kernel
theorem c2089trrlrrll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrlrrll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 529691244239443574) c2089trrlrrlll c2089trrlrrllr (by decide +kernel) c2089trrlrrlll_closed c2089trrlrrllr_closed
theorem c2089trrlrrlrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrlrrlrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part079
