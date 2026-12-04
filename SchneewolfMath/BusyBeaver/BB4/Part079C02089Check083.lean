import SchneewolfMath.BusyBeaver.BB4.Part079C02089Check082
import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089trrrrrllr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrrrrllr.values = true := by
  decide +kernel
theorem c2089trrrrrll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrrrrll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1610431958768554863) c2089trrrrrlll c2089trrrrrllr (by decide +kernel) c2089trrrrrlll_closed c2089trrrrrllr_closed
theorem c2089trrrrrlrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrrrrlrl.values = true := by
  decide +kernel
theorem c2089trrrrrlrr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrrrrlrr.values = true := by
  decide +kernel
theorem c2089trrrrrlr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrrrrlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 8399536633811823) c2089trrrrrlrl c2089trrrrrlrr (by decide +kernel) c2089trrrrrlrl_closed c2089trrrrrlrr_closed
theorem c2089trrrrrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrrrrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1402140476002669423) c2089trrrrrll c2089trrrrrlr (by decide +kernel) c2089trrrrrll_closed c2089trrrrrlr_closed
end SchneewolfMath.BusyBeaver.BB4.Part079
