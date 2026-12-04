import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089trrrllrll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrrllrll.values = true := by
  decide +kernel
theorem c2089trrrllrlr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrrllrlr.values = true := by
  decide +kernel
theorem c2089trrrllrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrrllrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2111263954004532618) c2089trrrllrll c2089trrrllrlr (by decide +kernel) c2089trrrllrll_closed c2089trrrllrlr_closed
theorem c2089trrrllrrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrrllrrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part079
