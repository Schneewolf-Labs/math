import SchneewolfMath.BusyBeaver.BB4.Part079C02089Check081
import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089trrrrlrrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrrrlrrl.values = true := by
  decide +kernel
theorem c2089trrrrlrrr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrrrlrrr.values = true := by
  decide +kernel
theorem c2089trrrrlrr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrrrlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2122663639823815535) c2089trrrrlrrl c2089trrrrlrrr (by decide +kernel) c2089trrrrlrrl_closed c2089trrrrlrrr_closed
theorem c2089trrrrlr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrrrlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2128240362799895407) c2089trrrrlrl c2089trrrrlrr (by decide +kernel) c2089trrrrlrl_closed c2089trrrrlrr_closed
theorem c2089trrrrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrrrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 131209192936303) c2089trrrrll c2089trrrrlr (by decide +kernel) c2089trrrrll_closed c2089trrrrlr_closed
theorem c2089trrrrrlll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrrrrlll.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part079
