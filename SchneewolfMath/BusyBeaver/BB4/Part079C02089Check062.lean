import SchneewolfMath.BusyBeaver.BB4.Part079C02089Check061
import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089trlrrrlrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trlrrrlrl.values = true := by
  decide +kernel
theorem c2089trlrrrlrr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trlrrrlrr.values = true := by
  decide +kernel
theorem c2089trlrrrlr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trlrrrlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 8218717708539510) c2089trlrrrlrl c2089trlrrrlrr (by decide +kernel) c2089trlrrrlrl_closed c2089trlrrrlrr_closed
theorem c2089trlrrrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trlrrrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1177975944359892598) c2089trlrrrll c2089trlrrrlr (by decide +kernel) c2089trlrrrll_closed c2089trlrrrlr_closed
theorem c2089trlrrrrll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trlrrrrll.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part079
