import SchneewolfMath.BusyBeaver.BB4.Part079C02089Check055
import SchneewolfMath.BusyBeaver.BB4.Part079C02089Check057
import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089trlrlrrrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trlrlrrrl.values = true := by
  decide +kernel
theorem c2089trlrlrrrr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trlrlrrrr.values = true := by
  decide +kernel
theorem c2089trlrlrrr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trlrlrrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2475121163078340718) c2089trlrlrrrl c2089trlrlrrrr (by decide +kernel) c2089trlrlrrrl_closed c2089trlrlrrrr_closed
theorem c2089trlrlrr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trlrlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2111455493168173166) c2089trlrlrrl c2089trlrlrrr (by decide +kernel) c2089trlrlrrl_closed c2089trlrlrrr_closed
theorem c2089trlrlr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trlrlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 32991488578556014) c2089trlrlrl c2089trlrlrr (by decide +kernel) c2089trlrlrl_closed c2089trlrlrr_closed
theorem c2089trlrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1186088033784777570) c2089trlrll c2089trlrlr (by decide +kernel) c2089trlrll_closed c2089trlrlr_closed
theorem c2089trlrrllll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trlrrllll.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part079
