import SchneewolfMath.BusyBeaver.BB4.Part079C02089Check034
import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089tlrrlrllr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrrlrllr.values = true := by
  decide +kernel
theorem c2089tlrrlrll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrrlrll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1603801129756843330) c2089tlrrlrlll c2089tlrrlrllr (by decide +kernel) c2089tlrrlrlll_closed c2089tlrrlrllr_closed
theorem c2089tlrrlrlrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrrlrlrl.values = true := by
  decide +kernel
theorem c2089tlrrlrlrr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrrlrlrr.values = true := by
  decide +kernel
theorem c2089tlrrlrlr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrrlrlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1186092264318229826) c2089tlrrlrlrl c2089tlrrlrlrr (by decide +kernel) c2089tlrrlrlrl_closed c2089tlrrlrlrr_closed
theorem c2089tlrrlrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrrlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1178210964970331458) c2089tlrrlrll c2089tlrrlrlr (by decide +kernel) c2089tlrrlrll_closed c2089tlrrlrlr_closed
end SchneewolfMath.BusyBeaver.BB4.Part079
