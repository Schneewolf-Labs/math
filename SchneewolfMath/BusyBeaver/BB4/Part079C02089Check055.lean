import SchneewolfMath.BusyBeaver.BB4.Part079C02089Check054
import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089trlrllrlr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trlrllrlr.values = true := by
  decide +kernel
theorem c2089trlrllrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trlrllrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2122923892574341986) c2089trlrllrll c2089trlrllrlr (by decide +kernel) c2089trlrllrll_closed c2089trlrllrlr_closed
theorem c2089trlrllrrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trlrllrrl.values = true := by
  decide +kernel
theorem c2089trlrllrrr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trlrllrrr.values = true := by
  decide +kernel
theorem c2089trlrllrr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trlrllrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1394379516550663010) c2089trlrllrrl c2089trlrllrrr (by decide +kernel) c2089trlrllrrl_closed c2089trlrllrrr_closed
theorem c2089trlrllr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trlrllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1603796899223391074) c2089trlrllrl c2089trlrllrr (by decide +kernel) c2089trlrllrl_closed c2089trlrllrr_closed
theorem c2089trlrll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trlrll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2128342285876022114) c2089trlrlll c2089trlrllr (by decide +kernel) c2089trlrlll_closed c2089trlrllr_closed
end SchneewolfMath.BusyBeaver.BB4.Part079
