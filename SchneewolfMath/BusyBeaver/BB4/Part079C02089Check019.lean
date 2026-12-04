import SchneewolfMath.BusyBeaver.BB4.Part079C02089Check018
import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089tllrrrllr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tllrrrllr.values = true := by
  decide +kernel
theorem c2089tllrrrll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tllrrrll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1394382321957083993) c2089tllrrrlll c2089tllrrrllr (by decide +kernel) c2089tllrrrlll_closed c2089tllrrrllr_closed
theorem c2089tllrrrlrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tllrrrlrl.values = true := by
  decide +kernel
theorem c2089tllrrrlrr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tllrrrlrr.values = true := by
  decide +kernel
theorem c2089tllrrrlr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tllrrrlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 8487497564035929) c2089tllrrrlrl c2089tllrrrlrr (by decide +kernel) c2089tllrrrlrl_closed c2089tllrrrlrr_closed
theorem c2089tllrrrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tllrrrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1186090839191198553) c2089tllrrrll c2089tllrrrlr (by decide +kernel) c2089tllrrrll_closed c2089tllrrrlr_closed
end SchneewolfMath.BusyBeaver.BB4.Part079
