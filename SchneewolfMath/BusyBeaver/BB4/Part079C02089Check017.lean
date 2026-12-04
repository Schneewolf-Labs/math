import SchneewolfMath.BusyBeaver.BB4.Part079C02089Check016
import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089tllrrllrr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tllrrllrr.values = true := by
  decide +kernel
theorem c2089tllrrllr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tllrrllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 825626947141114713) c2089tllrrllrl c2089tllrrllrr (by decide +kernel) c2089tllrrllrl_closed c2089tllrrllrr_closed
theorem c2089tllrrll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tllrrll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2114729563917785945) c2089tllrrlll c2089tllrrllr (by decide +kernel) c2089tllrrlll_closed c2089tllrrllr_closed
theorem c2089tllrrlrll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tllrrlrll.values = true := by
  decide +kernel
theorem c2089tllrrlrlr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tllrrlrlr.values = true := by
  decide +kernel
theorem c2089tllrrlrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tllrrlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 529568048199637849) c2089tllrrlrll c2089tllrrlrlr (by decide +kernel) c2089tllrrlrll_closed c2089tllrrlrlr_closed
end SchneewolfMath.BusyBeaver.BB4.Part079
