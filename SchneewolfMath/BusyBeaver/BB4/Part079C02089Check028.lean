import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089tlrlrlrll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrlrlrll.values = true := by
  decide +kernel
theorem c2089tlrlrlrlr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrlrlrlr.values = true := by
  decide +kernel
theorem c2089tlrlrlrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrlrlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1618520841673692718) c2089tlrlrlrll c2089tlrlrlrlr (by decide +kernel) c2089tlrlrlrll_closed c2089tlrlrlrlr_closed
theorem c2089tlrlrlrrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrlrlrrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part079
