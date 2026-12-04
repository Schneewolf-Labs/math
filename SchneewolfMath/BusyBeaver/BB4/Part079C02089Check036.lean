import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089tlrrlrrll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrrlrrll.values = true := by
  decide +kernel
theorem c2089tlrrlrrlr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrrlrrlr.values = true := by
  decide +kernel
theorem c2089tlrrlrrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrrlrrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 25059387555373646) c2089tlrrlrrll c2089tlrrlrrlr (by decide +kernel) c2089tlrrlrrll_closed c2089tlrrlrrlr_closed
theorem c2089tlrrlrrrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrrlrrrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part079
