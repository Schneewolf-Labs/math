import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089tlllrrlll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlllrrlll.values = true := by
  decide +kernel
theorem c2089tlllrrllr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlllrrllr.values = true := by
  decide +kernel
theorem c2089tlllrrll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlllrrll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 25054389015550809) c2089tlllrrlll c2089tlllrrllr (by decide +kernel) c2089tlllrrlll_closed c2089tlllrrllr_closed
theorem c2089tlllrrlrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlllrrlrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part079
