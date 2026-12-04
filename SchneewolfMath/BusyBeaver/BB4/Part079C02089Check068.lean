import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089trrllrrll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrllrrll.values = true := by
  decide +kernel
theorem c2089trrllrrlr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrllrrlr.values = true := by
  decide +kernel
theorem c2089trrllrrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrllrrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 529689320094094966) c2089trrllrrll c2089trrllrrlr (by decide +kernel) c2089trrllrrll_closed c2089trrllrrlr_closed
theorem c2089trrllrrrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089trrllrrrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part079
