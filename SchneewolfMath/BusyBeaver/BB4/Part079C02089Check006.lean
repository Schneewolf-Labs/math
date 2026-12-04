import SchneewolfMath.BusyBeaver.BB4.Part079C02089Check005
import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089tlllrllrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlllrllrl.values = true := by
  decide +kernel
theorem c2089tlllrllrr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlllrllrr.values = true := by
  decide +kernel
theorem c2089tlllrllr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlllrllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2483213512031426624) c2089tlllrllrl c2089tlllrllrr (by decide +kernel) c2089tlllrllrl_closed c2089tlllrllrr_closed
theorem c2089tlllrll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlllrll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1382083403139340352) c2089tlllrlll c2089tlllrllr (by decide +kernel) c2089tlllrlll_closed c2089tlllrllr_closed
theorem c2089tlllrlrll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlllrlrll.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part079
