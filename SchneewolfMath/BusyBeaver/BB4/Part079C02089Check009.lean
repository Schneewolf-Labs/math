import SchneewolfMath.BusyBeaver.BB4.Part079C02089Check008
import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089tlllrrlrr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlllrrlrr.values = true := by
  decide +kernel
theorem c2089tlllrrlr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlllrrlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1185909969528429401) c2089tlllrrlrl c2089tlllrrlrr (by decide +kernel) c2089tlllrrlrl_closed c2089tlllrrlrr_closed
theorem c2089tlllrrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlllrrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2475012586305100633) c2089tlllrrll c2089tlllrrlr (by decide +kernel) c2089tlllrrll_closed c2089tlllrrlr_closed
theorem c2089tlllrrrll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlllrrrll.values = true := by
  decide +kernel
theorem c2089tlllrrrlr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlllrrrlr.values = true := by
  decide +kernel
theorem c2089tlllrrrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlllrrrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 817794850938559321) c2089tlllrrrll c2089tlllrrrlr (by decide +kernel) c2089tlllrrrll_closed c2089tlllrrrlr_closed
end SchneewolfMath.BusyBeaver.BB4.Part079
