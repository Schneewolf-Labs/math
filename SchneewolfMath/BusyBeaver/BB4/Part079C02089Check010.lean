import SchneewolfMath.BusyBeaver.BB4.Part079C02089Check005
import SchneewolfMath.BusyBeaver.BB4.Part079C02089Check007
import SchneewolfMath.BusyBeaver.BB4.Part079C02089Check009
import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089tlllrrrrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlllrrrrl.values = true := by
  decide +kernel
theorem c2089tlllrrrrr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlllrrrrr.values = true := by
  decide +kernel
theorem c2089tlllrrrr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlllrrrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 831305649820670809) c2089tlllrrrrl c2089tlllrrrrr (by decide +kernel) c2089tlllrrrrl_closed c2089tlllrrrrr_closed
theorem c2089tlllrrr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlllrrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 537445774134745945) c2089tlllrrrl c2089tlllrrrr (by decide +kernel) c2089tlllrrrl_closed c2089tlllrrrr_closed
theorem c2089tlllrr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlllrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1165697922152930137) c2089tlllrrl c2089tlllrrr (by decide +kernel) c2089tlllrrl_closed c2089tlllrrr_closed
theorem c2089tlllr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 34049) c2089tlllrl c2089tlllrr (by decide +kernel) c2089tlllrl_closed c2089tlllrr_closed
theorem c2089tlll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1610553123298170944) c2089tllll c2089tlllr (by decide +kernel) c2089tllll_closed c2089tlllr_closed
theorem c2089tllrlllll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tllrlllll.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part079
