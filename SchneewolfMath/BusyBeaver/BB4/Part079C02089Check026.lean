import SchneewolfMath.BusyBeaver.BB4.Part079C02089Check023
import SchneewolfMath.BusyBeaver.BB4.Part079C02089Check025
import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089tlrllrrrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrllrrrl.values = true := by
  decide +kernel
theorem c2089tlrllrrrr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrllrrrr.values = true := by
  decide +kernel
theorem c2089tlrllrrr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrllrrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1618524364348988297) c2089tlrllrrrl c2089tlrllrrrr (by decide +kernel) c2089tlrllrrrl_closed c2089tlrllrrrr_closed
theorem c2089tlrllrr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrllrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 8487497564035977) c2089tlrllrrl c2089tlrllrrr (by decide +kernel) c2089tlrllrrl_closed c2089tlrllrrr_closed
theorem c2089tlrllr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1394382321957084041) c2089tlrllrl c2089tlrllrr (by decide +kernel) c2089tlrllrl_closed c2089tlrllrr_closed
theorem c2089tlrll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 25164889934142345) c2089tlrlll c2089tlrllr (by decide +kernel) c2089tlrlll_closed c2089tlrllr_closed
theorem c2089tlrlrllll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrlrllll.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part079
