import SchneewolfMath.BusyBeaver.BB4.Part079C02089Check037
import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089tlrrrllrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrrrllrl.values = true := by
  decide +kernel
theorem c2089tlrrrllrr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrrrllrr.values = true := by
  decide +kernel
theorem c2089tlrrrllr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrrrllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2128345966653661774) c2089tlrrrllrl c2089tlrrrllrr (by decide +kernel) c2089tlrrrllrl_closed c2089tlrrrllrr_closed
theorem c2089tlrrrll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrrrll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 825679774436745806) c2089tlrrrlll c2089tlrrrllr (by decide +kernel) c2089tlrrrlll_closed c2089tlrrrllr_closed
theorem c2089tlrrrlrll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrrrlrll.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part079
