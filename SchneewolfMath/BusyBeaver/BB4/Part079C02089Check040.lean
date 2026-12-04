import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089tlrrrrlll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrrrrlll.values = true := by
  decide +kernel
theorem c2089tlrrrrllr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrrrrllr.values = true := by
  decide +kernel
theorem c2089tlrrrrll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrrrrll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 817687974170254682) c2089tlrrrrlll c2089tlrrrrllr (by decide +kernel) c2089tlrrrrlll_closed c2089tlrrrrllr_closed
theorem c2089tlrrrrlrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrrrrlrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part079
