import SchneewolfMath.BusyBeaver.BB4.Part138C04975Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
theorem c4975tlrrrlrll_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tlrrrlrll.values = true := by
  decide +kernel
theorem c4975tlrrrlrlr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tlrrrlrlr.values = true := by
  decide +kernel
theorem c4975tlrrrlrl_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tlrrrlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2103385290) c4975tlrrrlrll c4975tlrrrlrlr (by decide +kernel) c4975tlrrrlrll_closed c4975tlrrrlrlr_closed
theorem c4975tlrrrlrrl_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tlrrrlrrl.values = true := by
  decide +kernel
theorem c4975tlrrrlrrr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tlrrrlrrr.values = true := by
  decide +kernel
theorem c4975tlrrrlrr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tlrrrlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2645779267132618) c4975tlrrrlrrl c4975tlrrrlrrr (by decide +kernel) c4975tlrrrlrrl_closed c4975tlrrrlrrr_closed
end SchneewolfMath.BusyBeaver.BB4.Part138
