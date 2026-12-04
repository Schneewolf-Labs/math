import SchneewolfMath.BusyBeaver.BB4.Part138C04975Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
theorem c4975tlrrllrll_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tlrrllrll.values = true := by
  decide +kernel
theorem c4975tlrrllrlr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tlrrllrlr.values = true := by
  decide +kernel
theorem c4975tlrrllrl_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tlrrllrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3740949463920562) c4975tlrrllrll c4975tlrrllrlr (by decide +kernel) c4975tlrrllrll_closed c4975tlrrllrlr_closed
theorem c4975tlrrllrrl_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tlrrllrrl.values = true := by
  decide +kernel
theorem c4975tlrrllrrr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tlrrllrrr.values = true := by
  decide +kernel
theorem c4975tlrrllrr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tlrrllrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 34358327734194) c4975tlrrllrrl c4975tlrrllrrr (by decide +kernel) c4975tlrrllrrl_closed c4975tlrrllrrr_closed
end SchneewolfMath.BusyBeaver.BB4.Part138
