import SchneewolfMath.BusyBeaver.BB4.Part138C04975Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
theorem c4975tlrlllrll_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tlrlllrll.values = true := by
  decide +kernel
theorem c4975tlrlllrlr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tlrlllrlr.values = true := by
  decide +kernel
theorem c4975tlrlllrl_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tlrlllrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 113495808876466) c4975tlrlllrll c4975tlrlllrlr (by decide +kernel) c4975tlrlllrll_closed c4975tlrlllrlr_closed
theorem c4975tlrlllrrl_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tlrlllrrl.values = true := by
  decide +kernel
theorem c4975tlrlllrrr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tlrlllrrr.values = true := by
  decide +kernel
theorem c4975tlrlllrr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975tlrlllrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 4419320782200754) c4975tlrlllrrl c4975tlrlllrrr (by decide +kernel) c4975tlrlllrrl_closed c4975tlrlllrrr_closed
end SchneewolfMath.BusyBeaver.BB4.Part138
