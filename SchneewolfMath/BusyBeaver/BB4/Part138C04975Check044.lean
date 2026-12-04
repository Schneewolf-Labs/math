import SchneewolfMath.BusyBeaver.BB4.Part138C04975Check042
import SchneewolfMath.BusyBeaver.BB4.Part138C04975Check043
import SchneewolfMath.BusyBeaver.BB4.Part138C04975Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
theorem c4975trlllrrrl_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trlllrrrl.values = true := by
  decide +kernel
theorem c4975trlllrrrr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trlllrrrr.values = true := by
  decide +kernel
theorem c4975trlllrrr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trlllrrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2589760008690890) c4975trlllrrrl c4975trlllrrrr (by decide +kernel) c4975trlllrrrl_closed c4975trlllrrrr_closed
theorem c4975trlllrr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trlllrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1806770290760906) c4975trlllrrl c4975trlllrrr (by decide +kernel) c4975trlllrrl_closed c4975trlllrrr_closed
theorem c4975trlllr_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trlllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 4501810729393354) c4975trlllrl c4975trlllrr (by decide +kernel) c4975trlllrl_closed c4975trlllrr_closed
theorem c4975trlll_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1096876621241546) c4975trllll c4975trlllr (by decide +kernel) c4975trllll_closed c4975trlllr_closed
theorem c4975trllrllll_closed : every (GhostNGram.checkLocal c4975M c4975S 3) c4975trllrllll.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part138
