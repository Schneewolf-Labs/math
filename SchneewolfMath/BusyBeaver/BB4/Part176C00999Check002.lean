import SchneewolfMath.BusyBeaver.BB4.Part176C00999Check001
import SchneewolfMath.BusyBeaver.BB4.Part176C00999Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
theorem c999tlllllrrl_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tlllllrrl.values = true := by
  decide +kernel
theorem c999tlllllrrr_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tlllllrrr.values = true := by
  decide +kernel
theorem c999tlllllrr_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tlllllrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1024941999525303096) c999tlllllrrl c999tlllllrrr (by decide +kernel) c999tlllllrrl_closed c999tlllllrrr_closed
theorem c999tlllllr_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tlllllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1020438399897932600) c999tlllllrl c999tlllllrr (by decide +kernel) c999tlllllrl_closed c999tlllllrr_closed
theorem c999tlllll_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tlllll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 971900733967668024) c999tllllll c999tlllllr (by decide +kernel) c999tllllll_closed c999tlllllr_closed
theorem c999tllllrlll_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tllllrlll.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part176
