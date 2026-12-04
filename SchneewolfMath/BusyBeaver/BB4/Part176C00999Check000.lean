import SchneewolfMath.BusyBeaver.BB4.Part176C00999Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
theorem c999tllllllll_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tllllllll.values = true := by
  decide +kernel
theorem c999tlllllllr_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tlllllllr.values = true := by
  decide +kernel
theorem c999tlllllll_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tlllllll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1885005558417036088) c999tllllllll c999tlllllllr (by decide +kernel) c999tllllllll_closed c999tlllllllr_closed
theorem c999tllllllrl_closed : every (GhostNGram.checkLocal c999M c999S 3) c999tllllllrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part176
