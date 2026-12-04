import SchneewolfMath.BusyBeaver.BB4.Part036C00659Check001
import SchneewolfMath.BusyBeaver.BB4.Part036C00659Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part036
theorem c659tlllllrrl_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tlllllrrl.values = true := by
  decide +kernel
theorem c659tlllllrrr_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tlllllrrr.values = true := by
  decide +kernel
theorem c659tlllllrr_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tlllllrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1843389918552267148) c659tlllllrrl c659tlllllrrr (by decide +kernel) c659tlllllrrl_closed c659tlllllrrr_closed
theorem c659tlllllr_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tlllllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 168625748580748) c659tlllllrl c659tlllllrr (by decide +kernel) c659tlllllrl_closed c659tlllllrr_closed
theorem c659tlllll_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tlllll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1843543175534466420) c659tllllll c659tlllllr (by decide +kernel) c659tllllll_closed c659tlllllr_closed
theorem c659tllllrlll_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tllllrlll.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part036
