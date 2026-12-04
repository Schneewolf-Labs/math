import SchneewolfMath.BusyBeaver.BB4.Part036C00659Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part036
theorem c659tllllllll_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tllllllll.values = true := by
  decide +kernel
theorem c659tlllllllr_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tlllllllr.values = true := by
  decide +kernel
theorem c659tlllllll_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tlllllll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 10578126657803636) c659tllllllll c659tlllllllr (by decide +kernel) c659tllllllll_closed c659tlllllllr_closed
theorem c659tllllllrl_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tllllllrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part036
