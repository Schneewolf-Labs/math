import SchneewolfMath.BusyBeaver.BB4.Part036C00659Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part036
theorem c659tllrrllll_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tllrrllll.values = true := by
  decide +kernel
theorem c659tllrrlllr_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tllrrlllr.values = true := by
  decide +kernel
theorem c659tllrrlll_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tllrrlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1182732963840271170) c659tllrrllll c659tllrrlllr (by decide +kernel) c659tllrrllll_closed c659tllrrlllr_closed
theorem c659tllrrllrl_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tllrrllrl.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part036
