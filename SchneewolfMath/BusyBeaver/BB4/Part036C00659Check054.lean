import SchneewolfMath.BusyBeaver.BB4.Part036C00659Check053
import SchneewolfMath.BusyBeaver.BB4.Part036C00659Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part036
theorem c659trlrllllr_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trlrllllr.values = true := by
  decide +kernel
theorem c659trlrllll_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trlrllll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2191536197527463291) c659trlrlllll c659trlrllllr (by decide +kernel) c659trlrlllll_closed c659trlrllllr_closed
theorem c659trlrlllrl_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trlrlllrl.values = true := by
  decide +kernel
theorem c659trlrlllrr_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trlrlllrr.values = true := by
  decide +kernel
theorem c659trlrlllr_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trlrlllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2708324254768227707) c659trlrlllrl c659trlrlllrr (by decide +kernel) c659trlrlllrl_closed c659trlrlllrr_closed
theorem c659trlrlll_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trlrlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2700442955420329339) c659trlrllll c659trlrlllr (by decide +kernel) c659trlrllll_closed c659trlrlllr_closed
end SchneewolfMath.BusyBeaver.BB4.Part036
