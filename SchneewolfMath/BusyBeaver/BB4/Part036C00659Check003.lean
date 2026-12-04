import SchneewolfMath.BusyBeaver.BB4.Part036C00659Check002
import SchneewolfMath.BusyBeaver.BB4.Part036C00659Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part036
theorem c659tllllrllr_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tllllrllr.values = true := by
  decide +kernel
theorem c659tllllrll_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tllllrll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2708239376681802124) c659tllllrlll c659tllllrllr (by decide +kernel) c659tllllrlll_closed c659tllllrllr_closed
theorem c659tllllrlrl_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tllllrlrl.values = true := by
  decide +kernel
theorem c659tllllrlrr_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tllllrlrr.values = true := by
  decide +kernel
theorem c659tllllrlr_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tllllrlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2684683439568329100) c659tllllrlrl c659tllllrlrr (by decide +kernel) c659tllllrlrl_closed c659tllllrlrr_closed
theorem c659tllllrl_closed : every (GhostNGram.checkLocal c659M c659S 3) c659tllllrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1835684541064812940) c659tllllrll c659tllllrlr (by decide +kernel) c659tllllrll_closed c659tllllrlr_closed
end SchneewolfMath.BusyBeaver.BB4.Part036
