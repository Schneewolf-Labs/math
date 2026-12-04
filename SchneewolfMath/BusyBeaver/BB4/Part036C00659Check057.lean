import SchneewolfMath.BusyBeaver.BB4.Part036C00659Check056
import SchneewolfMath.BusyBeaver.BB4.Part036C00659Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part036
theorem c659trlrlrlrl_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trlrlrlrl.values = true := by
  decide +kernel
theorem c659trlrlrlrr_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trlrlrlrr.values = true := by
  decide +kernel
theorem c659trlrlrlr_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trlrlrlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2708325354279855483) c659trlrlrlrl c659trlrlrlrr (by decide +kernel) c659trlrlrlrl_closed c659trlrlrlrr_closed
theorem c659trlrlrl_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trlrlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2700444054931957115) c659trlrlrll c659trlrlrlr (by decide +kernel) c659trlrlrll_closed c659trlrlrlr_closed
theorem c659trlrlrrll_closed : every (GhostNGram.checkLocal c659M c659S 3) c659trlrlrrll.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part036
