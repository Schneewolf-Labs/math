import SchneewolfMath.BusyBeaver.BB4.Part142C00514Check064
import SchneewolfMath.BusyBeaver.BB4.Part142C00514Check096
import SchneewolfMath.BusyBeaver.BB4.Part142C00514Check111
import SchneewolfMath.BusyBeaver.BB4.Part142C00514Check127
import SchneewolfMath.BusyBeaver.BB4.Part142C00514Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part142
theorem c514trr_closed : every (GhostNGram.checkLocal c514M c514S 2) c514trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 432522499971215) c514trrl c514trrr (by decide +kernel) c514trrl_closed c514trrr_closed
theorem c514tr_closed : every (GhostNGram.checkLocal c514M c514S 2) c514tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 464683215152483) c514trl c514trr (by decide +kernel) c514trl_closed c514trr_closed
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 2) c514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 464618790576022) c514tl c514tr (by decide +kernel) c514tl_closed c514tr_closed
end SchneewolfMath.BusyBeaver.BB4.Part142
