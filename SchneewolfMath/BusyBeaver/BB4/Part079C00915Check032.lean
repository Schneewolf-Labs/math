import SchneewolfMath.BusyBeaver.BB4.Part079C00915Check016
import SchneewolfMath.BusyBeaver.BB4.Part079C00915Check023
import SchneewolfMath.BusyBeaver.BB4.Part079C00915Check031
import SchneewolfMath.BusyBeaver.BB4.Part079C00915Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c915tr_closed : every (GhostNGram.checkLocal c915M c915S 2) c915tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 361572439920518) c915trl c915trr (by decide +kernel) c915trl_closed c915trr_closed
theorem c915t_closed : every (GhostNGram.checkLocal c915M c915S 2) c915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 358781929675054) c915tl c915tr (by decide +kernel) c915tl_closed c915tr_closed
end SchneewolfMath.BusyBeaver.BB4.Part079
