import SchneewolfMath.BusyBeaver.BB4.Part200C01078Check000
import SchneewolfMath.BusyBeaver.BB4.Part200C01078Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part200
theorem c1078trrrrr_closed : every (GhostNGram.checkLocal c1078M c1078S 2) c1078trrrrr.values = true := by
  decide +kernel
theorem c1078trrrr_closed : every (GhostNGram.checkLocal c1078M c1078S 2) c1078trrrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1427362254207) c1078trrrrl c1078trrrrr (by decide +kernel) c1078trrrrl_closed c1078trrrrr_closed
theorem c1078trrr_closed : every (GhostNGram.checkLocal c1078M c1078S 2) c1078trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3102400511359) c1078trrrl c1078trrrr (by decide +kernel) c1078trrrl_closed c1078trrrr_closed
theorem c1078trr_closed : every (GhostNGram.checkLocal c1078M c1078S 2) c1078trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1510577246187) c1078trrl c1078trrr (by decide +kernel) c1078trrl_closed c1078trrr_closed
theorem c1078tr_closed : every (GhostNGram.checkLocal c1078M c1078S 2) c1078tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1427271800407) c1078trl c1078trr (by decide +kernel) c1078trl_closed c1078trr_closed
theorem c1078t_closed : every (GhostNGram.checkLocal c1078M c1078S 2) c1078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1510577233021) c1078tl c1078tr (by decide +kernel) c1078tl_closed c1078tr_closed
end SchneewolfMath.BusyBeaver.BB4.Part200
