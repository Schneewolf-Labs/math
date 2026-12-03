import SchneewolfMath.BusyBeaver.BB4.Part079C00912Check064
import SchneewolfMath.BusyBeaver.BB4.Part079C00912Check096
import SchneewolfMath.BusyBeaver.BB4.Part079C00912Check112
import SchneewolfMath.BusyBeaver.BB4.Part079C00912Check119
import SchneewolfMath.BusyBeaver.BB4.Part079C00912Check127
import SchneewolfMath.BusyBeaver.BB4.Part079C00912Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c912trrr_closed : every (GhostNGram.checkLocal c912M c912S 2) c912trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 133476870639727) c912trrrl c912trrrr (by decide +kernel) c912trrrl_closed c912trrrr_closed
theorem c912trr_closed : every (GhostNGram.checkLocal c912M c912S 2) c912trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 319812472626743) c912trrl c912trrr (by decide +kernel) c912trrl_closed c912trrr_closed
theorem c912tr_closed : every (GhostNGram.checkLocal c912M c912S 2) c912tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 251342124076686) c912trl c912trr (by decide +kernel) c912trl_closed c912trr_closed
theorem c912t_closed : every (GhostNGram.checkLocal c912M c912S 2) c912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 358502488199774) c912tl c912tr (by decide +kernel) c912tl_closed c912tr_closed
end SchneewolfMath.BusyBeaver.BB4.Part079
