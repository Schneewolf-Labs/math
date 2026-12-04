import SchneewolfMath.BusyBeaver.BB4.Part169C00522Check000
import SchneewolfMath.BusyBeaver.BB4.Part169C00522Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
theorem c522trrrll_closed : every (GhostNGram.checkLocal c522M c522S 3) c522trrrll.values = true := by
  decide +kernel
theorem c522trrrlr_closed : every (GhostNGram.checkLocal c522M c522S 3) c522trrrlr.values = true := by
  decide +kernel
theorem c522trrrl_closed : every (GhostNGram.checkLocal c522M c522S 3) c522trrrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2994339529697455) c522trrrll c522trrrlr (by decide +kernel) c522trrrll_closed c522trrrlr_closed
theorem c522trrrrl_closed : every (GhostNGram.checkLocal c522M c522S 3) c522trrrrl.values = true := by
  decide +kernel
theorem c522trrrrr_closed : every (GhostNGram.checkLocal c522M c522S 3) c522trrrrr.values = true := by
  decide +kernel
theorem c522trrrr_closed : every (GhostNGram.checkLocal c522M c522S 3) c522trrrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3697342165522607) c522trrrrl c522trrrrr (by decide +kernel) c522trrrrl_closed c522trrrrr_closed
theorem c522trrr_closed : every (GhostNGram.checkLocal c522M c522S 3) c522trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1243229901265071) c522trrrl c522trrrr (by decide +kernel) c522trrrl_closed c522trrrr_closed
theorem c522trr_closed : every (GhostNGram.checkLocal c522M c522S 3) c522trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1241463726979875) c522trrl c522trrr (by decide +kernel) c522trrl_closed c522trrr_closed
theorem c522tr_closed : every (GhostNGram.checkLocal c522M c522S 3) c522tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 797236126858019) c522trl c522trr (by decide +kernel) c522trl_closed c522trr_closed
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 3) c522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1243169771724102) c522tl c522tr (by decide +kernel) c522tl_closed c522tr_closed
end SchneewolfMath.BusyBeaver.BB4.Part169
