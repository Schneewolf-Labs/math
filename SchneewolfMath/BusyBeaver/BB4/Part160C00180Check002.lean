import SchneewolfMath.BusyBeaver.BB4.Part160C00180Check001
import SchneewolfMath.BusyBeaver.BB4.Part160C00180Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part160
theorem c180trrlrll_closed : every (GhostNGram.checkLocal c180M c180S 2) c180trrlrll.values = true := by
  decide +kernel
theorem c180trrlrlr_closed : every (GhostNGram.checkLocal c180M c180S 2) c180trrlrlr.values = true := by
  decide +kernel
theorem c180trrlrl_closed : every (GhostNGram.checkLocal c180M c180S 2) c180trrlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3218204260311) c180trrlrll c180trrlrlr (by decide +kernel) c180trrlrll_closed c180trrlrlr_closed
theorem c180trrlrrl_closed : every (GhostNGram.checkLocal c180M c180S 2) c180trrlrrl.values = true := by
  decide +kernel
theorem c180trrlrrr_closed : every (GhostNGram.checkLocal c180M c180S 2) c180trrlrrr.values = true := by
  decide +kernel
theorem c180trrlrr_closed : every (GhostNGram.checkLocal c180M c180S 2) c180trrlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3218138529791) c180trrlrrl c180trrlrrr (by decide +kernel) c180trrlrrl_closed c180trrlrrr_closed
theorem c180trrlr_closed : every (GhostNGram.checkLocal c180M c180S 2) c180trrlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3218205571031) c180trrlrl c180trrlrr (by decide +kernel) c180trrlrl_closed c180trrlrr_closed
theorem c180trrl_closed : every (GhostNGram.checkLocal c180M c180S 2) c180trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3218140559319) c180trrll c180trrlr (by decide +kernel) c180trrll_closed c180trrlr_closed
theorem c180trrrlll_closed : every (GhostNGram.checkLocal c180M c180S 2) c180trrrlll.values = true := by
  decide +kernel
theorem c180trrrllr_closed : every (GhostNGram.checkLocal c180M c180S 2) c180trrrllr.values = true := by
  decide +kernel
theorem c180trrrll_closed : every (GhostNGram.checkLocal c180M c180S 2) c180trrrll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3218142593023) c180trrrlll c180trrrllr (by decide +kernel) c180trrrlll_closed c180trrrllr_closed
theorem c180trrrlrl_closed : every (GhostNGram.checkLocal c180M c180S 2) c180trrrlrl.values = true := by
  decide +kernel
theorem c180trrrlrr_closed : every (GhostNGram.checkLocal c180M c180S 2) c180trrrlrr.values = true := by
  decide +kernel
theorem c180trrrlr_closed : every (GhostNGram.checkLocal c180M c180S 2) c180trrrlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3218270543871) c180trrrlrl c180trrrlrr (by decide +kernel) c180trrrlrl_closed c180trrrlrr_closed
theorem c180trrrl_closed : every (GhostNGram.checkLocal c180M c180S 2) c180trrrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3218138947583) c180trrrll c180trrrlr (by decide +kernel) c180trrrll_closed c180trrrlr_closed
theorem c180trrrrll_closed : every (GhostNGram.checkLocal c180M c180S 2) c180trrrrll.values = true := by
  decide +kernel
theorem c180trrrrlr_closed : every (GhostNGram.checkLocal c180M c180S 2) c180trrrrlr.values = true := by
  decide +kernel
theorem c180trrrrl_closed : every (GhostNGram.checkLocal c180M c180S 2) c180trrrrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3218138988543) c180trrrrll c180trrrrlr (by decide +kernel) c180trrrrll_closed c180trrrrlr_closed
theorem c180trrrrrl_closed : every (GhostNGram.checkLocal c180M c180S 2) c180trrrrrl.values = true := by
  decide +kernel
theorem c180trrrrrr_closed : every (GhostNGram.checkLocal c180M c180S 2) c180trrrrrr.values = true := by
  decide +kernel
theorem c180trrrrr_closed : every (GhostNGram.checkLocal c180M c180S 2) c180trrrrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3218142658559) c180trrrrrl c180trrrrrr (by decide +kernel) c180trrrrrl_closed c180trrrrrr_closed
theorem c180trrrr_closed : every (GhostNGram.checkLocal c180M c180S 2) c180trrrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3218270584831) c180trrrrl c180trrrrr (by decide +kernel) c180trrrrl_closed c180trrrrr_closed
theorem c180trrr_closed : every (GhostNGram.checkLocal c180M c180S 2) c180trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3218142617599) c180trrrl c180trrrr (by decide +kernel) c180trrrl_closed c180trrrr_closed
theorem c180trr_closed : every (GhostNGram.checkLocal c180M c180S 2) c180trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3218228576255) c180trrl c180trrr (by decide +kernel) c180trrl_closed c180trrr_closed
theorem c180tr_closed : every (GhostNGram.checkLocal c180M c180S 2) c180tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3218155173847) c180trl c180trr (by decide +kernel) c180trl_closed c180trr_closed
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 2) c180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33166415574) c180tl c180tr (by decide +kernel) c180tl_closed c180tr_closed
end SchneewolfMath.BusyBeaver.BB4.Part160
