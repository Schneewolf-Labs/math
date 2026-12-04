import SchneewolfMath.BusyBeaver.BB4.Part168C02548Check000
import SchneewolfMath.BusyBeaver.BB4.Part168C02548Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
theorem c2548trrrlll_closed : every (GhostNGram.checkLocal c2548M c2548S 2) c2548trrrlll.values = true := by
  decide +kernel
theorem c2548trrrllr_closed : every (GhostNGram.checkLocal c2548M c2548S 2) c2548trrrllr.values = true := by
  decide +kernel
theorem c2548trrrll_closed : every (GhostNGram.checkLocal c2548M c2548S 2) c2548trrrll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1143660598847) c2548trrrlll c2548trrrllr (by decide +kernel) c2548trrrlll_closed c2548trrrllr_closed
theorem c2548trrrlr_closed : every (GhostNGram.checkLocal c2548M c2548S 2) c2548trrrlr.values = true := by
  decide +kernel
theorem c2548trrrl_closed : every (GhostNGram.checkLocal c2548M c2548S 2) c2548trrrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2828898391615) c2548trrrll c2548trrrlr (by decide +kernel) c2548trrrll_closed c2548trrrlr_closed
theorem c2548trrrrl_closed : every (GhostNGram.checkLocal c2548M c2548S 2) c2548trrrrl.values = true := by
  decide +kernel
theorem c2548trrrrr_closed : every (GhostNGram.checkLocal c2548M c2548S 2) c2548trrrrr.values = true := by
  decide +kernel
theorem c2548trrrr_closed : every (GhostNGram.checkLocal c2548M c2548S 2) c2548trrrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1410888095335) c2548trrrrl c2548trrrrr (by decide +kernel) c2548trrrrl_closed c2548trrrrr_closed
theorem c2548trrr_closed : every (GhostNGram.checkLocal c2548M c2548S 2) c2548trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 796644967) c2548trrrl c2548trrrr (by decide +kernel) c2548trrrl_closed c2548trrrr_closed
theorem c2548trr_closed : every (GhostNGram.checkLocal c2548M c2548S 2) c2548trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2828806116927) c2548trrl c2548trrr (by decide +kernel) c2548trrl_closed c2548trrr_closed
theorem c2548tr_closed : every (GhostNGram.checkLocal c2548M c2548S 2) c2548tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3661728086646) c2548trl c2548trr (by decide +kernel) c2548trl_closed c2548trr_closed
theorem c2548t_closed : every (GhostNGram.checkLocal c2548M c2548S 2) c2548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3659983225730) c2548tl c2548tr (by decide +kernel) c2548tl_closed c2548tr_closed
end SchneewolfMath.BusyBeaver.BB4.Part168
