import SchneewolfMath.BusyBeaver.BB4.Part076C02280Check005
import SchneewolfMath.BusyBeaver.BB4.Part076C02280Check007
import SchneewolfMath.BusyBeaver.BB4.Part076C02280Check009
import SchneewolfMath.BusyBeaver.BB4.Part076C02280Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part076
theorem c2280trrrrrll_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280trrrrrll.values = true := by
  decide +kernel
theorem c2280trrrrrlr_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280trrrrrlr.values = true := by
  decide +kernel
theorem c2280trrrrrl_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280trrrrrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 642511753761663) c2280trrrrrll c2280trrrrrlr (by decide +kernel) c2280trrrrrll_closed c2280trrrrrlr_closed
theorem c2280trrrrrrl_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280trrrrrrl.values = true := by
  decide +kernel
theorem c2280trrrrrrr_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280trrrrrrr.values = true := by
  decide +kernel
theorem c2280trrrrrr_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280trrrrrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 588395165832063) c2280trrrrrrl c2280trrrrrrr (by decide +kernel) c2280trrrrrrl_closed c2280trrrrrrr_closed
theorem c2280trrrrr_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280trrrrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 584546875134847) c2280trrrrrl c2280trrrrrr (by decide +kernel) c2280trrrrrl_closed c2280trrrrrr_closed
theorem c2280trrrr_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280trrrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 9193056162687) c2280trrrrl c2280trrrrr (by decide +kernel) c2280trrrrl_closed c2280trrrrr_closed
theorem c2280trrr_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1986101039999) c2280trrrl c2280trrrr (by decide +kernel) c2280trrrl_closed c2280trrrr_closed
theorem c2280trr_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 589674149568914) c2280trrl c2280trrr (by decide +kernel) c2280trrl_closed c2280trrr_closed
theorem c2280tr_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 338182339550342) c2280trl c2280trr (by decide +kernel) c2280trl_closed c2280trr_closed
theorem c2280t_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 638684021378630) c2280tl c2280tr (by decide +kernel) c2280tl_closed c2280tr_closed
end SchneewolfMath.BusyBeaver.BB4.Part076
