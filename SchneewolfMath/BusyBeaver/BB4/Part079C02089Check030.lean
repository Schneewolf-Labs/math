import SchneewolfMath.BusyBeaver.BB4.Part079C02089Check029
import SchneewolfMath.BusyBeaver.BB4.Part079C02089Data
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
theorem c2089tlrlrrlrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrlrrlrl.values = true := by
  decide +kernel
theorem c2089tlrlrrlrr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrlrrlrr.values = true := by
  decide +kernel
theorem c2089tlrlrrlr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrlrrlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 825621942702105150) c2089tlrlrrlrl c2089tlrlrrlrr (by decide +kernel) c2089tlrlrrlrl_closed c2089tlrlrrlrr_closed
theorem c2089tlrlrrl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrlrrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2114724559478776382) c2089tlrlrrll c2089tlrlrrlr (by decide +kernel) c2089tlrlrrll_closed c2089tlrlrrlr_closed
theorem c2089tlrlrrrll_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tlrlrrrll.values = true := by
  decide +kernel
end SchneewolfMath.BusyBeaver.BB4.Part079
