import SchneewolfMath.BusyBeaver.BB4.Part148C00854Check003
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part148
noncomputable def c854 : VerifiedNonhalting4 := ⟨c854M,
  GhostNGram.check_neverHalts c854M c854S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c854t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part148
