import SchneewolfMath.BusyBeaver.BB4.Part137C02313Check001
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c2313 : VerifiedNonhalting4 := ⟨c2313M,
  GhostNGram.check_neverHalts c2313M c2313S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2313t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137
