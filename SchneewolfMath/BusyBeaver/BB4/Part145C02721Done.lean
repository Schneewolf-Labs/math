import SchneewolfMath.BusyBeaver.BB4.Part145C02721Check002
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c2721 : VerifiedNonhalting4 := ⟨c2721M,
  GhostNGram.check_neverHalts c2721M c2721S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2721t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145
