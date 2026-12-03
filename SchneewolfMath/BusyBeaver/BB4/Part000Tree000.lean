import SchneewolfMath.BusyBeaver.BB4.Part000DB
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part000
noncomputable def p0 : PartialMachine 4 := unpackPartial4 7
theorem b0 : SubtreeBound4 7 1 false p0 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part000
