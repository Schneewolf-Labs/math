import SchneewolfMath.BusyBeaver.BB4.Part071DB
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part071
noncomputable def p5584 : PartialMachine 4 := unpackPartial4 37738074032
theorem b5584 : SubtreeBound4 3 4 false p5584 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part071
