import SchneewolfMath.BusyBeaver.BB4.Part042DB
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part042
noncomputable def p3790 : PartialMachine 4 := unpackPartial4 1547768867
theorem b3790 : SubtreeBound4 2 4 false p3790 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p3807 : PartialMachine 4 := unpackPartial4 1633534568
theorem b3807 : SubtreeBound4 3 4 false p3807 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p3808 : PartialMachine 4 := unpackPartial4 1719300689
theorem b3808 : SubtreeBound4 3 4 false p3808 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part042
