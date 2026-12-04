import SchneewolfMath.BusyBeaver.BB4.Part134DB
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part134
noncomputable def p4009 : PartialMachine 4 := unpackPartial4 35582636709
theorem b4009 : SubtreeBound4 2 4 false p4009 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p4026 : PartialMachine 4 := unpackPartial4 35586720810
theorem b4026 : SubtreeBound4 2 4 false p4026 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p4027 : PartialMachine 4 := unpackPartial4 35590804911
theorem b4027 : SubtreeBound4 2 4 false p4027 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p4028 : PartialMachine 4 := unpackPartial4 37310211432
theorem b4028 : SubtreeBound4 3 4 false p4028 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p4029 : PartialMachine 4 := unpackPartial4 1459972854
theorem b4029 : SubtreeBound4 4 4 false p4029 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p4030 : PartialMachine 4 := unpackPartial4 1545738975
theorem b4030 : SubtreeBound4 4 4 false p4030 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p4031 : PartialMachine 4 := unpackPartial4 1631505096
theorem b4031 : SubtreeBound4 4 4 false p4031 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p4032 : PartialMachine 4 := unpackPartial4 1717271217
theorem b4032 : SubtreeBound4 4 4 false p4032 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part134
