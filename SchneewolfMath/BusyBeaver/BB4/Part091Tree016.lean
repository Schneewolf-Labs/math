import SchneewolfMath.BusyBeaver.BB4.Part091DB
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part091
noncomputable def p4024 : PartialMachine 4 := unpackPartial4 1290558546
theorem b4024 : SubtreeBound4 2 4 false p4024 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p4041 : PartialMachine 4 := unpackPartial4 1462090788
theorem b4041 : SubtreeBound4 2 4 false p4041 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p4058 : PartialMachine 4 := unpackPartial4 1547856909
theorem b4058 : SubtreeBound4 2 4 false p4058 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p4075 : PartialMachine 4 := unpackPartial4 1633623030
theorem b4075 : SubtreeBound4 2 4 false p4075 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p4076 : PartialMachine 4 := unpackPartial4 1719389151
theorem b4076 : SubtreeBound4 2 4 false p4076 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part091
