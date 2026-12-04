import SchneewolfMath.BusyBeaver.BB4.Part130DB
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part130
noncomputable def p7804 : PartialMachine 4 := unpackPartial4 32249037888
theorem b7804 : SubtreeBound4 3 4 false p7804 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p7805 : PartialMachine 4 := unpackPartial4 34050126429
theorem b7805 : SubtreeBound4 3 4 false p7805 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p7806 : PartialMachine 4 := unpackPartial4 35851214970
theorem b7806 : SubtreeBound4 3 4 false p7806 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p7807 : PartialMachine 4 := unpackPartial4 37652303511
theorem b7807 : SubtreeBound4 3 4 false p7807 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p7808 : PartialMachine 4 := unpackPartial4 1716298812
theorem b7808 : SubtreeBound4 4 4 false p7808 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part130
