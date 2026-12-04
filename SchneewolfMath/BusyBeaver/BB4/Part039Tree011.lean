import SchneewolfMath.BusyBeaver.BB4.Part039DB
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part039
noncomputable def p2797 : PartialMachine 4 := unpackPartial4 1547722541
theorem b2797 : SubtreeBound4 2 4 false p2797 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p2814 : PartialMachine 4 := unpackPartial4 1547722562
theorem b2814 : SubtreeBound4 2 4 false p2814 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p2831 : PartialMachine 4 := unpackPartial4 1633488263
theorem b2831 : SubtreeBound4 3 4 false p2831 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p2832 : PartialMachine 4 := unpackPartial4 1719254384
theorem b2832 : SubtreeBound4 3 4 false p2832 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part039
