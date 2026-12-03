import SchneewolfMath.BusyBeaver.BB4.Part028DB
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part028
noncomputable def p777 : PartialMachine 4 := unpackPartial4 37297959119
theorem b777 : SubtreeBound4 2 4 false p777 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p794 : PartialMachine 4 := unpackPartial4 37302043220
theorem b794 : SubtreeBound4 2 4 false p794 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p795 : PartialMachine 4 := unpackPartial4 37306127321
theorem b795 : SubtreeBound4 2 4 false p795 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p796 : PartialMachine 4 := unpackPartial4 1288440602
theorem b796 : SubtreeBound4 4 4 false p796 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p797 : PartialMachine 4 := unpackPartial4 1459972844
theorem b797 : SubtreeBound4 4 4 false p797 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p798 : PartialMachine 4 := unpackPartial4 1545738965
theorem b798 : SubtreeBound4 4 4 false p798 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p799 : PartialMachine 4 := unpackPartial4 1631505086
theorem b799 : SubtreeBound4 4 4 false p799 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p800 : PartialMachine 4 := unpackPartial4 1717271207
theorem b800 : SubtreeBound4 4 4 false p800 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part028
