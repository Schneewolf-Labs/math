import SchneewolfMath.BusyBeaver.BB4.Part151DB
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part151
noncomputable def p16442 : PartialMachine 4 := unpackPartial4 37140625617
theorem b16442 : SubtreeBound4 2 4 false p16442 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p16459 : PartialMachine 4 := unpackPartial4 37226391738
theorem b16459 : SubtreeBound4 2 4 false p16459 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p16476 : PartialMachine 4 := unpackPartial4 37312157859
theorem b16476 : SubtreeBound4 2 4 false p16476 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p16477 : PartialMachine 4 := unpackPartial4 37483690101
theorem b16477 : SubtreeBound4 2 4 false p16477 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p16494 : PartialMachine 4 := unpackPartial4 37569456222
theorem b16494 : SubtreeBound4 2 4 false p16494 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p16511 : PartialMachine 4 := unpackPartial4 37655222343
theorem b16511 : SubtreeBound4 2 4 false p16511 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p16512 : PartialMachine 4 := unpackPartial4 37740988464
theorem b16512 : SubtreeBound4 2 4 false p16512 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part151
