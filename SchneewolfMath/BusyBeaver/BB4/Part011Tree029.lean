import SchneewolfMath.BusyBeaver.BB4.Part011DB
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part011
noncomputable def p3522 : PartialMachine 4 := unpackPartial4 774406907
theorem b3522 : SubtreeBound4 2 4 false p3522 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p3539 : PartialMachine 4 := unpackPartial4 860173028
theorem b3539 : SubtreeBound4 2 4 false p3539 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p3556 : PartialMachine 4 := unpackPartial4 1031705270
theorem b3556 : SubtreeBound4 2 4 false p3556 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p3573 : PartialMachine 4 := unpackPartial4 1117471391
theorem b3573 : SubtreeBound4 2 4 false p3573 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p3574 : PartialMachine 4 := unpackPartial4 1203237512
theorem b3574 : SubtreeBound4 2 4 false p3574 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p3591 : PartialMachine 4 := unpackPartial4 1289003633
theorem b3591 : SubtreeBound4 2 4 false p3591 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p3592 : PartialMachine 4 := unpackPartial4 1460535875
theorem b3592 : SubtreeBound4 2 4 false p3592 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p3609 : PartialMachine 4 := unpackPartial4 1546301996
theorem b3609 : SubtreeBound4 2 4 false p3609 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p3626 : PartialMachine 4 := unpackPartial4 1632068117
theorem b3626 : SubtreeBound4 2 4 false p3626 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part011
