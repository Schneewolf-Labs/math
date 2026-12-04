import SchneewolfMath.BusyBeaver.BB4.Part118DB
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part118
noncomputable def p8542 : PartialMachine 4 := unpackPartial4 34191900873
theorem b8542 : SubtreeBound4 2 4 false p8542 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p8559 : PartialMachine 4 := unpackPartial4 35992989414
theorem b8559 : SubtreeBound4 2 4 false p8559 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p8560 : PartialMachine 4 := unpackPartial4 37794077955
theorem b8560 : SubtreeBound4 2 4 false p8560 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part118
