import SchneewolfMath.BusyBeaver.BB4.Part168DB
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def p11055 : PartialMachine 4 := unpackPartial4 37667475234
theorem b11055 : SubtreeBound4 2 4 false p11055 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p11072 : PartialMachine 4 := unpackPartial4 37753241355
theorem b11072 : SubtreeBound4 2 4 false p11072 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part168
