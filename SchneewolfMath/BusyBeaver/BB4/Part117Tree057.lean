import SchneewolfMath.BusyBeaver.BB4.Part117DB
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part117
noncomputable def p14317 : PartialMachine 4 := unpackPartial4 1682253171
theorem b14317 : SubtreeBound4 2 4 false p14317 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p14334 : PartialMachine 4 := unpackPartial4 1682447652
theorem b14334 : SubtreeBound4 2 4 false p14334 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p14335 : PartialMachine 4 := unpackPartial4 1682642133
theorem b14335 : SubtreeBound4 2 4 false p14335 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p14336 : PartialMachine 4 := unpackPartial4 1764518634
theorem b14336 : SubtreeBound4 3 4 false p14336 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part117
