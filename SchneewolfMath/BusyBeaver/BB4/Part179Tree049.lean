import SchneewolfMath.BusyBeaver.BB4.Part179DB
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part179
noncomputable def p12299 : PartialMachine 4 := unpackPartial4 1701909843
theorem b12299 : SubtreeBound4 2 4 false p12299 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p12316 : PartialMachine 4 := unpackPartial4 1702298805
theorem b12316 : SubtreeBound4 2 4 false p12316 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p12317 : PartialMachine 4 := unpackPartial4 1702493286
theorem b12317 : SubtreeBound4 2 4 false p12317 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p12318 : PartialMachine 4 := unpackPartial4 1702687767
theorem b12318 : SubtreeBound4 2 4 false p12318 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p12319 : PartialMachine 4 := unpackPartial4 1702882248
theorem b12319 : SubtreeBound4 2 4 false p12319 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p12320 : PartialMachine 4 := unpackPartial4 1784758749
theorem b12320 : SubtreeBound4 3 4 false p12320 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part179
