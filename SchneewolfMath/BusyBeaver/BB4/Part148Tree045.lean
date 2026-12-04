import SchneewolfMath.BusyBeaver.BB4.Part148DB
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part148
noncomputable def p11307 : PartialMachine 4 := unpackPartial4 1714161033
theorem b11307 : SubtreeBound4 2 4 false p11307 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p11324 : PartialMachine 4 := unpackPartial4 1714549995
theorem b11324 : SubtreeBound4 2 4 false p11324 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p11325 : PartialMachine 4 := unpackPartial4 1714744476
theorem b11325 : SubtreeBound4 2 4 false p11325 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p11326 : PartialMachine 4 := unpackPartial4 1714938957
theorem b11326 : SubtreeBound4 2 4 false p11326 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p11327 : PartialMachine 4 := unpackPartial4 1715133438
theorem b11327 : SubtreeBound4 2 4 false p11327 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p11328 : PartialMachine 4 := unpackPartial4 1797009939
theorem b11328 : SubtreeBound4 3 4 false p11328 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part148
