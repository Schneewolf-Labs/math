import SchneewolfMath.BusyBeaver.BB4.Part057DB
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part057
noncomputable def p5288 : PartialMachine 4 := unpackPartial4 37620605303
theorem b5288 : SubtreeBound4 2 4 false p5288 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p5305 : PartialMachine 4 := unpackPartial4 37624689404
theorem b5305 : SubtreeBound4 2 4 false p5305 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p5306 : PartialMachine 4 := unpackPartial4 37628773505
theorem b5306 : SubtreeBound4 2 4 false p5306 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p5307 : PartialMachine 4 := unpackPartial4 37636941707
theorem b5307 : SubtreeBound4 2 4 false p5307 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p5324 : PartialMachine 4 := unpackPartial4 37641025808
theorem b5324 : SubtreeBound4 2 4 false p5324 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p5341 : PartialMachine 4 := unpackPartial4 37645109909
theorem b5341 : SubtreeBound4 2 4 false p5341 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p5342 : PartialMachine 4 := unpackPartial4 37649194010
theorem b5342 : SubtreeBound4 2 4 false p5342 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p5343 : PartialMachine 4 := unpackPartial4 37653278111
theorem b5343 : SubtreeBound4 3 4 false p5343 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p5344 : PartialMachine 4 := unpackPartial4 37739044232
theorem b5344 : SubtreeBound4 3 4 false p5344 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part057
