import SchneewolfMath.BusyBeaver.BB4.Part011DB
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part011
noncomputable def p5273 : PartialMachine 4 := unpackPartial4 1632077336
theorem b5273 : SubtreeBound4 2 4 false p5273 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p5290 : PartialMachine 4 := unpackPartial4 1632077357
theorem b5290 : SubtreeBound4 2 4 false p5290 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p5307 : PartialMachine 4 := unpackPartial4 1632077378
theorem b5307 : SubtreeBound4 2 4 false p5307 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p5324 : PartialMachine 4 := unpackPartial4 1632077420
theorem b5324 : SubtreeBound4 2 4 false p5324 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p5325 : PartialMachine 4 := unpackPartial4 1632077441
theorem b5325 : SubtreeBound4 2 4 false p5325 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p5326 : PartialMachine 4 := unpackPartial4 1632077462
theorem b5326 : SubtreeBound4 2 4 false p5326 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p5343 : PartialMachine 4 := unpackPartial4 1632077483
theorem b5343 : SubtreeBound4 2 4 false p5343 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p5360 : PartialMachine 4 := unpackPartial4 1717843184
theorem b5360 : SubtreeBound4 3 4 false p5360 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part011
