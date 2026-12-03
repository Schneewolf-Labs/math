import SchneewolfMath.BusyBeaver.BB4.Part011DB
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part011
noncomputable def p368 : PartialMachine 4 := unpackPartial4 31821659045
theorem b368 : SubtreeBound4 2 4 false p368 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p385 : PartialMachine 4 := unpackPartial4 33622747586
theorem b385 : SubtreeBound4 2 4 false p385 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p402 : PartialMachine 4 := unpackPartial4 35423836127
theorem b402 : SubtreeBound4 2 4 false p402 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p419 : PartialMachine 4 := unpackPartial4 37224924668
theorem b419 : SubtreeBound4 2 4 false p419 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p436 : PartialMachine 4 := unpackPartial4 1288919969
theorem b436 : SubtreeBound4 3 4 false p436 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p438 : PartialMachine 4 := unpackPartial4 1460452253
theorem b438 : SubtreeBound4 2 4 false p438 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p439 : PartialMachine 4 := unpackPartial4 1460452274
theorem b439 : SubtreeBound4 2 4 false p439 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p440 : PartialMachine 4 := unpackPartial4 1460452295
theorem b440 : SubtreeBound4 2 4 false p440 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p457 : PartialMachine 4 := unpackPartial4 1460452316
theorem b457 : SubtreeBound4 2 4 false p457 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p458 : PartialMachine 4 := unpackPartial4 1460452358
theorem b458 : SubtreeBound4 2 4 false p458 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p459 : PartialMachine 4 := unpackPartial4 1460452379
theorem b459 : SubtreeBound4 2 4 false p459 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p460 : PartialMachine 4 := unpackPartial4 1460452400
theorem b460 : SubtreeBound4 2 4 false p460 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p477 : PartialMachine 4 := unpackPartial4 1460452421
theorem b477 : SubtreeBound4 2 4 false p477 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part011
