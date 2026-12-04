import SchneewolfMath.BusyBeaver.BB4.Part111DB
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part111
noncomputable def p2522 : PartialMachine 4 := unpackPartial4 33726313359
theorem b2522 : SubtreeBound4 2 4 false p2522 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p2539 : PartialMachine 4 := unpackPartial4 35527401900
theorem b2539 : SubtreeBound4 2 4 false p2539 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p2540 : PartialMachine 4 := unpackPartial4 37328490441
theorem b2540 : SubtreeBound4 2 4 false p2540 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p2541 : PartialMachine 4 := unpackPartial4 1478251863
theorem b2541 : SubtreeBound4 3 4 false p2541 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p2542 : PartialMachine 4 := unpackPartial4 1564017984
theorem b2542 : SubtreeBound4 3 4 false p2542 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p2543 : PartialMachine 4 := unpackPartial4 1649784105
theorem b2543 : SubtreeBound4 3 4 false p2543 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p2544 : PartialMachine 4 := unpackPartial4 1735550226
theorem b2544 : SubtreeBound4 3 4 false p2544 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part111
