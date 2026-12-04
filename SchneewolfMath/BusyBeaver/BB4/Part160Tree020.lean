import SchneewolfMath.BusyBeaver.BB4.Part160DB
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part160
noncomputable def p5050 : PartialMachine 4 := unpackPartial4 1714050153
theorem b5050 : SubtreeBound4 2 4 false p5050 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p5067 : PartialMachine 4 := unpackPartial4 1714244634
theorem b5067 : SubtreeBound4 2 4 false p5067 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p5084 : PartialMachine 4 := unpackPartial4 1714633596
theorem b5084 : SubtreeBound4 2 4 false p5084 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p5085 : PartialMachine 4 := unpackPartial4 1714828077
theorem b5085 : SubtreeBound4 2 4 false p5085 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p5086 : PartialMachine 4 := unpackPartial4 1715022558
theorem b5086 : SubtreeBound4 2 4 false p5086 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p5087 : PartialMachine 4 := unpackPartial4 1715217039
theorem b5087 : SubtreeBound4 2 4 false p5087 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p5088 : PartialMachine 4 := unpackPartial4 1797093540
theorem b5088 : SubtreeBound4 3 4 false p5088 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part160
