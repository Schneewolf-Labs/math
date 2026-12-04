import SchneewolfMath.BusyBeaver.BB4.Part116DB
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part116
noncomputable def p4059 : PartialMachine 4 := unpackPartial4 37695087126
theorem b4059 : SubtreeBound4 2 4 false p4059 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p4060 : PartialMachine 4 := unpackPartial4 1673705268
theorem b4060 : SubtreeBound4 3 4 false p4060 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p4061 : PartialMachine 4 := unpackPartial4 1673899749
theorem b4061 : SubtreeBound4 3 4 false p4061 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p4062 : PartialMachine 4 := unpackPartial4 1674094230
theorem b4062 : SubtreeBound4 3 4 false p4062 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p4063 : PartialMachine 4 := unpackPartial4 1674288711
theorem b4063 : SubtreeBound4 3 4 false p4063 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p4064 : PartialMachine 4 := unpackPartial4 1756165212
theorem b4064 : SubtreeBound4 4 4 false p4064 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part116
