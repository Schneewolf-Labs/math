import SchneewolfMath.BusyBeaver.BB4.Part195DB
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part195
noncomputable def p10569 : PartialMachine 4 := unpackPartial4 37135377423
theorem b10569 : SubtreeBound4 2 4 false p10569 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p10586 : PartialMachine 4 := unpackPartial4 37221143544
theorem b10586 : SubtreeBound4 2 4 false p10586 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p10603 : PartialMachine 4 := unpackPartial4 37306909665
theorem b10603 : SubtreeBound4 2 4 false p10603 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p10604 : PartialMachine 4 := unpackPartial4 37392675786
theorem b10604 : SubtreeBound4 2 4 false p10604 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p10605 : PartialMachine 4 := unpackPartial4 37564208028
theorem b10605 : SubtreeBound4 2 4 false p10605 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p10606 : PartialMachine 4 := unpackPartial4 37649974149
theorem b10606 : SubtreeBound4 2 4 false p10606 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p10607 : PartialMachine 4 := unpackPartial4 37735740270
theorem b10607 : SubtreeBound4 2 4 false p10607 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p10608 : PartialMachine 4 := unpackPartial4 37821506391
theorem b10608 : SubtreeBound4 2 4 false p10608 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part195
