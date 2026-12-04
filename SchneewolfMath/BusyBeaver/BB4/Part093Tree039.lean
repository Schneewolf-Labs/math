import SchneewolfMath.BusyBeaver.BB4.Part093DB
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part093
noncomputable def p9801 : PartialMachine 4 := unpackPartial4 37054855086
theorem b9801 : SubtreeBound4 2 4 false p9801 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p9818 : PartialMachine 4 := unpackPartial4 37140621207
theorem b9818 : SubtreeBound4 2 4 false p9818 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p9835 : PartialMachine 4 := unpackPartial4 37226387328
theorem b9835 : SubtreeBound4 2 4 false p9835 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p9852 : PartialMachine 4 := unpackPartial4 37312153449
theorem b9852 : SubtreeBound4 2 4 false p9852 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p9853 : PartialMachine 4 := unpackPartial4 37483685691
theorem b9853 : SubtreeBound4 2 4 false p9853 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p9870 : PartialMachine 4 := unpackPartial4 37569451812
theorem b9870 : SubtreeBound4 2 4 false p9870 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p9887 : PartialMachine 4 := unpackPartial4 37655217933
theorem b9887 : SubtreeBound4 2 4 false p9887 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p9888 : PartialMachine 4 := unpackPartial4 37740984054
theorem b9888 : SubtreeBound4 2 4 false p9888 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part093
