import SchneewolfMath.BusyBeaver.BB4.Part048DB
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part048
noncomputable def p9834 : PartialMachine 4 := unpackPartial4 1547861372
theorem b9834 : SubtreeBound4 2 4 false p9834 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p9851 : PartialMachine 4 := unpackPartial4 1547861414
theorem b9851 : SubtreeBound4 2 4 false p9851 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p9852 : PartialMachine 4 := unpackPartial4 1547861435
theorem b9852 : SubtreeBound4 2 4 false p9852 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p9853 : PartialMachine 4 := unpackPartial4 1547861456
theorem b9853 : SubtreeBound4 2 4 false p9853 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p9870 : PartialMachine 4 := unpackPartial4 1547861477
theorem b9870 : SubtreeBound4 2 4 false p9870 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p9887 : PartialMachine 4 := unpackPartial4 1633627178
theorem b9887 : SubtreeBound4 3 4 false p9887 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p9888 : PartialMachine 4 := unpackPartial4 1719393299
theorem b9888 : SubtreeBound4 3 4 false p9888 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part048
