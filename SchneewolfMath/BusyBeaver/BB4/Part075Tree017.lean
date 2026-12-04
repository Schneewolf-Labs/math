import SchneewolfMath.BusyBeaver.BB4.Part075DB
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part075
noncomputable def p4280 : PartialMachine 4 := unpackPartial4 35578557008
theorem b4280 : SubtreeBound4 2 4 false p4280 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p4297 : PartialMachine 4 := unpackPartial4 35582641109
theorem b4297 : SubtreeBound4 2 4 false p4297 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p4314 : PartialMachine 4 := unpackPartial4 35586725210
theorem b4314 : SubtreeBound4 2 4 false p4314 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p4315 : PartialMachine 4 := unpackPartial4 35590809311
theorem b4315 : SubtreeBound4 2 4 false p4315 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p4316 : PartialMachine 4 := unpackPartial4 37310215832
theorem b4316 : SubtreeBound4 3 4 false p4316 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p4317 : PartialMachine 4 := unpackPartial4 1459977254
theorem b4317 : SubtreeBound4 4 4 false p4317 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p4318 : PartialMachine 4 := unpackPartial4 1545743375
theorem b4318 : SubtreeBound4 4 4 false p4318 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p4319 : PartialMachine 4 := unpackPartial4 1631509496
theorem b4319 : SubtreeBound4 4 4 false p4319 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p4320 : PartialMachine 4 := unpackPartial4 1717275617
theorem b4320 : SubtreeBound4 4 4 false p4320 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part075
