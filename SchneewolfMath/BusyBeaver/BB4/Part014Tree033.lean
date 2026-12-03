import SchneewolfMath.BusyBeaver.BB4.Part014DB
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part014
noncomputable def p8280 : PartialMachine 4 := unpackPartial4 35987932898
theorem b8280 : SubtreeBound4 2 4 false p8280 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p8297 : PartialMachine 4 := unpackPartial4 35992016999
theorem b8297 : SubtreeBound4 2 4 false p8297 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p8314 : PartialMachine 4 := unpackPartial4 35996101100
theorem b8314 : SubtreeBound4 2 4 false p8314 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p8315 : PartialMachine 4 := unpackPartial4 36000185201
theorem b8315 : SubtreeBound4 2 4 false p8315 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p8316 : PartialMachine 4 := unpackPartial4 36008353403
theorem b8316 : SubtreeBound4 2 4 false p8316 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p8317 : PartialMachine 4 := unpackPartial4 36012437504
theorem b8317 : SubtreeBound4 2 4 false p8317 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p8318 : PartialMachine 4 := unpackPartial4 36016521605
theorem b8318 : SubtreeBound4 2 4 false p8318 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p8319 : PartialMachine 4 := unpackPartial4 36020605706
theorem b8319 : SubtreeBound4 2 4 false p8319 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p8320 : PartialMachine 4 := unpackPartial4 37740012227
theorem b8320 : SubtreeBound4 3 4 false p8320 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part014
