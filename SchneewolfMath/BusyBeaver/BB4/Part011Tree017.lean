import SchneewolfMath.BusyBeaver.BB4.Part011DB
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part011
noncomputable def p2082 : PartialMachine 4 := unpackPartial4 1031686748
theorem b2082 : SubtreeBound4 2 4 false p2082 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p2099 : PartialMachine 4 := unpackPartial4 1117452869
theorem b2099 : SubtreeBound4 2 4 false p2099 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p2116 : PartialMachine 4 := unpackPartial4 1203218990
theorem b2116 : SubtreeBound4 2 4 false p2116 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p2133 : PartialMachine 4 := unpackPartial4 1288985111
theorem b2133 : SubtreeBound4 2 4 false p2133 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p2134 : PartialMachine 4 := unpackPartial4 1460517353
theorem b2134 : SubtreeBound4 2 4 false p2134 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p2151 : PartialMachine 4 := unpackPartial4 1546283474
theorem b2151 : SubtreeBound4 2 4 false p2151 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p2168 : PartialMachine 4 := unpackPartial4 1632049595
theorem b2168 : SubtreeBound4 2 4 false p2168 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p2185 : PartialMachine 4 := unpackPartial4 1717815716
theorem b2185 : SubtreeBound4 2 4 false p2185 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p2202 : PartialMachine 4 := unpackPartial4 2493338
theorem b2202 : SubtreeBound4 3 3 false p2202 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p2203 : PartialMachine 4 := unpackPartial4 2493359
theorem b2203 : SubtreeBound4 3 3 false p2203 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p2205 : PartialMachine 4 := unpackPartial4 10661582
theorem b2205 : SubtreeBound4 2 3 false p2205 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p2206 : PartialMachine 4 := unpackPartial4 14745683
theorem b2206 : SubtreeBound4 2 3 false p2206 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p2207 : PartialMachine 4 := unpackPartial4 18829784
theorem b2207 : SubtreeBound4 2 3 false p2207 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part011
