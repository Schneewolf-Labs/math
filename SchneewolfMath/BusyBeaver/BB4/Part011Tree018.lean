import SchneewolfMath.BusyBeaver.BB4.Part011DB
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part011
noncomputable def p2208 : PartialMachine 4 := unpackPartial4 22913885
theorem b2208 : SubtreeBound4 2 4 false p2208 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p2225 : PartialMachine 4 := unpackPartial4 31082087
theorem b2225 : SubtreeBound4 2 3 false p2225 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p2226 : PartialMachine 4 := unpackPartial4 35166188
theorem b2226 : SubtreeBound4 2 3 false p2226 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p2227 : PartialMachine 4 := unpackPartial4 39250289
theorem b2227 : SubtreeBound4 2 3 false p2227 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p2228 : PartialMachine 4 := unpackPartial4 43334390
theorem b2228 : SubtreeBound4 2 4 false p2228 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p2245 : PartialMachine 4 := unpackPartial4 51502592
theorem b2245 : SubtreeBound4 2 3 false p2245 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p2246 : PartialMachine 4 := unpackPartial4 55586693
theorem b2246 : SubtreeBound4 2 3 false p2246 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p2247 : PartialMachine 4 := unpackPartial4 59670794
theorem b2247 : SubtreeBound4 2 3 false p2247 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p2248 : PartialMachine 4 := unpackPartial4 63754895
theorem b2248 : SubtreeBound4 2 4 false p2248 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p2265 : PartialMachine 4 := unpackPartial4 71923097
theorem b2265 : SubtreeBound4 2 3 false p2265 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p2266 : PartialMachine 4 := unpackPartial4 76007198
theorem b2266 : SubtreeBound4 2 3 false p2266 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p2267 : PartialMachine 4 := unpackPartial4 80091299
theorem b2267 : SubtreeBound4 2 3 false p2267 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p2268 : PartialMachine 4 := unpackPartial4 84175400
theorem b2268 : SubtreeBound4 2 4 false p2268 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p2286 : PartialMachine 4 := unpackPartial4 3604670483
theorem b2286 : SubtreeBound4 2 4 false p2286 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p2303 : PartialMachine 4 := unpackPartial4 5405759024
theorem b2303 : SubtreeBound4 2 4 false p2303 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p2304 : PartialMachine 4 := unpackPartial4 7206847565
theorem b2304 : SubtreeBound4 2 4 false p2304 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part011
