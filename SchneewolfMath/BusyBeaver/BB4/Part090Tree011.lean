import SchneewolfMath.BusyBeaver.BB4.Part090DB
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part090
noncomputable def p2794 : PartialMachine 4 := unpackPartial4 33709976262
theorem b2794 : SubtreeBound4 2 4 false p2794 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p2811 : PartialMachine 4 := unpackPartial4 35511064803
theorem b2811 : SubtreeBound4 2 4 false p2811 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p2828 : PartialMachine 4 := unpackPartial4 37312153344
theorem b2828 : SubtreeBound4 2 4 false p2828 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p2829 : PartialMachine 4 := unpackPartial4 1461914766
theorem b2829 : SubtreeBound4 3 4 false p2829 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p2830 : PartialMachine 4 := unpackPartial4 1547680887
theorem b2830 : SubtreeBound4 3 4 false p2830 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p2831 : PartialMachine 4 := unpackPartial4 1633447008
theorem b2831 : SubtreeBound4 3 4 false p2831 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p2832 : PartialMachine 4 := unpackPartial4 1719213129
theorem b2832 : SubtreeBound4 3 4 false p2832 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part090
