import SchneewolfMath.BusyBeaver.BB4.Part108DB
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part108
noncomputable def p6283 : PartialMachine 4 := unpackPartial4 35511241014
theorem b6283 : SubtreeBound4 2 4 false p6283 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p6300 : PartialMachine 4 := unpackPartial4 37312329555
theorem b6300 : SubtreeBound4 2 4 false p6300 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p6301 : PartialMachine 4 := unpackPartial4 1462090977
theorem b6301 : SubtreeBound4 3 4 false p6301 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p6302 : PartialMachine 4 := unpackPartial4 1547857098
theorem b6302 : SubtreeBound4 3 4 false p6302 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p6303 : PartialMachine 4 := unpackPartial4 1633623219
theorem b6303 : SubtreeBound4 3 4 false p6303 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p6304 : PartialMachine 4 := unpackPartial4 1719389340
theorem b6304 : SubtreeBound4 3 4 false p6304 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part108
