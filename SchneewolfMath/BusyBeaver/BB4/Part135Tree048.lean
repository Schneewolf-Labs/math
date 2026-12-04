import SchneewolfMath.BusyBeaver.BB4.Part135DB
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part135
noncomputable def p12008 : PartialMachine 4 := unpackPartial4 1632079530
theorem b12008 : SubtreeBound4 2 4 false p12008 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p12025 : PartialMachine 4 := unpackPartial4 1632079551
theorem b12025 : SubtreeBound4 2 4 false p12025 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p12042 : PartialMachine 4 := unpackPartial4 1632079572
theorem b12042 : SubtreeBound4 2 4 false p12042 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p12059 : PartialMachine 4 := unpackPartial4 1632079593
theorem b12059 : SubtreeBound4 2 4 false p12059 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p12076 : PartialMachine 4 := unpackPartial4 1632079635
theorem b12076 : SubtreeBound4 2 4 false p12076 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p12077 : PartialMachine 4 := unpackPartial4 1632079656
theorem b12077 : SubtreeBound4 2 4 false p12077 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p12078 : PartialMachine 4 := unpackPartial4 1632079677
theorem b12078 : SubtreeBound4 2 4 false p12078 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p12095 : PartialMachine 4 := unpackPartial4 1632079698
theorem b12095 : SubtreeBound4 2 4 false p12095 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
noncomputable def p12112 : PartialMachine 4 := unpackPartial4 1717845399
theorem b12112 : SubtreeBound4 3 4 false p12112 :=
  checkLiveTree4_sound db _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part135
