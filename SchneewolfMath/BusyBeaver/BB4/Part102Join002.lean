import SchneewolfMath.BusyBeaver.BB4.Part102Join001
import SchneewolfMath.BusyBeaver.BB4.Part102Tree000
import SchneewolfMath.BusyBeaver.BB4.Part102Tree003
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part102
noncomputable def p0 : PartialMachine 4 := unpackPartial4 84690
noncomputable def d0 : SubtreeDB4 := (.node 2418462 ⟨4,3,false,p233,b233⟩ (.node 1446057 ⟨4,3,false,p181,b181⟩ (.node 862614 ⟨4,3,false,p3,b3⟩ (.node 668133 ⟨4,3,false,p2,b2⟩ (.node 473652 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 1057095 ⟨4,4,false,p4,b4⟩ .empty .empty)) (.node 1835019 ⟨4,3,false,p183,b183⟩ (.node 1640538 ⟨4,3,false,p182,b182⟩ .empty .empty) (.node 2029500 ⟨4,4,false,p184,b184⟩ .empty .empty))) (.node 3390867 ⟨4,3,false,p893,b893⟩ (.node 2807424 ⟨4,3,false,p235,b235⟩ (.node 2612943 ⟨4,3,false,p234,b234⟩ .empty .empty) (.node 3001905 ⟨4,4,false,p236,b236⟩ .empty .empty)) (.node 3779829 ⟨4,3,false,p895,b895⟩ (.node 3585348 ⟨4,3,false,p894,b894⟩ .empty .empty) (.node 3974310 ⟨4,4,false,p896,b896⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part102
