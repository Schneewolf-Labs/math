import SchneewolfMath.BusyBeaver.BB4.Part188Join005
import SchneewolfMath.BusyBeaver.BB4.Part188Tree011
import SchneewolfMath.BusyBeaver.BB4.Part188Tree046
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part188
noncomputable def p0 : PartialMachine 4 := unpackPartial4 980802
noncomputable def d0 : SubtreeDB4 := (.node 21614043294 ⟨4,4,false,p4025,b4025⟩ (.node 12608600589 ⟨4,4,false,p2949,b2949⟩ (.node 7205334966 ⟨4,4,false,p1699,b1699⟩ (.node 5404246425 ⟨4,4,false,p898,b898⟩ (.node 3603157884 ⟨4,4,false,p1,b1⟩ .empty .empty) .empty) (.node 9006423507 ⟨4,4,false,p2628,b2628⟩ .empty .empty)) (.node 16210777671 ⟨4,4,false,p2951,b2951⟩ (.node 14409689130 ⟨4,4,false,p2950,b2950⟩ .empty .empty) (.node 18011866212 ⟨4,4,false,p3768,b3768⟩ .empty .empty))) (.node 30619485999 ⟨4,4,false,p11677,b11677⟩ (.node 25216220376 ⟨4,4,false,p8379,b8379⟩ (.node 23415131835 ⟨4,4,false,p6138,b6138⟩ .empty .empty) (.node 27017308917 ⟨4,4,false,p10220,b10220⟩ .empty .empty)) (.node 34221663081 ⟨4,4,false,p11679,b11679⟩ (.node 32420574540 ⟨4,4,false,p11678,b11678⟩ .empty .empty) (.node 36022751622 ⟨4,4,false,p11680,b11680⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 4 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part188
