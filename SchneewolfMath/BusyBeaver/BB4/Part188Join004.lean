import SchneewolfMath.BusyBeaver.BB4.Part188Tree049
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part188
noncomputable def p12315 : PartialMachine 4 := unpackPartial4 37223477316
noncomputable def d12315 : SubtreeDB4 := (.node 37272486528 ⟨2,4,false,p12388,b12388⟩ (.node 37252066023 ⟨2,4,false,p12352,b12352⟩ (.node 37239813720 ⟨2,4,false,p12350,b12350⟩ (.node 37235729619 ⟨2,4,false,p12333,b12333⟩ (.node 37231645518 ⟨2,4,false,p12316,b12316⟩ .empty .empty) .empty) (.node 37243897821 ⟨2,4,false,p12351,b12351⟩ .empty .empty)) (.node 37260234225 ⟨2,4,false,p12386,b12386⟩ (.node 37256150124 ⟨2,4,false,p12369,b12369⟩ .empty .empty) (.node 37264318326 ⟨2,4,false,p12387,b12387⟩ .empty .empty))) (.node 37292907033 ⟨2,4,false,p12424,b12424⟩ (.node 37280654730 ⟨2,4,false,p12422,b12422⟩ (.node 37276570629 ⟨2,4,false,p12405,b12405⟩ .empty .empty) (.node 37284738831 ⟨2,4,false,p12423,b12423⟩ .empty .empty)) (.node 37301075235 ⟨2,4,false,p12458,b12458⟩ (.node 37296991134 ⟨2,4,false,p12441,b12441⟩ .empty .empty) (.node 37305159336 ⟨2,4,false,p12459,b12459⟩ .empty .empty))))
theorem b12315 : SubtreeBound4 3 4 false p12315 :=
  checkPartition4_sound d12315 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part188
