import SchneewolfMath.BusyBeaver.BB4.Part057Join003
import SchneewolfMath.BusyBeaver.BB4.Part057Tree000
import SchneewolfMath.BusyBeaver.BB4.Part057Tree001
import SchneewolfMath.BusyBeaver.BB4.Part057Tree006
import SchneewolfMath.BusyBeaver.BB4.Part057Tree008
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part057
noncomputable def p0 : PartialMachine 4 := unpackPartial4 1950992
noncomputable def d0 : SubtreeDB4 := (.node 21615013484 ⟨4,4,false,p937,b937⟩ (.node 12609570779 ⟨4,4,false,p453,b453⟩ (.node 7206305156 ⟨4,4,false,p3,b3⟩ (.node 5405216615 ⟨4,4,false,p2,b2⟩ (.node 3604128074 ⟨4,4,false,p1,b1⟩ .empty .empty) .empty) (.node 9007393697 ⟨4,4,false,p244,b244⟩ .empty .empty)) (.node 16211747861 ⟨4,4,false,p455,b455⟩ (.node 14410659320 ⟨4,4,false,p454,b454⟩ .empty .empty) (.node 18012836402 ⟨4,4,false,p728,b728⟩ .empty .empty))) (.node 30620456189 ⟨4,4,false,p2189,b2189⟩ (.node 25217190566 ⟨4,4,false,p1579,b1579⟩ (.node 23416102025 ⟨4,4,false,p1578,b1578⟩ .empty .empty) (.node 27018279107 ⟨4,4,false,p1580,b1580⟩ .empty .empty)) (.node 34222633271 ⟨4,4,false,p3807,b3807⟩ (.node 32421544730 ⟨4,4,false,p2190,b2190⟩ .empty .empty) (.node 36023721812 ⟨4,4,false,p4528,b4528⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 4 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part057
