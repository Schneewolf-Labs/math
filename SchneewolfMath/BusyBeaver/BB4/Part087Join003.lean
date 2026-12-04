import SchneewolfMath.BusyBeaver.BB4.Part087Join002
import SchneewolfMath.BusyBeaver.BB4.Part087Tree000
import SchneewolfMath.BusyBeaver.BB4.Part087Tree001
import SchneewolfMath.BusyBeaver.BB4.Part087Tree006
import SchneewolfMath.BusyBeaver.BB4.Part087Tree011
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part087
noncomputable def p0 : PartialMachine 4 := unpackPartial4 984
noncomputable def d0 : SubtreeDB4 := (.node 2334756 ⟨4,3,false,p617,b617⟩ (.node 1362351 ⟨4,3,false,p325,b325⟩ (.node 778908 ⟨4,3,false,p3,b3⟩ (.node 584427 ⟨4,3,false,p2,b2⟩ (.node 389946 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 973389 ⟨4,4,false,p4,b4⟩ .empty .empty)) (.node 1751313 ⟨4,3,false,p327,b327⟩ (.node 1556832 ⟨4,3,false,p326,b326⟩ .empty .empty) (.node 1945794 ⟨4,4,false,p328,b328⟩ .empty .empty))) (.node 3307161 ⟨4,3,false,p2589,b2589⟩ (.node 2723718 ⟨4,3,false,p1659,b1659⟩ (.node 2529237 ⟨4,3,false,p1658,b1658⟩ .empty .empty) (.node 2918199 ⟨4,4,false,p1660,b1660⟩ .empty .empty)) (.node 3696123 ⟨4,3,false,p3007,b3007⟩ (.node 3501642 ⟨4,3,false,p3006,b3006⟩ .empty .empty) (.node 3890604 ⟨4,4,false,p3008,b3008⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part087
