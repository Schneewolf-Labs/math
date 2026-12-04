import SchneewolfMath.BusyBeaver.BB4.Part110Join002
import SchneewolfMath.BusyBeaver.BB4.Part110Tree000
import SchneewolfMath.BusyBeaver.BB4.Part110Tree001
import SchneewolfMath.BusyBeaver.BB4.Part110Tree005
import SchneewolfMath.BusyBeaver.BB4.Part110Tree011
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part110
noncomputable def p0 : PartialMachine 4 := unpackPartial4 12254085
noncomputable def d0 : SubtreeDB4 := (.node 14587857 ⟨4,3,false,p537,b537⟩ (.node 13615452 ⟨4,3,false,p293,b293⟩ (.node 13032009 ⟨4,3,false,p3,b3⟩ (.node 12837528 ⟨4,3,false,p2,b2⟩ (.node 12643047 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 13226490 ⟨4,4,false,p4,b4⟩ .empty .empty)) (.node 14004414 ⟨4,3,false,p295,b295⟩ (.node 13809933 ⟨4,3,false,p294,b294⟩ .empty .empty) (.node 14198895 ⟨4,4,false,p296,b296⟩ .empty .empty))) (.node 15560262 ⟨4,3,false,p2301,b2301⟩ (.node 14976819 ⟨4,3,false,p1371,b1371⟩ (.node 14782338 ⟨4,3,false,p1370,b1370⟩ .empty .empty) (.node 15171300 ⟨4,4,false,p1372,b1372⟩ .empty .empty)) (.node 15949224 ⟨4,3,false,p2847,b2847⟩ (.node 15754743 ⟨4,3,false,p2846,b2846⟩ .empty .empty) (.node 16143705 ⟨4,4,false,p2848,b2848⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part110
