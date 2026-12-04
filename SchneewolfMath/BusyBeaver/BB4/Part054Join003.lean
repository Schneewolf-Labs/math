import SchneewolfMath.BusyBeaver.BB4.Part054Join002
import SchneewolfMath.BusyBeaver.BB4.Part054Tree000
import SchneewolfMath.BusyBeaver.BB4.Part054Tree003
import SchneewolfMath.BusyBeaver.BB4.Part054Tree006
import SchneewolfMath.BusyBeaver.BB4.Part054Tree011
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part054
noncomputable def p0 : PartialMachine 4 := unpackPartial4 1367549
noncomputable def d0 : SubtreeDB4 := (.node 1367801 ⟨4,3,false,p537,b537⟩ (.node 1367696 ⟨4,3,false,p197,b197⟩ (.node 1367633 ⟨4,3,false,p3,b3⟩ (.node 1367612 ⟨4,3,false,p2,b2⟩ (.node 1367591 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 1367654 ⟨4,4,false,p4,b4⟩ .empty .empty)) (.node 1367738 ⟨4,3,false,p199,b199⟩ (.node 1367717 ⟨4,3,false,p198,b198⟩ .empty .empty) (.node 1367759 ⟨4,4,false,p200,b200⟩ .empty .empty))) (.node 1367906 ⟨4,3,false,p1709,b1709⟩ (.node 1367843 ⟨4,3,false,p939,b939⟩ (.node 1367822 ⟨4,3,false,p938,b938⟩ .empty .empty) (.node 1367864 ⟨4,4,false,p940,b940⟩ .empty .empty)) (.node 1367948 ⟨4,3,false,p2895,b2895⟩ (.node 1367927 ⟨4,3,false,p1710,b1710⟩ .empty .empty) (.node 1367969 ⟨4,4,false,p2896,b2896⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part054
