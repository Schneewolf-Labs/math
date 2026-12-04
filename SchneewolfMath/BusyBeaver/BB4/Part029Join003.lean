import SchneewolfMath.BusyBeaver.BB4.Part029Join002
import SchneewolfMath.BusyBeaver.BB4.Part029Tree000
import SchneewolfMath.BusyBeaver.BB4.Part029Tree002
import SchneewolfMath.BusyBeaver.BB4.Part029Tree003
import SchneewolfMath.BusyBeaver.BB4.Part029Tree006
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part029
noncomputable def p0 : PartialMachine 4 := unpackPartial4 2337749
noncomputable def d0 : SubtreeDB4 := (.node 2448881 ⟨4,3,false,p537,b537⟩ (.node 2402576 ⟨4,3,false,p197,b197⟩ (.node 2374793 ⟨4,3,false,p3,b3⟩ (.node 2365532 ⟨4,3,false,p2,b2⟩ (.node 2356271 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 2384054 ⟨4,4,false,p4,b4⟩ .empty .empty)) (.node 2421098 ⟨4,3,false,p199,b199⟩ (.node 2411837 ⟨4,3,false,p198,b198⟩ .empty .empty) (.node 2430359 ⟨4,4,false,p200,b200⟩ .empty .empty))) (.node 2495186 ⟨4,3,false,p1709,b1709⟩ (.node 2467403 ⟨4,3,false,p939,b939⟩ (.node 2458142 ⟨4,3,false,p538,b538⟩ .empty .empty) (.node 2476664 ⟨4,4,false,p940,b940⟩ .empty .empty)) (.node 2513708 ⟨4,3,false,p1711,b1711⟩ (.node 2504447 ⟨4,3,false,p1710,b1710⟩ .empty .empty) (.node 2522969 ⟨4,4,false,p2896,b2896⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part029
