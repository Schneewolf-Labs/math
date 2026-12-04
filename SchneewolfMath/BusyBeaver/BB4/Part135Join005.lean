import SchneewolfMath.BusyBeaver.BB4.Part135Join004
import SchneewolfMath.BusyBeaver.BB4.Part135Tree004
import SchneewolfMath.BusyBeaver.BB4.Part135Tree012
import SchneewolfMath.BusyBeaver.BB4.Part135Tree038
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part135
noncomputable def p0 : PartialMachine 4 := unpackPartial4 2337759
noncomputable def d0 : SubtreeDB4 := (.node 2448891 ⟨4,3,false,p4281,b4281⟩ (.node 2402586 ⟨4,3,false,p3221,b3221⟩ (.node 2374803 ⟨4,3,false,p1027,b1027⟩ (.node 2365542 ⟨4,3,false,p1026,b1026⟩ (.node 2356281 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 2384064 ⟨4,4,false,p1956,b1956⟩ .empty .empty)) (.node 2421108 ⟨4,3,false,p3223,b3223⟩ (.node 2411847 ⟨4,3,false,p3222,b3222⟩ .empty .empty) (.node 2430369 ⟨4,4,false,p3224,b3224⟩ .empty .empty))) (.node 2495196 ⟨4,3,false,p9517,b9517⟩ (.node 2467413 ⟨4,3,false,p6267,b6267⟩ (.node 2458152 ⟨4,3,false,p5418,b5418⟩ .empty .empty) (.node 2476674 ⟨4,4,false,p7548,b7548⟩ .empty .empty)) (.node 2513718 ⟨4,3,false,p9519,b9519⟩ (.node 2504457 ⟨4,3,false,p9518,b9518⟩ .empty .empty) (.node 2522979 ⟨4,4,false,p10848,b10848⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part135
