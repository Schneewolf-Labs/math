import SchneewolfMath.BusyBeaver.BB4.Part077Join004
import SchneewolfMath.BusyBeaver.BB4.Part077Tree003
import SchneewolfMath.BusyBeaver.BB4.Part077Tree013
import SchneewolfMath.BusyBeaver.BB4.Part077Tree019
import SchneewolfMath.BusyBeaver.BB4.Part077Tree036
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part077
noncomputable def p0 : PartialMachine 4 := unpackPartial4 2536640
noncomputable def d0 : SubtreeDB4 := (.node 2647772 ⟨4,3,false,p4921,b4921⟩ (.node 2601467 ⟨4,3,false,p2709,b2709⟩ (.node 2573684 ⟨4,3,false,p835,b835⟩ (.node 2564423 ⟨4,3,false,p834,b834⟩ (.node 2555162 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 2582945 ⟨4,4,false,p1540,b1540⟩ .empty .empty)) (.node 2619989 ⟨4,3,false,p3479,b3479⟩ (.node 2610728 ⟨4,3,false,p3478,b3478⟩ .empty .empty) (.node 2629250 ⟨4,4,false,p3992,b3992⟩ .empty .empty))) (.node 2694077 ⟨4,3,false,p8429,b8429⟩ (.node 2666294 ⟨4,3,false,p5739,b5739⟩ (.node 2657033 ⟨4,3,false,p4922,b4922⟩ .empty .empty) (.node 2675555 ⟨4,4,false,p6668,b6668⟩ .empty .empty)) (.node 2712599 ⟨4,3,false,p9231,b9231⟩ (.node 2703338 ⟨4,3,false,p9230,b9230⟩ .empty .empty) (.node 2721860 ⟨4,4,false,p9776,b9776⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part077
