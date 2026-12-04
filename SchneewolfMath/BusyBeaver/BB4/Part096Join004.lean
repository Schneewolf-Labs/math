import SchneewolfMath.BusyBeaver.BB4.Part096Join003
import SchneewolfMath.BusyBeaver.BB4.Part096Tree000
import SchneewolfMath.BusyBeaver.BB4.Part096Tree005
import SchneewolfMath.BusyBeaver.BB4.Part096Tree022
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part096
noncomputable def p0 : PartialMachine 4 := unpackPartial4 1299
noncomputable def d0 : SubtreeDB4 := (.node 2335071 ⟨4,3,false,p1897,b1897⟩ (.node 1362666 ⟨4,3,false,p1429,b1429⟩ (.node 779223 ⟨4,3,false,p403,b403⟩ (.node 584742 ⟨4,3,false,p2,b2⟩ (.node 390261 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 973704 ⟨4,4,false,p804,b804⟩ .empty .empty)) (.node 1751628 ⟨4,3,false,p1431,b1431⟩ (.node 1557147 ⟨4,3,false,p1430,b1430⟩ .empty .empty) (.node 1946109 ⟨4,4,false,p1432,b1432⟩ .empty .empty))) (.node 3307476 ⟨4,3,false,p5725,b5725⟩ (.node 2724033 ⟨4,3,false,p3627,b3627⟩ (.node 2529552 ⟨4,3,false,p2858,b2858⟩ .empty .empty) (.node 2918514 ⟨4,4,false,p4380,b4380⟩ .empty .empty)) (.node 3696438 ⟨4,3,false,p5727,b5727⟩ (.node 3501957 ⟨4,3,false,p5726,b5726⟩ .empty .empty) (.node 3890919 ⟨4,4,false,p5728,b5728⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part096
