import SchneewolfMath.BusyBeaver.BB4.Part006Join001
import SchneewolfMath.BusyBeaver.BB4.Part006Tree000
import SchneewolfMath.BusyBeaver.BB4.Part006Tree001
import SchneewolfMath.BusyBeaver.BB4.Part006Tree005
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part006
noncomputable def p0 : PartialMachine 4 := unpackPartial4 974177
noncomputable def d0 : SubtreeDB4 := (.node 1030167629 ⟨4,4,false,p9,b9⟩ (.node 601337024 ⟨4,4,false,p5,b5⟩ (.node 344038661 ⟨4,4,false,p3,b3⟩ (.node 258272540 ⟨4,4,false,p2,b2⟩ (.node 172506419 ⟨4,4,false,p1,b1⟩ .empty .empty) .empty) (.node 429804782 ⟨4,4,false,p4,b4⟩ .empty .empty)) (.node 772869266 ⟨4,4,false,p7,b7⟩ (.node 687103145 ⟨4,4,false,p6,b6⟩ .empty .empty) (.node 858635387 ⟨4,4,false,p8,b8⟩ .empty .empty))) (.node 1458998234 ⟨4,4,false,p365,b365⟩ (.node 1201699871 ⟨4,4,false,p363,b363⟩ (.node 1115933750 ⟨4,4,false,p362,b362⟩ .empty .empty) (.node 1287465992 ⟨4,4,false,p364,b364⟩ .empty .empty)) (.node 1630530476 ⟨4,4,false,p1183,b1183⟩ (.node 1544764355 ⟨4,4,false,p782,b782⟩ .empty .empty) (.node 1716296597 ⟨4,4,false,p1424,b1424⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 4 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part006
