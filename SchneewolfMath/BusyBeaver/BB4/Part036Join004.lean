import SchneewolfMath.BusyBeaver.BB4.Part036Join003
import SchneewolfMath.BusyBeaver.BB4.Part036Tree003
import SchneewolfMath.BusyBeaver.BB4.Part036Tree024
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part036
noncomputable def p0 : PartialMachine 4 := unpackPartial4 3893597
noncomputable def d0 : SubtreeDB4 := (.node 1033087049 ⟨4,4,false,p1017,b1017⟩ (.node 604256444 ⟨4,4,false,p1013,b1013⟩ (.node 346958081 ⟨4,4,false,p627,b627⟩ (.node 261191960 ⟨4,4,false,p354,b354⟩ (.node 175425839 ⟨4,4,false,p1,b1⟩ .empty .empty) .empty) (.node 432724202 ⟨4,4,false,p772,b772⟩ .empty .empty)) (.node 775788686 ⟨4,4,false,p1015,b1015⟩ (.node 690022565 ⟨4,4,false,p1014,b1014⟩ .empty .empty) (.node 861554807 ⟨4,4,false,p1016,b1016⟩ .empty .empty))) (.node 1461917654 ⟨4,4,false,p6221,b6221⟩ (.node 1204619291 ⟨4,4,false,p4107,b4107⟩ (.node 1118853170 ⟨4,4,false,p2778,b2778⟩ .empty .empty) (.node 1290385412 ⟨4,4,false,p5308,b5308⟩ .empty .empty)) (.node 1633449896 ⟨4,4,false,p6223,b6223⟩ (.node 1547683775 ⟨4,4,false,p6222,b6222⟩ .empty .empty) (.node 1719216017 ⟨4,4,false,p6224,b6224⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 4 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part036
