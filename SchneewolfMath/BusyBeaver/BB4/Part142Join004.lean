import SchneewolfMath.BusyBeaver.BB4.Part142Join003
import SchneewolfMath.BusyBeaver.BB4.Part142Tree007
import SchneewolfMath.BusyBeaver.BB4.Part142Tree033
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part142
noncomputable def p0 : PartialMachine 4 := unpackPartial4 3893607
noncomputable def d0 : SubtreeDB4 := (.node 1033087059 ⟨4,4,false,p1897,b1897⟩ (.node 604256454 ⟨4,4,false,p1893,b1893⟩ (.node 346958091 ⟨4,4,false,p1187,b1187⟩ (.node 261191970 ⟨4,4,false,p578,b578⟩ (.node 175425849 ⟨4,4,false,p1,b1⟩ .empty .empty) .empty) (.node 432724212 ⟨4,4,false,p1444,b1444⟩ .empty .empty)) (.node 775788696 ⟨4,4,false,p1895,b1895⟩ (.node 690022575 ⟨4,4,false,p1894,b1894⟩ .empty .empty) (.node 861554817 ⟨4,4,false,p1896,b1896⟩ .empty .empty))) (.node 1461917664 ⟨4,4,false,p8349,b8349⟩ (.node 1204619301 ⟨4,4,false,p5835,b5835⟩ (.node 1118853180 ⟨4,4,false,p4042,b4042⟩ .empty .empty) (.node 1290385422 ⟨4,4,false,p7084,b7084⟩ .empty .empty)) (.node 1633449906 ⟨4,4,false,p8351,b8351⟩ (.node 1547683785 ⟨4,4,false,p8350,b8350⟩ .empty .empty) (.node 1719216027 ⟨4,4,false,p8352,b8352⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 4 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part142
