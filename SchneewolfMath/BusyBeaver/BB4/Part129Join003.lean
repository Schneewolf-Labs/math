import SchneewolfMath.BusyBeaver.BB4.Part129Join002
import SchneewolfMath.BusyBeaver.BB4.Part129Tree000
import SchneewolfMath.BusyBeaver.BB4.Part129Tree005
import SchneewolfMath.BusyBeaver.BB4.Part129Tree009
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part129
noncomputable def p0 : PartialMachine 4 := unpackPartial4 781911
noncomputable def d0 : SubtreeDB4 := (.node 49791123 ⟨4,3,false,p377,b377⟩ (.node 29370618 ⟨4,3,false,p229,b229⟩ (.node 17118315 ⟨4,3,false,p3,b3⟩ (.node 13034214 ⟨4,3,false,p2,b2⟩ (.node 8950113 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 21202416 ⟨4,4,false,p4,b4⟩ .empty .empty)) (.node 37538820 ⟨4,3,false,p231,b231⟩ (.node 33454719 ⟨4,3,false,p230,b230⟩ .empty .empty) (.node 41622921 ⟨4,4,false,p232,b232⟩ .empty .empty))) (.node 70211628 ⟨4,3,false,p2301,b2301⟩ (.node 57959325 ⟨4,3,false,p1339,b1339⟩ (.node 53875224 ⟨4,3,false,p1338,b1338⟩ .empty .empty) (.node 62043426 ⟨4,4,false,p1340,b1340⟩ .empty .empty)) (.node 78379830 ⟨4,3,false,p2303,b2303⟩ (.node 74295729 ⟨4,3,false,p2302,b2302⟩ .empty .empty) (.node 82463931 ⟨4,4,false,p2304,b2304⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part129
