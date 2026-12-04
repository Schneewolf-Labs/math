import SchneewolfMath.BusyBeaver.BB4.Part070Join002
import SchneewolfMath.BusyBeaver.BB4.Part070Tree000
import SchneewolfMath.BusyBeaver.BB4.Part070Tree005
import SchneewolfMath.BusyBeaver.BB4.Part070Tree009
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part070
noncomputable def p0 : PartialMachine 4 := unpackPartial4 786311
noncomputable def d0 : SubtreeDB4 := (.node 49795523 ⟨4,3,false,p265,b265⟩ (.node 29375018 ⟨4,3,false,p213,b213⟩ (.node 17122715 ⟨4,3,false,p3,b3⟩ (.node 13038614 ⟨4,3,false,p2,b2⟩ (.node 8954513 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 21206816 ⟨4,4,false,p4,b4⟩ .empty .empty)) (.node 37543220 ⟨4,3,false,p215,b215⟩ (.node 33459119 ⟨4,3,false,p214,b214⟩ .empty .empty) (.node 41627321 ⟨4,4,false,p216,b216⟩ .empty .empty))) (.node 70216028 ⟨4,3,false,p2429,b2429⟩ (.node 57963725 ⟨4,3,false,p1403,b1403⟩ (.node 53879624 ⟨4,3,false,p826,b826⟩ .empty .empty) (.node 62047826 ⟨4,4,false,p1404,b1404⟩ .empty .empty)) (.node 78384230 ⟨4,3,false,p2431,b2431⟩ (.node 74300129 ⟨4,3,false,p2430,b2430⟩ .empty .empty) (.node 82468331 ⟨4,4,false,p2432,b2432⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part070
