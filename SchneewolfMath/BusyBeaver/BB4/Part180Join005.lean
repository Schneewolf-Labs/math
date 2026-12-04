import SchneewolfMath.BusyBeaver.BB4.Part180Join004
import SchneewolfMath.BusyBeaver.BB4.Part180Tree006
import SchneewolfMath.BusyBeaver.BB4.Part180Tree011
import SchneewolfMath.BusyBeaver.BB4.Part180Tree028
import SchneewolfMath.BusyBeaver.BB4.Part180Tree034
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part180
noncomputable def p0 : PartialMachine 4 := unpackPartial4 73520010
noncomputable def d0 : SubtreeDB4 := (.node 73631142 ⟨4,3,false,p5577,b5577⟩ (.node 73584837 ⟨4,3,false,p2997,b2997⟩ (.node 73557054 ⟨4,3,false,p1699,b1699⟩ (.node 73547793 ⟨4,3,false,p1106,b1106⟩ (.node 73538532 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 73566315 ⟨4,4,false,p1700,b1700⟩ .empty .empty)) (.node 73603359 ⟨4,3,false,p4039,b4039⟩ (.node 73594098 ⟨4,3,false,p2998,b2998⟩ .empty .empty) (.node 73612620 ⟨4,4,false,p4520,b4520⟩ .empty .empty))) (.node 73677447 ⟨4,3,false,p8557,b8557⟩ (.node 73649664 ⟨4,3,false,p7163,b7163⟩ (.node 73640403 ⟨4,3,false,p6570,b6570⟩ .empty .empty) (.node 73658925 ⟨4,4,false,p7164,b7164⟩ .empty .empty)) (.node 73695969 ⟨4,3,false,p8559,b8559⟩ (.node 73686708 ⟨4,3,false,p8558,b8558⟩ .empty .empty) (.node 73705230 ⟨4,4,false,p9232,b9232⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part180
