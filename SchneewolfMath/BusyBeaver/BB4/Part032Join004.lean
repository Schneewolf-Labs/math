import SchneewolfMath.BusyBeaver.BB4.Part032Join003
import SchneewolfMath.BusyBeaver.BB4.Part032Tree001
import SchneewolfMath.BusyBeaver.BB4.Part032Tree013
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part032
noncomputable def p0 : PartialMachine 4 := unpackPartial4 2921192
noncomputable def d0 : SubtreeDB4 := (.node 1032114644 ⟨4,4,false,p1337,b1337⟩ (.node 603284039 ⟨4,4,false,p421,b421⟩ (.node 345985676 ⟨4,4,false,p419,b419⟩ (.node 260219555 ⟨4,4,false,p418,b418⟩ (.node 174453434 ⟨4,4,false,p1,b1⟩ .empty .empty) .empty) (.node 431751797 ⟨4,4,false,p420,b420⟩ .empty .empty)) (.node 774816281 ⟨4,4,false,p967,b967⟩ (.node 689050160 ⟨4,4,false,p726,b726⟩ .empty .empty) (.node 860582402 ⟨4,4,false,p1144,b1144⟩ .empty .empty))) (.node 1460945249 ⟨4,4,false,p3325,b3325⟩ (.node 1203646886 ⟨4,4,false,p3323,b3323⟩ (.node 1117880765 ⟨4,4,false,p2378,b2378⟩ .empty .empty) (.node 1289413007 ⟨4,4,false,p3324,b3324⟩ .empty .empty)) (.node 1632477491 ⟨4,4,false,p5087,b5087⟩ (.node 1546711370 ⟨4,4,false,p4222,b4222⟩ .empty .empty) (.node 1718243612 ⟨4,4,false,p6048,b6048⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 4 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part032
