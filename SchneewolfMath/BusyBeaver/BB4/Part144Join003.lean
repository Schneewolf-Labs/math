import SchneewolfMath.BusyBeaver.BB4.Part144Join002
import SchneewolfMath.BusyBeaver.BB4.Part144Tree000
import SchneewolfMath.BusyBeaver.BB4.Part144Tree003
import SchneewolfMath.BusyBeaver.BB4.Part144Tree008
import SchneewolfMath.BusyBeaver.BB4.Part144Tree012
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part144
noncomputable def p0 : PartialMachine 4 := unpackPartial4 5373
noncomputable def d0 : SubtreeDB4 := (.node 116505 ⟨4,2,false,p2167,b2167⟩ (.node 70200 ⟨4,2,false,p1012,b1012⟩ (.node 33156 ⟨4,2,false,p2,b2⟩ (.node 23895 ⟨4,2,false,p1,b1⟩ .empty .empty) (.node 42417 ⟨4,3,false,p3,b3⟩ .empty .empty)) (.node 88722 ⟨4,3,false,p1014,b1014⟩ (.node 79461 ⟨4,2,false,p1013,b1013⟩ .empty .empty) .empty)) (.node 162810 ⟨4,2,false,p3290,b3290⟩ (.node 135027 ⟨4,3,false,p2169,b2169⟩ (.node 125766 ⟨4,2,false,p2168,b2168⟩ .empty .empty) .empty) (.node 181332 ⟨4,3,false,p3292,b3292⟩ (.node 172071 ⟨4,2,false,p3291,b3291⟩ .empty .empty) .empty)))
theorem b0 : SubtreeBound4 5 2 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part144
