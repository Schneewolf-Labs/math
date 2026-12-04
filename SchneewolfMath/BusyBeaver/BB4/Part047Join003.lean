import SchneewolfMath.BusyBeaver.BB4.Part047Join002
import SchneewolfMath.BusyBeaver.BB4.Part047Tree000
import SchneewolfMath.BusyBeaver.BB4.Part047Tree003
import SchneewolfMath.BusyBeaver.BB4.Part047Tree006
import SchneewolfMath.BusyBeaver.BB4.Part047Tree012
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part047
noncomputable def p0 : PartialMachine 4 := unpackPartial4 171998
noncomputable def d0 : SubtreeDB4 := (.node 172250 ⟨4,2,false,p1735,b1735⟩ (.node 172145 ⟨4,2,false,p980,b980⟩ (.node 172061 ⟨4,2,false,p2,b2⟩ (.node 172040 ⟨4,2,false,p1,b1⟩ .empty .empty) (.node 172082 ⟨4,3,false,p3,b3⟩ .empty .empty)) (.node 172187 ⟨4,3,false,p982,b982⟩ (.node 172166 ⟨4,2,false,p981,b981⟩ .empty .empty) .empty)) (.node 172355 ⟨4,2,false,p3098,b3098⟩ (.node 172292 ⟨4,3,false,p1737,b1737⟩ (.node 172271 ⟨4,2,false,p1736,b1736⟩ .empty .empty) .empty) (.node 172397 ⟨4,3,false,p3100,b3100⟩ (.node 172376 ⟨4,2,false,p3099,b3099⟩ .empty .empty) .empty)))
theorem b0 : SubtreeBound4 5 2 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part047
