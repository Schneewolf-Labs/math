import SchneewolfMath.BusyBeaver.BB4.Part158Join001
import SchneewolfMath.BusyBeaver.BB4.Part158Tree000
import SchneewolfMath.BusyBeaver.BB4.Part158Tree001
import SchneewolfMath.BusyBeaver.BB4.Part158Tree002
import SchneewolfMath.BusyBeaver.BB4.Part158Tree005
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part158
noncomputable def p0 : PartialMachine 4 := unpackPartial4 70578
noncomputable def d0 : SubtreeDB4 := (.node 70830 ⟨4,2,false,p583,b583⟩ (.node 70725 ⟨4,2,false,p292,b292⟩ (.node 70641 ⟨4,2,false,p2,b2⟩ (.node 70620 ⟨4,2,false,p1,b1⟩ .empty .empty) (.node 70662 ⟨4,3,false,p3,b3⟩ .empty .empty)) (.node 70767 ⟨4,3,false,p294,b294⟩ (.node 70746 ⟨4,2,false,p293,b293⟩ .empty .empty) .empty)) (.node 70935 ⟨4,2,false,p1322,b1322⟩ (.node 70872 ⟨4,3,false,p585,b585⟩ (.node 70851 ⟨4,2,false,p584,b584⟩ .empty .empty) .empty) (.node 70977 ⟨4,3,false,p1324,b1324⟩ (.node 70956 ⟨4,2,false,p1323,b1323⟩ .empty .empty) .empty)))
theorem b0 : SubtreeBound4 5 2 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part158
