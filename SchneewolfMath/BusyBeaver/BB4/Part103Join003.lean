import SchneewolfMath.BusyBeaver.BB4.Part103Join002
import SchneewolfMath.BusyBeaver.BB4.Part103Tree000
import SchneewolfMath.BusyBeaver.BB4.Part103Tree002
import SchneewolfMath.BusyBeaver.BB4.Part103Tree005
import SchneewolfMath.BusyBeaver.BB4.Part103Tree009
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part103
noncomputable def p0 : PartialMachine 4 := unpackPartial4 112473
noncomputable def d0 : SubtreeDB4 := (.node 112725 ⟨4,2,false,p1495,b1495⟩ (.node 112620 ⟨4,2,false,p740,b740⟩ (.node 112536 ⟨4,2,false,p2,b2⟩ (.node 112515 ⟨4,2,false,p1,b1⟩ .empty .empty) (.node 112557 ⟨4,3,false,p3,b3⟩ .empty .empty)) (.node 112662 ⟨4,3,false,p742,b742⟩ (.node 112641 ⟨4,2,false,p741,b741⟩ .empty .empty) .empty)) (.node 112830 ⟨4,2,false,p2282,b2282⟩ (.node 112767 ⟨4,3,false,p1497,b1497⟩ (.node 112746 ⟨4,2,false,p1496,b1496⟩ .empty .empty) .empty) (.node 112872 ⟨4,3,false,p2284,b2284⟩ (.node 112851 ⟨4,2,false,p2283,b2283⟩ .empty .empty) .empty)))
theorem b0 : SubtreeBound4 5 2 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part103
