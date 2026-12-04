import SchneewolfMath.BusyBeaver.BB4.Part160Join003
import SchneewolfMath.BusyBeaver.BB4.Part160Tree000
import SchneewolfMath.BusyBeaver.BB4.Part160Tree002
import SchneewolfMath.BusyBeaver.BB4.Part160Tree006
import SchneewolfMath.BusyBeaver.BB4.Part160Tree013
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part160
noncomputable def p0 : PartialMachine 4 := unpackPartial4 89100
noncomputable def d0 : SubtreeDB4 := (.node 49098312 ⟨4,3,false,p1241,b1241⟩ (.node 28677807 ⟨4,3,false,p613,b613⟩ (.node 16425504 ⟨4,3,false,p3,b3⟩ (.node 12341403 ⟨4,3,false,p2,b2⟩ (.node 8257302 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 20509605 ⟨4,4,false,p292,b292⟩ .empty .empty)) (.node 36846009 ⟨4,3,false,p615,b615⟩ (.node 32761908 ⟨4,3,false,p614,b614⟩ .empty .empty) (.node 40930110 ⟨4,4,false,p872,b872⟩ .empty .empty))) (.node 69518817 ⟨4,3,false,p3485,b3485⟩ (.node 57266514 ⟨4,3,false,p1771,b1771⟩ (.node 53182413 ⟨4,3,false,p1770,b1770⟩ .empty .empty) (.node 61350615 ⟨4,4,false,p2556,b2556⟩ .empty .empty)) (.node 77687019 ⟨4,3,false,p3487,b3487⟩ (.node 73602918 ⟨4,3,false,p3486,b3486⟩ .empty .empty) (.node 81771120 ⟨4,4,false,p4144,b4144⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part160
