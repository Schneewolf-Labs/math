import SchneewolfMath.BusyBeaver.BB4.Part176Join004
import SchneewolfMath.BusyBeaver.BB4.Part176Tree000
import SchneewolfMath.BusyBeaver.BB4.Part176Tree012
import SchneewolfMath.BusyBeaver.BB4.Part176Tree021
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
noncomputable def p0 : PartialMachine 4 := unpackPartial4 53099505
noncomputable def d0 : SubtreeDB4 := (.node 55433277 ⟨4,3,false,p4425,b4425⟩ (.node 54460872 ⟨4,3,false,p965,b965⟩ (.node 53877429 ⟨4,3,false,p3,b3⟩ (.node 53682948 ⟨4,3,false,p2,b2⟩ (.node 53488467 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 54071910 ⟨4,4,false,p4,b4⟩ .empty .empty)) (.node 54849834 ⟨4,3,false,p3063,b3063⟩ (.node 54655353 ⟨4,3,false,p2150,b2150⟩ .empty .empty) (.node 55044315 ⟨4,4,false,p3064,b3064⟩ .empty .empty))) (.node 56405682 ⟨4,3,false,p6525,b6525⟩ (.node 55822239 ⟨4,3,false,p5403,b5403⟩ (.node 55627758 ⟨4,3,false,p5402,b5402⟩ .empty .empty) (.node 56016720 ⟨4,4,false,p5404,b5404⟩ .empty .empty)) (.node 56794644 ⟨4,3,false,p8879,b8879⟩ (.node 56600163 ⟨4,3,false,p7950,b7950⟩ .empty .empty) (.node 56989125 ⟨4,4,false,p9696,b9696⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part176
