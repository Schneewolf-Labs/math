import SchneewolfMath.BusyBeaver.BB4.Part178Join006
import SchneewolfMath.BusyBeaver.BB4.Part178Tree000
import SchneewolfMath.BusyBeaver.BB4.Part178Tree008
import SchneewolfMath.BusyBeaver.BB4.Part178Tree023
import SchneewolfMath.BusyBeaver.BB4.Part178Tree047
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part178
noncomputable def p0 : PartialMachine 4 := unpackPartial4 61267707
noncomputable def d0 : SubtreeDB4 := (.node 1090461159 ⟨4,4,false,p7273,b7273⟩ (.node 661630554 ⟨4,4,false,p2133,b2133⟩ (.node 404332191 ⟨4,4,false,p1123,b1123⟩ (.node 318566070 ⟨4,4,false,p2,b2⟩ (.node 232799949 ⟨4,4,false,p1,b1⟩ .empty .empty) .empty) (.node 490098312 ⟨4,4,false,p2132,b2132⟩ .empty .empty)) (.node 833162796 ⟨4,4,false,p5991,b5991⟩ (.node 747396675 ⟨4,4,false,p3942,b3942⟩ .empty .empty) (.node 918928917 ⟨4,4,false,p5992,b5992⟩ .empty .empty))) (.node 1519291764 ⟨4,4,false,p11853,b11853⟩ (.node 1261993401 ⟨4,4,false,p10683,b10683⟩ (.node 1176227280 ⟨4,4,false,p9434,b9434⟩ .empty .empty) (.node 1347759522 ⟨4,4,false,p11852,b11852⟩ .empty .empty)) (.node 1690824006 ⟨4,4,false,p15951,b15951⟩ (.node 1605057885 ⟨4,4,false,p14030,b14030⟩ .empty .empty) (.node 1776590127 ⟨4,4,false,p17616,b17616⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 4 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part178
