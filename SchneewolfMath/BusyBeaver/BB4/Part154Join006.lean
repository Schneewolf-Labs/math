import SchneewolfMath.BusyBeaver.BB4.Part154Join005
import SchneewolfMath.BusyBeaver.BB4.Part154Tree016
import SchneewolfMath.BusyBeaver.BB4.Part154Tree029
import SchneewolfMath.BusyBeaver.BB4.Part154Tree045
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part154
noncomputable def p0 : PartialMachine 4 := unpackPartial4 5709
noncomputable def d0 : SubtreeDB4 := (.node 49014921 ⟨4,3,false,p7353,b7353⟩ (.node 28594416 ⟨4,3,false,p4293,b4293⟩ (.node 16342113 ⟨4,3,false,p1763,b1763⟩ (.node 12258012 ⟨4,3,false,p866,b866⟩ (.node 8173911 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 20426214 ⟨4,4,false,p2548,b2548⟩ .empty .empty)) (.node 36762618 ⟨4,3,false,p5287,b5287⟩ (.node 32678517 ⟨4,3,false,p4294,b4294⟩ .empty .empty) (.node 40846719 ⟨4,4,false,p6104,b6104⟩ .empty .empty))) (.node 69435426 ⟨4,3,false,p11549,b11549⟩ (.node 57183123 ⟨4,3,false,p8427,b8427⟩ (.node 53099022 ⟨4,3,false,p7354,b7354⟩ .empty .empty) (.node 61267224 ⟨4,4,false,p9564,b9564⟩ .empty .empty)) (.node 77603628 ⟨4,3,false,p11551,b11551⟩ (.node 73519527 ⟨4,3,false,p11550,b11550⟩ .empty .empty) (.node 81687729 ⟨4,4,false,p12320,b12320⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part154
