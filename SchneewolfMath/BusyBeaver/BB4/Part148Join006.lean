import SchneewolfMath.BusyBeaver.BB4.Part148Join005
import SchneewolfMath.BusyBeaver.BB4.Part148Tree000
import SchneewolfMath.BusyBeaver.BB4.Part148Tree009
import SchneewolfMath.BusyBeaver.BB4.Part148Tree036
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part148
noncomputable def p0 : PartialMachine 4 := unpackPartial4 5499
noncomputable def d0 : SubtreeDB4 := (.node 49014711 ⟨4,3,false,p5017,b5017⟩ (.node 28594206 ⟨4,3,false,p2421,b2421⟩ (.node 16341903 ⟨4,3,false,p803,b803⟩ (.node 12257802 ⟨4,3,false,p2,b2⟩ (.node 8173701 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 20426004 ⟨4,4,false,p1572,b1572⟩ .empty .empty)) (.node 36762408 ⟨4,3,false,p3319,b3319⟩ (.node 32678307 ⟨4,3,false,p2422,b2422⟩ .empty .empty) (.node 40846509 ⟨4,4,false,p4072,b4072⟩ .empty .empty))) (.node 69435216 ⟨4,3,false,p9261,b9261⟩ (.node 57182913 ⟨4,3,false,p6731,b6731⟩ (.node 53098812 ⟨4,3,false,p5834,b5834⟩ .empty .empty) (.node 61267014 ⟨4,4,false,p7820,b7820⟩ .empty .empty)) (.node 77603418 ⟨4,3,false,p9263,b9263⟩ (.node 73519317 ⟨4,3,false,p9262,b9262⟩ .empty .empty) (.node 81687519 ⟨4,4,false,p10144,b10144⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part148
