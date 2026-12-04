import SchneewolfMath.BusyBeaver.BB4.Part174Join005
import SchneewolfMath.BusyBeaver.BB4.Part174Tree000
import SchneewolfMath.BusyBeaver.BB4.Part174Tree008
import SchneewolfMath.BusyBeaver.BB4.Part174Tree036
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part174
noncomputable def p0 : PartialMachine 4 := unpackPartial4 40847202
noncomputable def d0 : SubtreeDB4 := (.node 21653909694 ⟨4,4,false,p4585,b4585⟩ (.node 12648466989 ⟨4,4,false,p2277,b2277⟩ (.node 7245201366 ⟨4,4,false,p963,b963⟩ (.node 5444112825 ⟨4,4,false,p2,b2⟩ (.node 3643024284 ⟨4,4,false,p1,b1⟩ .empty .empty) .empty) (.node 9046289907 ⟨4,4,false,p1476,b1476⟩ .empty .empty)) (.node 16250644071 ⟨4,4,false,p3335,b3335⟩ (.node 14449555530 ⟨4,4,false,p2278,b2278⟩ .empty .empty) (.node 18051732612 ⟨4,4,false,p3832,b3832⟩ .empty .empty))) (.node 30659352399 ⟨4,4,false,p9133,b9133⟩ (.node 25256086776 ⟨4,4,false,p7003,b7003⟩ (.node 23454998235 ⟨4,4,false,p5994,b5994⟩ .empty .empty) (.node 27057175317 ⟨4,4,false,p7820,b7820⟩ .empty .empty)) (.node 34261529481 ⟨4,4,false,p9135,b9135⟩ (.node 32460440940 ⟨4,4,false,p9134,b9134⟩ .empty .empty) (.node 36062618022 ⟨4,4,false,p10064,b10064⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 4 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part174
