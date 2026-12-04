import SchneewolfMath.BusyBeaver.BB4.Part196Join007
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def p0 : PartialMachine 4 := unpackPartial4 2925612
noncomputable def d0 : SubtreeDB4 := (.node 21615988104 ⟨4,4,false,p10665,b10665⟩ (.node 12610545399 ⟨4,4,false,p6677,b6677⟩ (.node 7207279776 ⟨4,4,false,p3923,b3923⟩ (.node 5406191235 ⟨4,4,false,p2450,b2450⟩ (.node 3605102694 ⟨4,4,false,p1,b1⟩ .empty .empty) .empty) (.node 9008368317 ⟨4,4,false,p5732,b5732⟩ .empty .empty)) (.node 16212722481 ⟨4,4,false,p9159,b9159⟩ (.node 14411633940 ⟨4,4,false,p7942,b7942⟩ .empty .empty) (.node 18013811022 ⟨4,4,false,p10152,b10152⟩ .empty .empty))) (.node 30621430809 ⟨4,4,false,p19037,b19037⟩ (.node 25218165186 ⟨4,4,false,p15515,b15515⟩ (.node 23417076645 ⟨4,4,false,p13002,b13002⟩ .empty .empty) (.node 27019253727 ⟨4,4,false,p17628,b17628⟩ .empty .empty)) (.node 34223607891 ⟨4,4,false,p21311,b21311⟩ (.node 32422519350 ⟨4,4,false,p20190,b20190⟩ .empty .empty) (.node 36024696432 ⟨4,4,false,p22400,b22400⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 4 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part196
