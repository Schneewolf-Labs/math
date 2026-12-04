import SchneewolfMath.BusyBeaver.BB4.Part075Join002
import SchneewolfMath.BusyBeaver.BB4.Part075Tree000
import SchneewolfMath.BusyBeaver.BB4.Part075Tree017
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part075
noncomputable def p0 : PartialMachine 4 := unpackPartial4 1953197
noncomputable def d0 : SubtreeDB4 := (.node 1031146649 ⟨4,4,false,p201,b201⟩ (.node 602316044 ⟨4,4,false,p197,b197⟩ (.node 345017681 ⟨4,4,false,p3,b3⟩ (.node 259251560 ⟨4,4,false,p2,b2⟩ (.node 173485439 ⟨4,4,false,p1,b1⟩ .empty .empty) .empty) (.node 430783802 ⟨4,4,false,p4,b4⟩ .empty .empty)) (.node 773848286 ⟨4,4,false,p199,b199⟩ (.node 688082165 ⟨4,4,false,p198,b198⟩ .empty .empty) (.node 859614407 ⟨4,4,false,p200,b200⟩ .empty .empty))) (.node 1459977254 ⟨4,4,false,p4317,b4317⟩ (.node 1202678891 ⟨4,4,false,p2139,b2139⟩ (.node 1116912770 ⟨4,4,false,p922,b922⟩ .empty .empty) (.node 1288445012 ⟨4,4,false,p2748,b2748⟩ .empty .empty)) (.node 1631509496 ⟨4,4,false,p4319,b4319⟩ (.node 1545743375 ⟨4,4,false,p4318,b4318⟩ .empty .empty) (.node 1717275617 ⟨4,4,false,p4320,b4320⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 4 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part075
