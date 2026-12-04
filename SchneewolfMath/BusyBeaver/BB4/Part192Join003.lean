import SchneewolfMath.BusyBeaver.BB4.Part192Join002
import SchneewolfMath.BusyBeaver.BB4.Part192Tree000
import SchneewolfMath.BusyBeaver.BB4.Part192Tree002
import SchneewolfMath.BusyBeaver.BB4.Part192Tree022
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part192
noncomputable def p0 : PartialMachine 4 := unpackPartial4 1953207
noncomputable def d0 : SubtreeDB4 := (.node 1031146659 ⟨4,4,false,p665,b665⟩ (.node 602316054 ⟨4,4,false,p661,b661⟩ (.node 345017691 ⟨4,4,false,p3,b3⟩ (.node 259251570 ⟨4,4,false,p2,b2⟩ (.node 173485449 ⟨4,4,false,p1,b1⟩ .empty .empty) .empty) (.node 430783812 ⟨4,4,false,p4,b4⟩ .empty .empty)) (.node 773848296 ⟨4,4,false,p663,b663⟩ (.node 688082175 ⟨4,4,false,p662,b662⟩ .empty .empty) (.node 859614417 ⟨4,4,false,p664,b664⟩ .empty .empty))) (.node 1459977264 ⟨4,4,false,p5693,b5693⟩ (.node 1202678901 ⟨4,4,false,p3131,b3131⟩ (.node 1116912780 ⟨4,4,false,p1946,b1946⟩ .empty .empty) (.node 1288445022 ⟨4,4,false,p3836,b3836⟩ .empty .empty)) (.node 1631509506 ⟨4,4,false,p5695,b5695⟩ (.node 1545743385 ⟨4,4,false,p5694,b5694⟩ .empty .empty) (.node 1717275627 ⟨4,4,false,p5696,b5696⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 4 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part192
