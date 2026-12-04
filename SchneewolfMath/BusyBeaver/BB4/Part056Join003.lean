import SchneewolfMath.BusyBeaver.BB4.Part056Join002
import SchneewolfMath.BusyBeaver.BB4.Part056Tree000
import SchneewolfMath.BusyBeaver.BB4.Part056Tree002
import SchneewolfMath.BusyBeaver.BB4.Part056Tree005
import SchneewolfMath.BusyBeaver.BB4.Part056Tree007
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part056
noncomputable def p0 : PartialMachine 4 := unpackPartial4 1756511
noncomputable def d0 : SubtreeDB4 := (.node 50765723 ⟨4,3,false,p249,b249⟩ (.node 30345218 ⟨4,3,false,p69,b69⟩ (.node 18092915 ⟨4,3,false,p3,b3⟩ (.node 14008814 ⟨4,3,false,p2,b2⟩ (.node 9924713 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 22177016 ⟨4,4,false,p4,b4⟩ .empty .empty)) (.node 38513420 ⟨4,3,false,p71,b71⟩ (.node 34429319 ⟨4,3,false,p70,b70⟩ .empty .empty) (.node 42597521 ⟨4,4,false,p72,b72⟩ .empty .empty))) (.node 71186228 ⟨4,3,false,p1341,b1341⟩ (.node 58933925 ⟨4,3,false,p651,b651⟩ (.node 54849824 ⟨4,3,false,p650,b650⟩ .empty .empty) (.node 63018026 ⟨4,4,false,p652,b652⟩ .empty .empty)) (.node 79354430 ⟨4,3,false,p1919,b1919⟩ (.node 75270329 ⟨4,3,false,p1342,b1342⟩ .empty .empty) (.node 83438531 ⟨4,4,false,p1920,b1920⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part056
