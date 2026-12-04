import SchneewolfMath.BusyBeaver.BB4.Part187Join003
import SchneewolfMath.BusyBeaver.BB4.Part187Tree003
import SchneewolfMath.BusyBeaver.BB4.Part187Tree005
import SchneewolfMath.BusyBeaver.BB4.Part187Tree013
import SchneewolfMath.BusyBeaver.BB4.Part187Tree020
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part187
noncomputable def p0 : PartialMachine 4 := unpackPartial4 786321
noncomputable def d0 : SubtreeDB4 := (.node 49795533 ⟨4,3,false,p1657,b1657⟩ (.node 29375028 ⟨4,3,false,p1349,b1349⟩ (.node 17122725 ⟨4,3,false,p787,b787⟩ (.node 13038624 ⟨4,3,false,p402,b402⟩ (.node 8954523 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 21206826 ⟨4,4,false,p788,b788⟩ .empty .empty)) (.node 37543230 ⟨4,3,false,p1351,b1351⟩ (.node 33459129 ⟨4,3,false,p1350,b1350⟩ .empty .empty) (.node 41627331 ⟨4,4,false,p1352,b1352⟩ .empty .empty))) (.node 70216038 ⟨4,3,false,p5069,b5069⟩ (.node 57963735 ⟨4,3,false,p3515,b3515⟩ (.node 53879634 ⟨4,3,false,p2714,b2714⟩ .empty .empty) (.node 62047836 ⟨4,4,false,p3516,b3516⟩ .empty .empty)) (.node 78384240 ⟨4,3,false,p5071,b5071⟩ (.node 74300139 ⟨4,3,false,p5070,b5070⟩ .empty .empty) (.node 82468341 ⟨4,4,false,p5072,b5072⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part187
