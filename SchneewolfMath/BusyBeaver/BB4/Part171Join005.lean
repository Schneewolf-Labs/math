import SchneewolfMath.BusyBeaver.BB4.Part171Join004
import SchneewolfMath.BusyBeaver.BB4.Part171Tree000
import SchneewolfMath.BusyBeaver.BB4.Part171Tree008
import SchneewolfMath.BusyBeaver.BB4.Part171Tree033
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part171
noncomputable def p0 : PartialMachine 4 := unpackPartial4 28594899
noncomputable def d0 : SubtreeDB4 := (.node 28595151 ⟨4,3,false,p4537,b4537⟩ (.node 28595046 ⟨4,3,false,p2229,b2229⟩ (.node 28594983 ⟨4,3,false,p851,b851⟩ (.node 28594962 ⟨4,3,false,p2,b2⟩ (.node 28594941 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 28595004 ⟨4,4,false,p1380,b1380⟩ .empty .empty)) (.node 28595088 ⟨4,3,false,p3143,b3143⟩ (.node 28595067 ⟨4,3,false,p2230,b2230⟩ .empty .empty) (.node 28595109 ⟨4,4,false,p3656,b3656⟩ .empty .empty))) (.node 28595256 ⟨4,3,false,p8605,b8605⟩ (.node 28595193 ⟨4,3,false,p6491,b6491⟩ (.node 28595172 ⟨4,3,false,p5594,b5594⟩ .empty .empty) (.node 28595214 ⟨4,4,false,p7260,b7260⟩ .empty .empty)) (.node 28595298 ⟨4,3,false,p8607,b8607⟩ (.node 28595277 ⟨4,3,false,p8606,b8606⟩ .empty .empty) (.node 28595319 ⟨4,4,false,p9440,b9440⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part171
