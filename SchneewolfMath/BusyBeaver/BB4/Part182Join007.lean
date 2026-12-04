import SchneewolfMath.BusyBeaver.BB4.Part182Join006
import SchneewolfMath.BusyBeaver.BB4.Part182Tree020
import SchneewolfMath.BusyBeaver.BB4.Part182Tree050
import SchneewolfMath.BusyBeaver.BB4.Part182Tree054
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part182
noncomputable def p0 : PartialMachine 4 := unpackPartial4 81688212
noncomputable def d0 : SubtreeDB4 := (.node 21694750704 ⟨4,4,false,p8921,b8921⟩ (.node 12689307999 ⟨4,4,false,p5141,b5141⟩ (.node 7286042376 ⟨4,4,false,p3139,b3139⟩ (.node 5484953835 ⟨4,4,false,p1602,b1602⟩ (.node 3683865294 ⟨4,4,false,p1,b1⟩ .empty .empty) .empty) (.node 9087130917 ⟨4,4,false,p4324,b4324⟩ .empty .empty)) (.node 16291485081 ⟨4,4,false,p7095,b7095⟩ (.node 14490396540 ⟨4,4,false,p5142,b5142⟩ .empty .empty) (.node 18092573622 ⟨4,4,false,p8008,b8008⟩ .empty .empty))) (.node 30700193409 ⟨4,4,false,p13693,b13693⟩ (.node 25296927786 ⟨4,4,false,p12523,b12523⟩ (.node 23495839245 ⟨4,4,false,p10794,b10794⟩ .empty .empty) (.node 27098016327 ⟨4,4,false,p12524,b12524⟩ .empty .empty)) (.node 34302370491 ⟨4,4,false,p13695,b13695⟩ (.node 32501281950 ⟨4,4,false,p13694,b13694⟩ .empty .empty) (.node 36103459032 ⟨4,4,false,p14736,b14736⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 4 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part182
