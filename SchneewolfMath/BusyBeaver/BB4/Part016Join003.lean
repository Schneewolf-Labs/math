import SchneewolfMath.BusyBeaver.BB4.Part016Join002
import SchneewolfMath.BusyBeaver.BB4.Part016Tree000
import SchneewolfMath.BusyBeaver.BB4.Part016Tree001
import SchneewolfMath.BusyBeaver.BB4.Part016Tree004
import SchneewolfMath.BusyBeaver.BB4.Part016Tree012
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part016
noncomputable def p0 : PartialMachine 4 := unpackPartial4 3502430
noncomputable def d0 : SubtreeDB4 := (.node 52511642 ⟨4,3,false,p537,b537⟩ (.node 32091137 ⟨4,3,false,p357,b357⟩ (.node 19838834 ⟨4,3,false,p3,b3⟩ (.node 15754733 ⟨4,3,false,p2,b2⟩ (.node 11670632 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 23922935 ⟨4,4,false,p4,b4⟩ .empty .empty)) (.node 40259339 ⟨4,3,false,p359,b359⟩ (.node 36175238 ⟨4,3,false,p358,b358⟩ .empty .empty) (.node 44343440 ⟨4,4,false,p360,b360⟩ .empty .empty))) (.node 72932147 ⟨4,3,false,p3069,b3069⟩ (.node 60679844 ⟨4,3,false,p1131,b1131⟩ (.node 56595743 ⟨4,3,false,p1130,b1130⟩ .empty .empty) (.node 64763945 ⟨4,4,false,p1948,b1948⟩ .empty .empty)) (.node 81100349 ⟨4,3,false,p3071,b3071⟩ (.node 77016248 ⟨4,3,false,p3070,b3070⟩ .empty .empty) (.node 85184450 ⟨4,4,false,p3072,b3072⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part016
