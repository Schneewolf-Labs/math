import SchneewolfMath.BusyBeaver.BB4.Part195Join004
import SchneewolfMath.BusyBeaver.BB4.Part195Tree005
import SchneewolfMath.BusyBeaver.BB4.Part195Tree015
import SchneewolfMath.BusyBeaver.BB4.Part195Tree025
import SchneewolfMath.BusyBeaver.BB4.Part195Tree037
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part195
noncomputable def p0 : PartialMachine 4 := unpackPartial4 2731131
noncomputable def d0 : SubtreeDB4 := (.node 51740343 ⟨4,3,false,p4329,b4329⟩ (.node 31319838 ⟨4,3,false,p2597,b2597⟩ (.node 19067535 ⟨4,3,false,p1475,b1475⟩ (.node 14983434 ⟨4,3,false,p882,b882⟩ (.node 10899333 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 23151636 ⟨4,4,false,p1476,b1476⟩ .empty .empty)) (.node 39488040 ⟨4,3,false,p3767,b3767⟩ (.node 35403939 ⟨4,3,false,p3222,b3222⟩ .empty .empty) (.node 43572141 ⟨4,4,false,p3768,b3768⟩ .empty .empty))) (.node 72160848 ⟨4,3,false,p8029,b8029⟩ (.node 59908545 ⟨4,3,false,p6427,b6427⟩ (.node 55824444 ⟨4,3,false,p5498,b5498⟩ .empty .empty) (.node 63992646 ⟨4,4,false,p6428,b6428⟩ .empty .empty)) (.node 80329050 ⟨4,3,false,p9551,b9551⟩ (.node 76244949 ⟨4,3,false,p8846,b8846⟩ .empty .empty) (.node 84413151 ⟨4,4,false,p9552,b9552⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part195
