import SchneewolfMath.BusyBeaver.BB4.Part011Join002
import SchneewolfMath.BusyBeaver.BB4.Part011Tree000
import SchneewolfMath.BusyBeaver.BB4.Part011Tree001
import SchneewolfMath.BusyBeaver.BB4.Part011Tree003
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part011
noncomputable def p0 : PartialMachine 4 := unpackPartial4 2335544
noncomputable def d0 : SubtreeDB4 := (.node 2446676 ⟨4,3,false,p841,b841⟩ (.node 2400371 ⟨4,3,false,p341,b341⟩ (.node 2372588 ⟨4,3,false,p3,b3⟩ (.node 2363327 ⟨4,3,false,p2,b2⟩ (.node 2354066 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 2381849 ⟨4,4,false,p4,b4⟩ .empty .empty)) (.node 2418893 ⟨4,3,false,p343,b343⟩ (.node 2409632 ⟨4,3,false,p342,b342⟩ .empty .empty) (.node 2428154 ⟨4,4,false,p344,b344⟩ .empty .empty))) (.node 2492981 ⟨4,3,false,p1597,b1597⟩ (.node 2465198 ⟨4,3,false,p843,b843⟩ (.node 2455937 ⟨4,3,false,p842,b842⟩ .empty .empty) (.node 2474459 ⟨4,4,false,p844,b844⟩ .empty .empty)) (.node 2511503 ⟨4,3,false,p3039,b3039⟩ (.node 2502242 ⟨4,3,false,p2446,b2446⟩ .empty .empty) (.node 2520764 ⟨4,4,false,p3904,b3904⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part011
