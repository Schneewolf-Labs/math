import SchneewolfMath.BusyBeaver.BB4.Part069Tree010
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part069
noncomputable def p2540 : PartialMachine 4 := unpackPartial4 1287268865
noncomputable def d2540 : SubtreeDB4 := (.node 22900331357 ⟨2,4,false,p2597,b2597⟩ (.node 13894888652 ⟨2,4,false,p2561,b2561⟩ (.node 8491623029 ⟨2,4,false,p2559,b2559⟩ (.node 6690534488 ⟨2,4,false,p2558,b2558⟩ (.node 4889445947 ⟨2,4,false,p2541,b2541⟩ .empty .empty) .empty) (.node 10292711570 ⟨2,4,false,p2560,b2560⟩ .empty .empty)) (.node 17497065734 ⟨2,4,false,p2579,b2579⟩ (.node 15695977193 ⟨2,4,false,p2578,b2578⟩ .empty .empty) (.node 19298154275 ⟨2,4,false,p2596,b2596⟩ .empty .empty))) (.node 31905774062 ⟨2,4,false,p2633,b2633⟩ (.node 26502508439 ⟨2,4,false,p2631,b2631⟩ (.node 24701419898 ⟨2,4,false,p2614,b2614⟩ .empty .empty) (.node 28303596980 ⟨2,4,false,p2632,b2632⟩ .empty .empty)) (.node 35507951144 ⟨2,4,false,p2651,b2651⟩ (.node 33706862603 ⟨2,4,false,p2650,b2650⟩ .empty .empty) (.node 37309039685 ⟨2,4,false,p2668,b2668⟩ .empty .empty))))
theorem b2540 : SubtreeBound4 3 4 false p2540 :=
  checkPartition4_sound d2540 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part069
