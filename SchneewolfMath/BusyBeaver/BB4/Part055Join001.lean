import SchneewolfMath.BusyBeaver.BB4.Part055Tree009
import SchneewolfMath.BusyBeaver.BB4.Part055Tree010
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part055
noncomputable def p2348 : PartialMachine 4 := unpackPartial4 1288239065
noncomputable def d2348 : SubtreeDB4 := (.node 22901301557 ⟨2,4,false,p2421,b2421⟩ (.node 13895858852 ⟨2,4,false,p2385,b2385⟩ (.node 8492593229 ⟨2,4,false,p2367,b2367⟩ (.node 6691504688 ⟨2,4,false,p2366,b2366⟩ (.node 4890416147 ⟨2,4,false,p2349,b2349⟩ .empty .empty) .empty) (.node 10293681770 ⟨2,4,false,p2384,b2384⟩ .empty .empty)) (.node 17498035934 ⟨2,4,false,p2403,b2403⟩ (.node 15696947393 ⟨2,4,false,p2402,b2402⟩ .empty .empty) (.node 19299124475 ⟨2,4,false,p2420,b2420⟩ .empty .empty))) (.node 31906744262 ⟨2,4,false,p2457,b2457⟩ (.node 26503478639 ⟨2,4,false,p2439,b2439⟩ (.node 24702390098 ⟨2,4,false,p2438,b2438⟩ .empty .empty) (.node 28304567180 ⟨2,4,false,p2456,b2456⟩ .empty .empty)) (.node 35508921344 ⟨2,4,false,p2475,b2475⟩ (.node 33707832803 ⟨2,4,false,p2474,b2474⟩ .empty .empty) (.node 37310009885 ⟨2,4,false,p2492,b2492⟩ .empty .empty))))
theorem b2348 : SubtreeBound4 3 4 false p2348 :=
  checkPartition4_sound d2348 _ _ _ _ (by decide +kernel)
noncomputable def p2494 : PartialMachine 4 := unpackPartial4 1545537428
noncomputable def d2494 : SubtreeDB4 := (.node 1594546640 ⟨2,4,false,p2567,b2567⟩ (.node 1574126135 ⟨2,4,false,p2531,b2531⟩ (.node 1561873832 ⟨2,4,false,p2513,b2513⟩ (.node 1557789731 ⟨2,4,false,p2512,b2512⟩ (.node 1553705630 ⟨2,4,false,p2495,b2495⟩ .empty .empty) .empty) (.node 1565957933 ⟨2,4,false,p2514,b2514⟩ .empty .empty)) (.node 1582294337 ⟨2,4,false,p2549,b2549⟩ (.node 1578210236 ⟨2,4,false,p2548,b2548⟩ .empty .empty) (.node 1586378438 ⟨2,4,false,p2550,b2550⟩ .empty .empty))) (.node 1614967145 ⟨2,4,false,p2635,b2635⟩ (.node 1602714842 ⟨2,4,false,p2601,b2601⟩ (.node 1598630741 ⟨2,4,false,p2584,b2584⟩ .empty .empty) (.node 1606798943 ⟨2,4,false,p2618,b2618⟩ .empty .empty)) (.node 1623135347 ⟨2,4,false,p2653,b2653⟩ (.node 1619051246 ⟨2,4,false,p2652,b2652⟩ .empty .empty) (.node 1627219448 ⟨2,4,false,p2654,b2654⟩ .empty .empty))))
theorem b2494 : SubtreeBound4 3 4 false p2494 :=
  checkPartition4_sound d2494 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part055
