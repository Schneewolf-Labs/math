import SchneewolfMath.BusyBeaver.BB4.Part103Join000
import SchneewolfMath.BusyBeaver.BB4.Part103Join001
import SchneewolfMath.BusyBeaver.BB4.Part103Tree000
import SchneewolfMath.BusyBeaver.BB4.Part103Tree001
import SchneewolfMath.BusyBeaver.BB4.Part103Tree002
import SchneewolfMath.BusyBeaver.BB4.Part103Tree003
import SchneewolfMath.BusyBeaver.BB4.Part103Tree004
import SchneewolfMath.BusyBeaver.BB4.Part103Tree005
import SchneewolfMath.BusyBeaver.BB4.Part103Tree006
import SchneewolfMath.BusyBeaver.BB4.Part103Tree007
import SchneewolfMath.BusyBeaver.BB4.Part103Tree009
import SchneewolfMath.BusyBeaver.BB4.Part103Tree010
import SchneewolfMath.BusyBeaver.BB4.Part103Tree011
import SchneewolfMath.BusyBeaver.BB4.Part103Tree012
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part103
noncomputable def p3 : PartialMachine 4 := unpackPartial4 112557
noncomputable def d3 : SubtreeDB4 := (.node 2446329 ⟨3,3,false,p268,b268⟩ (.node 1473924 ⟨3,3,false,p72,b72⟩ (.node 890481 ⟨3,3,false,p6,b6⟩ (.node 696000 ⟨3,3,false,p5,b5⟩ (.node 501519 ⟨3,3,false,p4,b4⟩ .empty .empty) .empty) (.node 1084962 ⟨3,4,false,p7,b7⟩ .empty .empty)) (.node 1862886 ⟨3,3,false,p74,b74⟩ (.node 1668405 ⟨3,3,false,p73,b73⟩ .empty .empty) (.node 2057367 ⟨3,4,false,p155,b155⟩ .empty .empty))) (.node 3418734 ⟨3,3,false,p368,b368⟩ (.node 2835291 ⟨3,3,false,p270,b270⟩ (.node 2640810 ⟨3,3,false,p269,b269⟩ .empty .empty) (.node 3029772 ⟨3,4,false,p271,b271⟩ .empty .empty)) (.node 3807696 ⟨3,3,false,p450,b450⟩ (.node 3613215 ⟨3,3,false,p449,b449⟩ .empty .empty) (.node 4002177 ⟨3,4,false,p531,b531⟩ .empty .empty))))
theorem b3 : SubtreeBound4 4 3 false p3 :=
  checkPartition4_sound d3 _ _ _ _ (by decide +kernel)
noncomputable def p742 : PartialMachine 4 := unpackPartial4 112662
noncomputable def d742 : SubtreeDB4 := (.node 49121874 ⟨3,3,false,p1071,b1071⟩ (.node 28701369 ⟨3,3,false,p907,b907⟩ (.node 16449066 ⟨3,3,false,p745,b745⟩ (.node 12364965 ⟨3,3,false,p744,b744⟩ (.node 8280864 ⟨3,3,false,p743,b743⟩ .empty .empty) .empty) (.node 20533167 ⟨3,4,false,p826,b826⟩ .empty .empty)) (.node 36869571 ⟨3,3,false,p909,b909⟩ (.node 32785470 ⟨3,3,false,p908,b908⟩ .empty .empty) (.node 40953672 ⟨3,4,false,p990,b990⟩ .empty .empty))) (.node 69542379 ⟨3,3,false,p1283,b1283⟩ (.node 57290076 ⟨3,3,false,p1073,b1073⟩ (.node 53205975 ⟨3,3,false,p1072,b1072⟩ .empty .empty) (.node 61374177 ⟨3,4,false,p1154,b1154⟩ .empty .empty)) (.node 77710581 ⟨3,3,false,p1285,b1285⟩ (.node 73626480 ⟨3,3,false,p1284,b1284⟩ .empty .empty) (.node 81794682 ⟨3,4,false,p1366,b1366⟩ .empty .empty))))
theorem b742 : SubtreeBound4 4 3 false p742 :=
  checkPartition4_sound d742 _ _ _ _ (by decide +kernel)
noncomputable def p1497 : PartialMachine 4 := unpackPartial4 112767
noncomputable def d1497 : SubtreeDB4 := (.node 2446539 ⟨3,3,false,p1810,b1810⟩ (.node 1474134 ⟨3,3,false,p1582,b1582⟩ (.node 890691 ⟨3,3,false,p1500,b1500⟩ (.node 696210 ⟨3,3,false,p1499,b1499⟩ (.node 501729 ⟨3,3,false,p1498,b1498⟩ .empty .empty) .empty) (.node 1085172 ⟨3,4,false,p1501,b1501⟩ .empty .empty)) (.node 1863096 ⟨3,3,false,p1584,b1584⟩ (.node 1668615 ⟨3,3,false,p1583,b1583⟩ .empty .empty) (.node 2057577 ⟨3,4,false,p1665,b1665⟩ .empty .empty))) (.node 3418944 ⟨3,3,false,p1910,b1910⟩ (.node 2835501 ⟨3,3,false,p1812,b1812⟩ (.node 2641020 ⟨3,3,false,p1811,b1811⟩ .empty .empty) (.node 3029982 ⟨3,4,false,p1813,b1813⟩ .empty .empty)) (.node 3807906 ⟨3,3,false,p1992,b1992⟩ (.node 3613425 ⟨3,3,false,p1991,b1991⟩ .empty .empty) (.node 4002387 ⟨3,4,false,p2073,b2073⟩ .empty .empty))))
theorem b1497 : SubtreeBound4 4 3 false p1497 :=
  checkPartition4_sound d1497 _ _ _ _ (by decide +kernel)
noncomputable def p2284 : PartialMachine 4 := unpackPartial4 112872
noncomputable def d2284 : SubtreeDB4 := (.node 49122084 ⟨3,3,false,p2789,b2789⟩ (.node 28701579 ⟨3,3,false,p2593,b2593⟩ (.node 16449276 ⟨3,3,false,p2367,b2367⟩ (.node 12365175 ⟨3,3,false,p2366,b2366⟩ (.node 8281074 ⟨3,3,false,p2285,b2285⟩ .empty .empty) .empty) (.node 20533377 ⟨3,4,false,p2448,b2448⟩ .empty .empty)) (.node 36869781 ⟨3,3,false,p2595,b2595⟩ (.node 32785680 ⟨3,3,false,p2594,b2594⟩ .empty .empty) (.node 40953882 ⟨3,4,false,p2676,b2676⟩ .empty .empty))) (.node 69542589 ⟨3,3,false,p3033,b3033⟩ (.node 57290286 ⟨3,3,false,p2791,b2791⟩ (.node 53206185 ⟨3,3,false,p2790,b2790⟩ .empty .empty) (.node 61374387 ⟨3,4,false,p2872,b2872⟩ .empty .empty)) (.node 77710791 ⟨3,3,false,p3035,b3035⟩ (.node 73626690 ⟨3,3,false,p3034,b3034⟩ .empty .empty) (.node 81794892 ⟨3,4,false,p3116,b3116⟩ .empty .empty))))
theorem b2284 : SubtreeBound4 4 3 false p2284 :=
  checkPartition4_sound d2284 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part103
