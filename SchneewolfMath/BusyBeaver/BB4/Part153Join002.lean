import SchneewolfMath.BusyBeaver.BB4.Part153Join000
import SchneewolfMath.BusyBeaver.BB4.Part153Join001
import SchneewolfMath.BusyBeaver.BB4.Part153Tree000
import SchneewolfMath.BusyBeaver.BB4.Part153Tree001
import SchneewolfMath.BusyBeaver.BB4.Part153Tree002
import SchneewolfMath.BusyBeaver.BB4.Part153Tree003
import SchneewolfMath.BusyBeaver.BB4.Part153Tree004
import SchneewolfMath.BusyBeaver.BB4.Part153Tree005
import SchneewolfMath.BusyBeaver.BB4.Part153Tree006
import SchneewolfMath.BusyBeaver.BB4.Part153Tree008
import SchneewolfMath.BusyBeaver.BB4.Part153Tree009
import SchneewolfMath.BusyBeaver.BB4.Part153Tree010
import SchneewolfMath.BusyBeaver.BB4.Part153Tree011
import SchneewolfMath.BusyBeaver.BB4.Part153Tree012
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part153
noncomputable def p3 : PartialMachine 4 := unpackPartial4 42732
noncomputable def d3 : SubtreeDB4 := (.node 49051944 ⟨3,3,false,p348,b348⟩ (.node 28631439 ⟨3,3,false,p184,b184⟩ (.node 16379136 ⟨3,3,false,p6,b6⟩ (.node 12295035 ⟨3,3,false,p5,b5⟩ (.node 8210934 ⟨3,3,false,p4,b4⟩ .empty .empty) .empty) (.node 20463237 ⟨3,4,false,p87,b87⟩ .empty .empty)) (.node 36799641 ⟨3,3,false,p186,b186⟩ (.node 32715540 ⟨3,3,false,p185,b185⟩ .empty .empty) (.node 40883742 ⟨3,4,false,p267,b267⟩ .empty .empty))) (.node 69472449 ⟨3,3,false,p560,b560⟩ (.node 57220146 ⟨3,3,false,p350,b350⟩ (.node 53136045 ⟨3,3,false,p349,b349⟩ .empty .empty) (.node 61304247 ⟨3,4,false,p431,b431⟩ .empty .empty)) (.node 77640651 ⟨3,3,false,p562,b562⟩ (.node 73556550 ⟨3,3,false,p561,b561⟩ .empty .empty) (.node 81724752 ⟨3,4,false,p643,b643⟩ .empty .empty))))
theorem b3 : SubtreeBound4 4 3 false p3 :=
  checkPartition4_sound d3 _ _ _ _ (by decide +kernel)
noncomputable def p774 : PartialMachine 4 := unpackPartial4 89037
noncomputable def d774 : SubtreeDB4 := (.node 2422809 ⟨3,3,false,p1055,b1055⟩ (.node 1450404 ⟨3,3,false,p971,b971⟩ (.node 866961 ⟨3,3,false,p777,b777⟩ (.node 672480 ⟨3,3,false,p776,b776⟩ (.node 477999 ⟨3,3,false,p775,b775⟩ .empty .empty) .empty) (.node 1061442 ⟨3,4,false,p858,b858⟩ .empty .empty)) (.node 1839366 ⟨3,3,false,p973,b973⟩ (.node 1644885 ⟨3,3,false,p972,b972⟩ .empty .empty) (.node 2033847 ⟨3,4,false,p974,b974⟩ .empty .empty))) (.node 3395214 ⟨3,3,false,p1411,b1411⟩ (.node 2811771 ⟨3,3,false,p1137,b1137⟩ (.node 2617290 ⟨3,3,false,p1056,b1056⟩ .empty .empty) (.node 3006252 ⟨3,4,false,p1218,b1218⟩ .empty .empty)) (.node 3784176 ⟨3,3,false,p1413,b1413⟩ (.node 3589695 ⟨3,3,false,p1412,b1412⟩ .empty .empty) (.node 3978657 ⟨3,4,false,p1414,b1414⟩ .empty .empty))))
theorem b774 : SubtreeBound4 4 3 false p774 :=
  checkPartition4_sound d774 _ _ _ _ (by decide +kernel)
noncomputable def p1513 : PartialMachine 4 := unpackPartial4 135342
noncomputable def d1513 : SubtreeDB4 := (.node 49144554 ⟨3,3,false,p2034,b2034⟩ (.node 28724049 ⟨3,3,false,p1726,b1726⟩ (.node 16471746 ⟨3,3,false,p1516,b1516⟩ (.node 12387645 ⟨3,3,false,p1515,b1515⟩ (.node 8303544 ⟨3,3,false,p1514,b1514⟩ .empty .empty) .empty) (.node 20555847 ⟨3,4,false,p1597,b1597⟩ .empty .empty)) (.node 36892251 ⟨3,3,false,p1808,b1808⟩ (.node 32808150 ⟨3,3,false,p1727,b1727⟩ .empty .empty) (.node 40976352 ⟨3,4,false,p1889,b1889⟩ .empty .empty))) (.node 69565059 ⟨3,3,false,p2246,b2246⟩ (.node 57312756 ⟨3,3,false,p2036,b2036⟩ (.node 53228655 ⟨3,3,false,p2035,b2035⟩ .empty .empty) (.node 61396857 ⟨3,4,false,p2117,b2117⟩ .empty .empty)) (.node 77733261 ⟨3,3,false,p2248,b2248⟩ (.node 73649160 ⟨3,3,false,p2247,b2247⟩ .empty .empty) (.node 81817362 ⟨3,4,false,p2329,b2329⟩ .empty .empty))))
theorem b1513 : SubtreeBound4 4 3 false p1513 :=
  checkPartition4_sound d1513 _ _ _ _ (by decide +kernel)
noncomputable def p2492 : PartialMachine 4 := unpackPartial4 181647
noncomputable def d2492 : SubtreeDB4 := (.node 2515419 ⟨3,3,false,p2805,b2805⟩ (.node 1543014 ⟨3,3,false,p2721,b2721⟩ (.node 959571 ⟨3,3,false,p2495,b2495⟩ (.node 765090 ⟨3,3,false,p2494,b2494⟩ (.node 570609 ⟨3,3,false,p2493,b2493⟩ .empty .empty) .empty) (.node 1154052 ⟨3,4,false,p2576,b2576⟩ .empty .empty)) (.node 1931976 ⟨3,3,false,p2723,b2723⟩ (.node 1737495 ⟨3,3,false,p2722,b2722⟩ .empty .empty) (.node 2126457 ⟨3,4,false,p2724,b2724⟩ .empty .empty))) (.node 3487824 ⟨3,3,false,p3161,b3161⟩ (.node 2904381 ⟨3,3,false,p2887,b2887⟩ (.node 2709900 ⟨3,3,false,p2806,b2806⟩ .empty .empty) (.node 3098862 ⟨3,4,false,p2968,b2968⟩ .empty .empty)) (.node 3876786 ⟨3,3,false,p3163,b3163⟩ (.node 3682305 ⟨3,3,false,p3162,b3162⟩ .empty .empty) (.node 4071267 ⟨3,4,false,p3164,b3164⟩ .empty .empty))))
theorem b2492 : SubtreeBound4 4 3 false p2492 :=
  checkPartition4_sound d2492 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part153
