import SchneewolfMath.BusyBeaver.BB4.Part096Join000
import SchneewolfMath.BusyBeaver.BB4.Part096Join001
import SchneewolfMath.BusyBeaver.BB4.Part096Join002
import SchneewolfMath.BusyBeaver.BB4.Part096Tree000
import SchneewolfMath.BusyBeaver.BB4.Part096Tree001
import SchneewolfMath.BusyBeaver.BB4.Part096Tree002
import SchneewolfMath.BusyBeaver.BB4.Part096Tree003
import SchneewolfMath.BusyBeaver.BB4.Part096Tree004
import SchneewolfMath.BusyBeaver.BB4.Part096Tree005
import SchneewolfMath.BusyBeaver.BB4.Part096Tree007
import SchneewolfMath.BusyBeaver.BB4.Part096Tree008
import SchneewolfMath.BusyBeaver.BB4.Part096Tree009
import SchneewolfMath.BusyBeaver.BB4.Part096Tree010
import SchneewolfMath.BusyBeaver.BB4.Part096Tree011
import SchneewolfMath.BusyBeaver.BB4.Part096Tree012
import SchneewolfMath.BusyBeaver.BB4.Part096Tree013
import SchneewolfMath.BusyBeaver.BB4.Part096Tree014
import SchneewolfMath.BusyBeaver.BB4.Part096Tree015
import SchneewolfMath.BusyBeaver.BB4.Part096Tree016
import SchneewolfMath.BusyBeaver.BB4.Part096Tree017
import SchneewolfMath.BusyBeaver.BB4.Part096Tree018
import SchneewolfMath.BusyBeaver.BB4.Part096Tree020
import SchneewolfMath.BusyBeaver.BB4.Part096Tree021
import SchneewolfMath.BusyBeaver.BB4.Part096Tree022
import SchneewolfMath.BusyBeaver.BB4.Part096Tree024
import SchneewolfMath.BusyBeaver.BB4.Part096Tree026
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part096
noncomputable def p2 : PartialMachine 4 := unpackPartial4 584742
noncomputable def d2 : SubtreeDB4 := (.node 695874 ⟨3,3,false,p75,b75⟩ (.node 649569 ⟨3,3,false,p55,b55⟩ (.node 621786 ⟨3,3,false,p5,b5⟩ (.node 612525 ⟨3,3,false,p4,b4⟩ (.node 603264 ⟨3,3,false,p3,b3⟩ .empty .empty) .empty) (.node 631047 ⟨3,4,false,p6,b6⟩ .empty .empty)) (.node 668091 ⟨3,3,false,p57,b57⟩ (.node 658830 ⟨3,3,false,p56,b56⟩ .empty .empty) (.node 677352 ⟨3,4,false,p58,b58⟩ .empty .empty))) (.node 742179 ⟨3,3,false,p287,b287⟩ (.node 714396 ⟨3,3,false,p157,b157⟩ (.node 705135 ⟨3,3,false,p156,b156⟩ .empty .empty) (.node 723657 ⟨3,4,false,p158,b158⟩ .empty .empty)) (.node 760701 ⟨3,3,false,p289,b289⟩ (.node 751440 ⟨3,3,false,p288,b288⟩ .empty .empty) (.node 769962 ⟨3,4,false,p290,b290⟩ .empty .empty))))
theorem b2 : SubtreeBound4 4 3 false p2 :=
  checkPartition4_sound d2 _ _ _ _ (by decide +kernel)
noncomputable def p403 : PartialMachine 4 := unpackPartial4 779223
noncomputable def d403 : SubtreeDB4 := (.node 49788435 ⟨3,3,false,p492,b492⟩ (.node 29367930 ⟨3,3,false,p456,b456⟩ (.node 17115627 ⟨3,3,false,p406,b406⟩ (.node 13031526 ⟨3,3,false,p405,b405⟩ (.node 8947425 ⟨3,3,false,p404,b404⟩ .empty .empty) .empty) (.node 21199728 ⟨3,4,false,p407,b407⟩ .empty .empty)) (.node 37536132 ⟨3,3,false,p458,b458⟩ (.node 33452031 ⟨3,3,false,p457,b457⟩ .empty .empty) (.node 41620233 ⟨3,4,false,p459,b459⟩ .empty .empty))) (.node 70208940 ⟨3,3,false,p704,b704⟩ (.node 57956637 ⟨3,3,false,p574,b574⟩ (.node 53872536 ⟨3,3,false,p573,b573⟩ .empty .empty) (.node 62040738 ⟨3,4,false,p575,b575⟩ .empty .empty)) (.node 78377142 ⟨3,3,false,p706,b706⟩ (.node 74293041 ⟨3,3,false,p705,b705⟩ .empty .empty) (.node 82461243 ⟨3,4,false,p707,b707⟩ .empty .empty))))
theorem b403 : SubtreeBound4 4 3 false p403 :=
  checkPartition4_sound d403 _ _ _ _ (by decide +kernel)
noncomputable def p804 : PartialMachine 4 := unpackPartial4 973704
noncomputable def d804 : SubtreeDB4 := (.node 21614036196 ⟨3,4,false,p957,b957⟩ (.node 12608593491 ⟨3,4,false,p889,b889⟩ (.node 7205327868 ⟨3,4,false,p807,b807⟩ (.node 5404239327 ⟨3,4,false,p806,b806⟩ (.node 3603150786 ⟨3,4,false,p805,b805⟩ .empty .empty) .empty) (.node 9006416409 ⟨3,4,false,p856,b856⟩ .empty .empty)) (.node 16210770573 ⟨3,4,false,p891,b891⟩ (.node 14409682032 ⟨3,4,false,p890,b890⟩ .empty .empty) (.node 18011859114 ⟨3,4,false,p924,b924⟩ .empty .empty))) (.node 30619478901 ⟨3,4,false,p1329,b1329⟩ (.node 25216213278 ⟨3,4,false,p1135,b1135⟩ (.node 23415124737 ⟨3,4,false,p1134,b1134⟩ .empty .empty) (.node 27017301819 ⟨3,4,false,p1216,b1216⟩ .empty .empty)) (.node 34221655983 ⟨3,4,false,p1331,b1331⟩ (.node 32420567442 ⟨3,4,false,p1330,b1330⟩ .empty .empty) (.node 36022744524 ⟨3,4,false,p1332,b1332⟩ .empty .empty))))
theorem b804 : SubtreeBound4 4 4 false p804 :=
  checkPartition4_sound d804 _ _ _ _ (by decide +kernel)
noncomputable def p1432 : PartialMachine 4 := unpackPartial4 1946109
noncomputable def d1432 : SubtreeDB4 := (.node 1031139561 ⟨3,4,false,p1473,b1473⟩ (.node 602308956 ⟨3,4,false,p1469,b1469⟩ (.node 345010593 ⟨3,4,false,p1435,b1435⟩ (.node 259244472 ⟨3,4,false,p1434,b1434⟩ (.node 173478351 ⟨3,4,false,p1433,b1433⟩ .empty .empty) .empty) (.node 430776714 ⟨3,4,false,p1436,b1436⟩ .empty .empty)) (.node 773841198 ⟨3,4,false,p1471,b1471⟩ (.node 688075077 ⟨3,4,false,p1470,b1470⟩ .empty .empty) (.node 859607319 ⟨3,4,false,p1472,b1472⟩ .empty .empty))) (.node 1459970166 ⟨3,4,false,p1893,b1893⟩ (.node 1202671803 ⟨3,4,false,p1683,b1683⟩ (.node 1116905682 ⟨3,4,false,p1602,b1602⟩ .empty .empty) (.node 1288437924 ⟨3,4,false,p1764,b1764⟩ .empty .empty)) (.node 1631502408 ⟨3,4,false,p1895,b1895⟩ (.node 1545736287 ⟨3,4,false,p1894,b1894⟩ .empty .empty) (.node 1717268529 ⟨3,4,false,p1896,b1896⟩ .empty .empty))))
theorem b1432 : SubtreeBound4 4 4 false p1432 :=
  checkPartition4_sound d1432 _ _ _ _ (by decide +kernel)
noncomputable def p1897 : PartialMachine 4 := unpackPartial4 2335071
noncomputable def d1897 : SubtreeDB4 := (.node 51344283 ⟨3,3,false,p2402,b2402⟩ (.node 30923778 ⟨3,3,false,p2206,b2206⟩ (.node 18671475 ⟨3,3,false,p1980,b1980⟩ (.node 14587374 ⟨3,3,false,p1899,b1899⟩ (.node 10503273 ⟨3,3,false,p1898,b1898⟩ .empty .empty) .empty) (.node 22755576 ⟨3,4,false,p2061,b2061⟩ .empty .empty)) (.node 39091980 ⟨3,3,false,p2208,b2208⟩ (.node 35007879 ⟨3,3,false,p2207,b2207⟩ .empty .empty) (.node 43176081 ⟨3,4,false,p2289,b2289⟩ .empty .empty))) (.node 71764788 ⟨3,3,false,p2742,b2742⟩ (.node 59512485 ⟨3,3,false,p2484,b2484⟩ (.node 55428384 ⟨3,3,false,p2403,b2403⟩ .empty .empty) (.node 63596586 ⟨3,4,false,p2565,b2565⟩ .empty .empty)) (.node 79932990 ⟨3,3,false,p2744,b2744⟩ (.node 75848889 ⟨3,3,false,p2743,b2743⟩ .empty .empty) (.node 84017091 ⟨3,4,false,p2745,b2745⟩ .empty .empty))))
theorem b1897 : SubtreeBound4 4 3 false p1897 :=
  checkPartition4_sound d1897 _ _ _ _ (by decide +kernel)
noncomputable def p2858 : PartialMachine 4 := unpackPartial4 2529552
noncomputable def d2858 : SubtreeDB4 := (.node 2640684 ⟨3,3,false,p3155,b3155⟩ (.node 2594379 ⟨3,3,false,p2959,b2959⟩ (.node 2566596 ⟨3,3,false,p2861,b2861⟩ (.node 2557335 ⟨3,3,false,p2860,b2860⟩ (.node 2548074 ⟨3,3,false,p2859,b2859⟩ .empty .empty) .empty) (.node 2575857 ⟨3,4,false,p2862,b2862⟩ .empty .empty)) (.node 2612901 ⟨3,3,false,p2961,b2961⟩ (.node 2603640 ⟨3,3,false,p2960,b2960⟩ .empty .empty) (.node 2622162 ⟨3,4,false,p3042,b3042⟩ .empty .empty))) (.node 2686989 ⟨3,3,false,p3383,b3383⟩ (.node 2659206 ⟨3,3,false,p3237,b3237⟩ (.node 2649945 ⟨3,3,false,p3236,b3236⟩ .empty .empty) (.node 2668467 ⟨3,4,false,p3238,b3238⟩ .empty .empty)) (.node 2705511 ⟨3,3,false,p3385,b3385⟩ (.node 2696250 ⟨3,3,false,p3384,b3384⟩ .empty .empty) (.node 2714772 ⟨3,4,false,p3466,b3466⟩ .empty .empty))))
theorem b2858 : SubtreeBound4 4 3 false p2858 :=
  checkPartition4_sound d2858 _ _ _ _ (by decide +kernel)
noncomputable def p3627 : PartialMachine 4 := unpackPartial4 2724033
noncomputable def d3627 : SubtreeDB4 := (.node 51733245 ⟨3,3,false,p3908,b3908⟩ (.node 31312740 ⟨3,3,false,p3728,b3728⟩ (.node 19060437 ⟨3,3,false,p3630,b3630⟩ (.node 14976336 ⟨3,3,false,p3629,b3629⟩ (.node 10892235 ⟨3,3,false,p3628,b3628⟩ .empty .empty) .empty) (.node 23144538 ⟨3,4,false,p3631,b3631⟩ .empty .empty)) (.node 39480942 ⟨3,3,false,p3810,b3810⟩ (.node 35396841 ⟨3,3,false,p3729,b3729⟩ .empty .empty) (.node 43565043 ⟨3,4,false,p3811,b3811⟩ .empty .empty))) (.node 72153750 ⟨3,3,false,p4136,b4136⟩ (.node 59901447 ⟨3,3,false,p3990,b3990⟩ (.node 55817346 ⟨3,3,false,p3989,b3989⟩ .empty .empty) (.node 63985548 ⟨3,4,false,p3991,b3991⟩ .empty .empty)) (.node 80321952 ⟨3,3,false,p4218,b4218⟩ (.node 76237851 ⟨3,3,false,p4137,b4137⟩ .empty .empty) (.node 84406053 ⟨3,4,false,p4219,b4219⟩ .empty .empty))))
theorem b3627 : SubtreeBound4 4 3 false p3627 :=
  checkPartition4_sound d3627 _ _ _ _ (by decide +kernel)
noncomputable def p4380 : PartialMachine 4 := unpackPartial4 2918514
noncomputable def d4380 : SubtreeDB4 := (.node 21615981006 ⟨3,4,false,p4933,b4933⟩ (.node 12610538301 ⟨3,4,false,p4593,b4593⟩ (.node 7207272678 ⟨3,4,false,p4383,b4383⟩ (.node 5406184137 ⟨3,4,false,p4382,b4382⟩ (.node 3605095596 ⟨3,4,false,p4381,b4381⟩ .empty .empty) .empty) (.node 9008361219 ⟨3,4,false,p4512,b4512⟩ .empty .empty)) (.node 16212715383 ⟨3,4,false,p4739,b4739⟩ (.node 14411626842 ⟨3,4,false,p4594,b4594⟩ .empty .empty) (.node 18013803924 ⟨3,4,false,p4884,b4884⟩ .empty .empty))) (.node 30621423711 ⟨3,4,false,p5369,b5369⟩ (.node 25218158088 ⟨3,4,false,p5095,b5095⟩ (.node 23417069547 ⟨3,4,false,p5094,b5094⟩ .empty .empty) (.node 27019246629 ⟨3,4,false,p5240,b5240⟩ .empty .empty)) (.node 34223600793 ⟨3,4,false,p5483,b5483⟩ (.node 32422512252 ⟨3,4,false,p5370,b5370⟩ .empty .empty) (.node 36024689334 ⟨3,4,false,p5612,b5612⟩ .empty .empty))))
theorem b4380 : SubtreeBound4 4 4 false p4380 :=
  checkPartition4_sound d4380 _ _ _ _ (by decide +kernel)
noncomputable def p5728 : PartialMachine 4 := unpackPartial4 3890919
noncomputable def d5728 : SubtreeDB4 := (.node 1033084371 ⟨3,4,false,p6041,b6041⟩ (.node 604253766 ⟨3,4,false,p6037,b6037⟩ (.node 346955403 ⟨3,4,false,p5843,b5843⟩ (.node 261189282 ⟨3,4,false,p5730,b5730⟩ (.node 175423161 ⟨3,4,false,p5729,b5729⟩ .empty .empty) .empty) (.node 432721524 ⟨3,4,false,p5940,b5940⟩ .empty .empty)) (.node 775786008 ⟨3,4,false,p6039,b6039⟩ (.node 690019887 ⟨3,4,false,p6038,b6038⟩ .empty .empty) (.node 861552129 ⟨3,4,false,p6040,b6040⟩ .empty .empty))) (.node 1461914976 ⟨3,4,false,p6685,b6685⟩ (.node 1204616613 ⟨3,4,false,p6347,b6347⟩ (.node 1118850492 ⟨3,4,false,p6154,b6154⟩ .empty .empty) (.node 1290382734 ⟨3,4,false,p6524,b6524⟩ .empty .empty)) (.node 1633447218 ⟨3,4,false,p6687,b6687⟩ (.node 1547681097 ⟨3,4,false,p6686,b6686⟩ .empty .empty) (.node 1719213339 ⟨3,4,false,p6688,b6688⟩ .empty .empty))))
theorem b5728 : SubtreeBound4 4 4 false p5728 :=
  checkPartition4_sound d5728 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part096
