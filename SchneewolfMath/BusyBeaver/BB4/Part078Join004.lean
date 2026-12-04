import SchneewolfMath.BusyBeaver.BB4.Part078Join000
import SchneewolfMath.BusyBeaver.BB4.Part078Join001
import SchneewolfMath.BusyBeaver.BB4.Part078Join002
import SchneewolfMath.BusyBeaver.BB4.Part078Join003
import SchneewolfMath.BusyBeaver.BB4.Part078Tree000
import SchneewolfMath.BusyBeaver.BB4.Part078Tree001
import SchneewolfMath.BusyBeaver.BB4.Part078Tree002
import SchneewolfMath.BusyBeaver.BB4.Part078Tree003
import SchneewolfMath.BusyBeaver.BB4.Part078Tree004
import SchneewolfMath.BusyBeaver.BB4.Part078Tree005
import SchneewolfMath.BusyBeaver.BB4.Part078Tree006
import SchneewolfMath.BusyBeaver.BB4.Part078Tree007
import SchneewolfMath.BusyBeaver.BB4.Part078Tree008
import SchneewolfMath.BusyBeaver.BB4.Part078Tree009
import SchneewolfMath.BusyBeaver.BB4.Part078Tree010
import SchneewolfMath.BusyBeaver.BB4.Part078Tree012
import SchneewolfMath.BusyBeaver.BB4.Part078Tree013
import SchneewolfMath.BusyBeaver.BB4.Part078Tree014
import SchneewolfMath.BusyBeaver.BB4.Part078Tree015
import SchneewolfMath.BusyBeaver.BB4.Part078Tree017
import SchneewolfMath.BusyBeaver.BB4.Part078Tree018
import SchneewolfMath.BusyBeaver.BB4.Part078Tree021
import SchneewolfMath.BusyBeaver.BB4.Part078Tree022
import SchneewolfMath.BusyBeaver.BB4.Part078Tree023
import SchneewolfMath.BusyBeaver.BB4.Part078Tree024
import SchneewolfMath.BusyBeaver.BB4.Part078Tree025
import SchneewolfMath.BusyBeaver.BB4.Part078Tree026
import SchneewolfMath.BusyBeaver.BB4.Part078Tree028
import SchneewolfMath.BusyBeaver.BB4.Part078Tree029
import SchneewolfMath.BusyBeaver.BB4.Part078Tree030
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part078
noncomputable def p1 : PartialMachine 4 := unpackPartial4 10899323
noncomputable def d1 : SubtreeDB4 := (.node 10899575 ⟨3,3,false,p90,b90⟩ (.node 10899470 ⟨3,3,false,p38,b38⟩ (.node 10899407 ⟨3,3,false,p4,b4⟩ (.node 10899386 ⟨3,3,false,p3,b3⟩ (.node 10899365 ⟨3,3,false,p2,b2⟩ .empty .empty) .empty) (.node 10899428 ⟨3,4,false,p5,b5⟩ .empty .empty)) (.node 10899512 ⟨3,3,false,p40,b40⟩ (.node 10899491 ⟨3,3,false,p39,b39⟩ .empty .empty) (.node 10899533 ⟨3,4,false,p41,b41⟩ .empty .empty))) (.node 10899680 ⟨3,3,false,p286,b286⟩ (.node 10899617 ⟨3,3,false,p172,b172⟩ (.node 10899596 ⟨3,3,false,p171,b171⟩ .empty .empty) (.node 10899638 ⟨3,4,false,p173,b173⟩ .empty .empty)) (.node 10899722 ⟨3,3,false,p288,b288⟩ (.node 10899701 ⟨3,3,false,p287,b287⟩ .empty .empty) (.node 10899743 ⟨3,4,false,p289,b289⟩ .empty .empty))))
theorem b1 : SubtreeBound4 4 3 false p1 :=
  checkPartition4_sound d1 _ _ _ _ (by decide +kernel)
noncomputable def p404 : PartialMachine 4 := unpackPartial4 23151626
noncomputable def d404 : SubtreeDB4 := (.node 1052345078 ⟨3,4,false,p557,b557⟩ (.node 623514473 ⟨3,4,false,p409,b409⟩ (.node 366216110 ⟨3,4,false,p407,b407⟩ (.node 280449989 ⟨3,4,false,p406,b406⟩ (.node 194683868 ⟨3,4,false,p405,b405⟩ .empty .empty) .empty) (.node 451982231 ⟨3,4,false,p408,b408⟩ .empty .empty)) (.node 795046715 ⟨3,4,false,p523,b523⟩ (.node 709280594 ⟨3,4,false,p474,b474⟩ .empty .empty) (.node 880812836 ⟨3,4,false,p524,b524⟩ .empty .empty))) (.node 1481175683 ⟨3,4,false,p737,b737⟩ (.node 1223877320 ⟨3,4,false,p735,b735⟩ (.node 1138111199 ⟨3,4,false,p670,b670⟩ .empty .empty) (.node 1309643441 ⟨3,4,false,p736,b736⟩ .empty .empty)) (.node 1652707925 ⟨3,4,false,p947,b947⟩ (.node 1566941804 ⟨3,4,false,p818,b818⟩ .empty .empty) (.node 1738474046 ⟨3,4,false,p948,b948⟩ .empty .empty))))
theorem b404 : SubtreeBound4 4 4 false p404 :=
  checkPartition4_sound d404 _ _ _ _ (by decide +kernel)
noncomputable def p1029 : PartialMachine 4 := unpackPartial4 31319828
noncomputable def d1029 : SubtreeDB4 := (.node 31320080 ⟨3,3,false,p1102,b1102⟩ (.node 31319975 ⟨3,3,false,p1066,b1066⟩ (.node 31319912 ⟨3,3,false,p1032,b1032⟩ (.node 31319891 ⟨3,3,false,p1031,b1031⟩ (.node 31319870 ⟨3,3,false,p1030,b1030⟩ .empty .empty) .empty) (.node 31319933 ⟨3,4,false,p1033,b1033⟩ .empty .empty)) (.node 31320017 ⟨3,3,false,p1068,b1068⟩ (.node 31319996 ⟨3,3,false,p1067,b1067⟩ .empty .empty) (.node 31320038 ⟨3,4,false,p1069,b1069⟩ .empty .empty))) (.node 31320185 ⟨3,3,false,p1314,b1314⟩ (.node 31320122 ⟨3,3,false,p1184,b1184⟩ (.node 31320101 ⟨3,3,false,p1183,b1183⟩ .empty .empty) (.node 31320143 ⟨3,4,false,p1185,b1185⟩ .empty .empty)) (.node 31320227 ⟨3,3,false,p1316,b1316⟩ (.node 31320206 ⟨3,3,false,p1315,b1315⟩ .empty .empty) (.node 31320248 ⟨3,4,false,p1317,b1317⟩ .empty .empty))))
theorem b1029 : SubtreeBound4 4 3 false p1029 :=
  checkPartition4_sound d1029 _ _ _ _ (by decide +kernel)
noncomputable def p1430 : PartialMachine 4 := unpackPartial4 35403929
noncomputable def d1430 : SubtreeDB4 := (.node 35515061 ⟨3,3,false,p1471,b1471⟩ (.node 35468756 ⟨3,3,false,p1451,b1451⟩ (.node 35440973 ⟨3,3,false,p1433,b1433⟩ (.node 35431712 ⟨3,3,false,p1432,b1432⟩ (.node 35422451 ⟨3,3,false,p1431,b1431⟩ .empty .empty) .empty) (.node 35450234 ⟨3,4,false,p1434,b1434⟩ .empty .empty)) (.node 35487278 ⟨3,3,false,p1453,b1453⟩ (.node 35478017 ⟨3,3,false,p1452,b1452⟩ .empty .empty) (.node 35496539 ⟨3,4,false,p1454,b1454⟩ .empty .empty))) (.node 35561366 ⟨3,3,false,p1571,b1571⟩ (.node 35533583 ⟨3,3,false,p1473,b1473⟩ (.node 35524322 ⟨3,3,false,p1472,b1472⟩ .empty .empty) (.node 35542844 ⟨3,4,false,p1474,b1474⟩ .empty .empty)) (.node 35579888 ⟨3,3,false,p1573,b1573⟩ (.node 35570627 ⟨3,3,false,p1572,b1572⟩ .empty .empty) (.node 35589149 ⟨3,4,false,p1574,b1574⟩ .empty .empty))))
theorem b1430 : SubtreeBound4 4 3 false p1430 :=
  checkPartition4_sound d1430 _ _ _ _ (by decide +kernel)
noncomputable def p1688 : PartialMachine 4 := unpackPartial4 43572131
noncomputable def d1688 : SubtreeDB4 := (.node 21656634623 ⟨3,4,false,p1761,b1761⟩ (.node 12651191918 ⟨3,4,false,p1725,b1725⟩ (.node 7247926295 ⟨3,4,false,p1691,b1691⟩ (.node 5446837754 ⟨3,4,false,p1690,b1690⟩ (.node 3645749213 ⟨3,4,false,p1689,b1689⟩ .empty .empty) .empty) (.node 9049014836 ⟨3,4,false,p1692,b1692⟩ .empty .empty)) (.node 16253369000 ⟨3,4,false,p1727,b1727⟩ (.node 14452280459 ⟨3,4,false,p1726,b1726⟩ .empty .empty) (.node 18054457541 ⟨3,4,false,p1728,b1728⟩ .empty .empty))) (.node 30662077328 ⟨3,4,false,p2021,b2021⟩ (.node 25258811705 ⟨3,4,false,p1907,b1907⟩ (.node 23457723164 ⟨3,4,false,p1858,b1858⟩ .empty .empty) (.node 27059900246 ⟨3,4,false,p1908,b1908⟩ .empty .empty)) (.node 34264254410 ⟨3,4,false,p2023,b2023⟩ (.node 32463165869 ⟨3,4,false,p2022,b2022⟩ .empty .empty) (.node 36065342951 ⟨3,4,false,p2024,b2024⟩ .empty .empty))))
theorem b1688 : SubtreeBound4 4 4 false p1688 :=
  checkPartition4_sound d1688 _ _ _ _ (by decide +kernel)
noncomputable def p2105 : PartialMachine 4 := unpackPartial4 51740333
noncomputable def d2105 : SubtreeDB4 := (.node 51851465 ⟨3,3,false,p2498,b2498⟩ (.node 51805160 ⟨3,3,false,p2286,b2286⟩ (.node 51777377 ⟨3,3,false,p2188,b2188⟩ (.node 51768116 ⟨3,3,false,p2187,b2187⟩ (.node 51758855 ⟨3,3,false,p2106,b2106⟩ .empty .empty) .empty) (.node 51786638 ⟨3,4,false,p2189,b2189⟩ .empty .empty)) (.node 51823682 ⟨3,3,false,p2368,b2368⟩ (.node 51814421 ⟨3,3,false,p2367,b2367⟩ .empty .empty) (.node 51832943 ⟨3,4,false,p2369,b2369⟩ .empty .empty))) (.node 51897770 ⟨3,3,false,p2726,b2726⟩ (.node 51869987 ⟨3,3,false,p2580,b2580⟩ (.node 51860726 ⟨3,3,false,p2499,b2499⟩ .empty .empty) (.node 51879248 ⟨3,4,false,p2581,b2581⟩ .empty .empty)) (.node 51916292 ⟨3,3,false,p2888,b2888⟩ (.node 51907031 ⟨3,3,false,p2807,b2807⟩ .empty .empty) (.node 51925553 ⟨3,4,false,p2969,b2969⟩ .empty .empty))))
theorem b2105 : SubtreeBound4 4 3 false p2105 :=
  checkPartition4_sound d2105 _ _ _ _ (by decide +kernel)
noncomputable def p3162 : PartialMachine 4 := unpackPartial4 55824434
noncomputable def d3162 : SubtreeDB4 := (.node 55935566 ⟨3,3,false,p3491,b3491⟩ (.node 55889261 ⟨3,3,false,p3247,b3247⟩ (.node 55861478 ⟨3,3,false,p3165,b3165⟩ (.node 55852217 ⟨3,3,false,p3164,b3164⟩ (.node 55842956 ⟨3,3,false,p3163,b3163⟩ .empty .empty) .empty) (.node 55870739 ⟨3,4,false,p3166,b3166⟩ .empty .empty)) (.node 55907783 ⟨3,3,false,p3329,b3329⟩ (.node 55898522 ⟨3,3,false,p3328,b3328⟩ .empty .empty) (.node 55917044 ⟨3,4,false,p3330,b3330⟩ .empty .empty))) (.node 55981871 ⟨3,3,false,p3591,b3591⟩ (.node 55954088 ⟨3,3,false,p3493,b3493⟩ (.node 55944827 ⟨3,3,false,p3492,b3492⟩ .empty .empty) (.node 55963349 ⟨3,4,false,p3494,b3494⟩ .empty .empty)) (.node 56000393 ⟨3,3,false,p3673,b3673⟩ (.node 55991132 ⟨3,3,false,p3672,b3672⟩ .empty .empty) (.node 56009654 ⟨3,4,false,p3674,b3674⟩ .empty .empty))))
theorem b3162 : SubtreeBound4 4 3 false p3162 :=
  checkPartition4_sound d3162 _ _ _ _ (by decide +kernel)
noncomputable def p3868 : PartialMachine 4 := unpackPartial4 63992636
noncomputable def d3868 : SubtreeDB4 := (.node 1093186088 ⟨3,4,false,p4405,b4405⟩ (.node 664355483 ⟨3,4,false,p3985,b3985⟩ (.node 407057120 ⟨3,4,false,p3983,b3983⟩ (.node 321290999 ⟨3,4,false,p3982,b3982⟩ (.node 235524878 ⟨3,4,false,p3869,b3869⟩ .empty .empty) .empty) (.node 492823241 ⟨3,4,false,p3984,b3984⟩ .empty .empty)) (.node 835887725 ⟨3,4,false,p4307,b4307⟩ (.node 750121604 ⟨3,4,false,p4146,b4146⟩ .empty .empty) (.node 921653846 ⟨3,4,false,p4308,b4308⟩ .empty .empty))) (.node 1522016693 ⟨3,4,false,p4665,b4665⟩ (.node 1264718330 ⟨3,4,false,p4663,b4663⟩ (.node 1178952209 ⟨3,4,false,p4550,b4550⟩ .empty .empty) (.node 1350484451 ⟨3,4,false,p4664,b4664⟩ .empty .empty)) (.node 1693548935 ⟨3,4,false,p5067,b5067⟩ (.node 1607782814 ⟨3,4,false,p4858,b4858⟩ .empty .empty) (.node 1779315056 ⟨3,4,false,p5164,b5164⟩ .empty .empty))))
theorem b3868 : SubtreeBound4 4 4 false p3868 :=
  checkPartition4_sound d3868 _ _ _ _ (by decide +kernel)
noncomputable def p5309 : PartialMachine 4 := unpackPartial4 72160838
noncomputable def d5309 : SubtreeDB4 := (.node 72161090 ⟨3,3,false,p5590,b5590⟩ (.node 72160985 ⟨3,3,false,p5490,b5490⟩ (.node 72160922 ⟨3,3,false,p5392,b5392⟩ (.node 72160901 ⟨3,3,false,p5311,b5311⟩ (.node 72160880 ⟨3,3,false,p5310,b5310⟩ .empty .empty) .empty) (.node 72160943 ⟨3,4,false,p5393,b5393⟩ .empty .empty)) (.node 72161027 ⟨3,3,false,p5492,b5492⟩ (.node 72161006 ⟨3,3,false,p5491,b5491⟩ .empty .empty) (.node 72161048 ⟨3,4,false,p5493,b5493⟩ .empty .empty))) (.node 72161195 ⟨3,3,false,p5914,b5914⟩ (.node 72161132 ⟨3,3,false,p5752,b5752⟩ (.node 72161111 ⟨3,3,false,p5671,b5671⟩ .empty .empty) (.node 72161153 ⟨3,4,false,p5753,b5753⟩ .empty .empty)) (.node 72161237 ⟨3,3,false,p5916,b5916⟩ (.node 72161216 ⟨3,3,false,p5915,b5915⟩ .empty .empty) (.node 72161258 ⟨3,4,false,p5917,b5917⟩ .empty .empty))))
theorem b5309 : SubtreeBound4 4 3 false p5309 :=
  checkPartition4_sound d5309 _ _ _ _ (by decide +kernel)
noncomputable def p6030 : PartialMachine 4 := unpackPartial4 76244939
noncomputable def d6030 : SubtreeDB4 := (.node 76356071 ⟨3,3,false,p6295,b6295⟩ (.node 76309766 ⟨3,3,false,p6211,b6211⟩ (.node 76281983 ⟨3,3,false,p6113,b6113⟩ (.node 76272722 ⟨3,3,false,p6112,b6112⟩ (.node 76263461 ⟨3,3,false,p6031,b6031⟩ .empty .empty) .empty) (.node 76291244 ⟨3,4,false,p6114,b6114⟩ .empty .empty)) (.node 76328288 ⟨3,3,false,p6213,b6213⟩ (.node 76319027 ⟨3,3,false,p6212,b6212⟩ .empty .empty) (.node 76337549 ⟨3,4,false,p6214,b6214⟩ .empty .empty))) (.node 76402376 ⟨3,3,false,p6555,b6555⟩ (.node 76374593 ⟨3,3,false,p6377,b6377⟩ (.node 76365332 ⟨3,3,false,p6376,b6376⟩ .empty .empty) (.node 76383854 ⟨3,4,false,p6378,b6378⟩ .empty .empty)) (.node 76420898 ⟨3,3,false,p6557,b6557⟩ (.node 76411637 ⟨3,3,false,p6556,b6556⟩ .empty .empty) (.node 76430159 ⟨3,4,false,p6558,b6558⟩ .empty .empty))))
theorem b6030 : SubtreeBound4 4 3 false p6030 :=
  checkPartition4_sound d6030 _ _ _ _ (by decide +kernel)
noncomputable def p6672 : PartialMachine 4 := unpackPartial4 84413141
noncomputable def d6672 : SubtreeDB4 := (.node 21697475633 ⟨3,4,false,p7145,b7145⟩ (.node 12692032928 ⟨3,4,false,p7013,b7013⟩ (.node 7288767305 ⟨3,4,false,p6883,b6883⟩ (.node 5487678764 ⟨3,4,false,p6786,b6786⟩ (.node 3686590223 ⟨3,4,false,p6673,b6673⟩ .empty .empty) .empty) (.node 9089855846 ⟨3,4,false,p6964,b6964⟩ .empty .empty)) (.node 16294210010 ⟨3,4,false,p7015,b7015⟩ (.node 14493121469 ⟨3,4,false,p7014,b7014⟩ .empty .empty) (.node 18095298551 ⟨3,4,false,p7096,b7096⟩ .empty .empty))) (.node 30702918338 ⟨3,4,false,p7565,b7565⟩ (.node 25299652715 ⟨3,4,false,p7467,b7467⟩ (.node 23498564174 ⟨3,4,false,p7322,b7322⟩ .empty .empty) (.node 27100741256 ⟨3,4,false,p7468,b7468⟩ .empty .empty)) (.node 34305095420 ⟨3,4,false,p7567,b7567⟩ (.node 32504006879 ⟨3,4,false,p7566,b7566⟩ .empty .empty) (.node 36106183961 ⟨3,4,false,p7568,b7568⟩ .empty .empty))))
theorem b6672 : SubtreeBound4 4 4 false p6672 :=
  checkPartition4_sound d6672 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part078
