import SchneewolfMath.BusyBeaver.BB4.Part032Join000
import SchneewolfMath.BusyBeaver.BB4.Part032Join001
import SchneewolfMath.BusyBeaver.BB4.Part032Join002
import SchneewolfMath.BusyBeaver.BB4.Part032Tree000
import SchneewolfMath.BusyBeaver.BB4.Part032Tree001
import SchneewolfMath.BusyBeaver.BB4.Part032Tree002
import SchneewolfMath.BusyBeaver.BB4.Part032Tree003
import SchneewolfMath.BusyBeaver.BB4.Part032Tree004
import SchneewolfMath.BusyBeaver.BB4.Part032Tree005
import SchneewolfMath.BusyBeaver.BB4.Part032Tree006
import SchneewolfMath.BusyBeaver.BB4.Part032Tree009
import SchneewolfMath.BusyBeaver.BB4.Part032Tree010
import SchneewolfMath.BusyBeaver.BB4.Part032Tree013
import SchneewolfMath.BusyBeaver.BB4.Part032Tree015
import SchneewolfMath.BusyBeaver.BB4.Part032Tree016
import SchneewolfMath.BusyBeaver.BB4.Part032Tree017
import SchneewolfMath.BusyBeaver.BB4.Part032Tree019
import SchneewolfMath.BusyBeaver.BB4.Part032Tree020
import SchneewolfMath.BusyBeaver.BB4.Part032Tree021
import SchneewolfMath.BusyBeaver.BB4.Part032Tree022
import SchneewolfMath.BusyBeaver.BB4.Part032Tree024
import SchneewolfMath.BusyBeaver.BB4.Part032Tree026
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part032
noncomputable def p1 : PartialMachine 4 := unpackPartial4 174453434
noncomputable def d1 : SubtreeDB4 := (.node 223462646 ⟨3,4,false,p10,b10⟩ (.node 203042141 ⟨3,4,false,p6,b6⟩ (.node 190789838 ⟨3,4,false,p4,b4⟩ (.node 186705737 ⟨3,4,false,p3,b3⟩ (.node 182621636 ⟨3,4,false,p2,b2⟩ .empty .empty) .empty) (.node 194873939 ⟨3,4,false,p5,b5⟩ .empty .empty)) (.node 211210343 ⟨3,4,false,p8,b8⟩ (.node 207126242 ⟨3,4,false,p7,b7⟩ .empty .empty) (.node 215294444 ⟨3,4,false,p9,b9⟩ .empty .empty))) (.node 243883151 ⟨3,4,false,p78,b78⟩ (.node 231630848 ⟨3,4,false,p76,b76⟩ (.node 227546747 ⟨3,4,false,p75,b75⟩ .empty .empty) (.node 235714949 ⟨3,4,false,p77,b77⟩ .empty .empty)) (.node 252051353 ⟨3,4,false,p208,b208⟩ (.node 247967252 ⟨3,4,false,p79,b79⟩ .empty .empty) (.node 256135454 ⟨3,4,false,p353,b353⟩ .empty .empty))))
theorem b1 : SubtreeBound4 4 4 false p1 :=
  checkPartition4_sound d1 _ _ _ _ (by decide +kernel)
noncomputable def p421 : PartialMachine 4 := unpackPartial4 603284039
noncomputable def d421 : SubtreeDB4 := (.node 603284291 ⟨3,4,false,p430,b430⟩ (.node 603284186 ⟨3,4,false,p426,b426⟩ (.node 603284123 ⟨3,4,false,p424,b424⟩ (.node 603284102 ⟨3,4,false,p423,b423⟩ (.node 603284081 ⟨3,4,false,p422,b422⟩ .empty .empty) .empty) (.node 603284144 ⟨3,4,false,p425,b425⟩ .empty .empty)) (.node 603284228 ⟨3,4,false,p428,b428⟩ (.node 603284207 ⟨3,4,false,p427,b427⟩ .empty .empty) (.node 603284249 ⟨3,4,false,p429,b429⟩ .empty .empty))) (.node 603284396 ⟨3,4,false,p530,b530⟩ (.node 603284333 ⟨3,4,false,p528,b528⟩ (.node 603284312 ⟨3,4,false,p479,b479⟩ .empty .empty) (.node 603284354 ⟨3,4,false,p529,b529⟩ .empty .empty)) (.node 603284438 ⟨3,4,false,p532,b532⟩ (.node 603284417 ⟨3,4,false,p531,b531⟩ .empty .empty) (.node 603284459 ⟨3,4,false,p725,b725⟩ .empty .empty))))
theorem b421 : SubtreeBound4 4 4 false p421 :=
  checkPartition4_sound d421 _ _ _ _ (by decide +kernel)
noncomputable def p726 : PartialMachine 4 := unpackPartial4 689050160
noncomputable def d726 : SubtreeDB4 := (.node 689161292 ⟨3,4,false,p735,b735⟩ (.node 689114987 ⟨3,4,false,p731,b731⟩ (.node 689087204 ⟨3,4,false,p729,b729⟩ (.node 689077943 ⟨3,4,false,p728,b728⟩ (.node 689068682 ⟨3,4,false,p727,b727⟩ .empty .empty) .empty) (.node 689096465 ⟨3,4,false,p730,b730⟩ .empty .empty)) (.node 689133509 ⟨3,4,false,p733,b733⟩ (.node 689124248 ⟨3,4,false,p732,b732⟩ .empty .empty) (.node 689142770 ⟨3,4,false,p734,b734⟩ .empty .empty))) (.node 689207597 ⟨3,4,false,p771,b771⟩ (.node 689179814 ⟨3,4,false,p769,b769⟩ (.node 689170553 ⟨3,4,false,p736,b736⟩ .empty .empty) (.node 689189075 ⟨3,4,false,p770,b770⟩ .empty .empty)) (.node 689226119 ⟨3,4,false,p773,b773⟩ (.node 689216858 ⟨3,4,false,p772,b772⟩ .empty .empty) (.node 689235380 ⟨3,4,false,p966,b966⟩ .empty .empty))))
theorem b726 : SubtreeBound4 4 4 false p726 :=
  checkPartition4_sound d726 _ _ _ _ (by decide +kernel)
noncomputable def p967 : PartialMachine 4 := unpackPartial4 774816281
noncomputable def d967 : SubtreeDB4 := (.node 823825493 ⟨3,4,false,p976,b976⟩ (.node 803404988 ⟨3,4,false,p972,b972⟩ (.node 791152685 ⟨3,4,false,p970,b970⟩ (.node 787068584 ⟨3,4,false,p969,b969⟩ (.node 782984483 ⟨3,4,false,p968,b968⟩ .empty .empty) .empty) (.node 795236786 ⟨3,4,false,p971,b971⟩ .empty .empty)) (.node 811573190 ⟨3,4,false,p974,b974⟩ (.node 807489089 ⟨3,4,false,p973,b973⟩ .empty .empty) (.node 815657291 ⟨3,4,false,p975,b975⟩ .empty .empty))) (.node 844245998 ⟨3,4,false,p1012,b1012⟩ (.node 831993695 ⟨3,4,false,p1010,b1010⟩ (.node 827909594 ⟨3,4,false,p1009,b1009⟩ .empty .empty) (.node 836077796 ⟨3,4,false,p1011,b1011⟩ .empty .empty)) (.node 852414200 ⟨3,4,false,p1014,b1014⟩ (.node 848330099 ⟨3,4,false,p1013,b1013⟩ .empty .empty) (.node 856498301 ⟨3,4,false,p1143,b1143⟩ .empty .empty))))
theorem b967 : SubtreeBound4 4 4 false p967 :=
  checkPartition4_sound d967 _ _ _ _ (by decide +kernel)
noncomputable def p1144 : PartialMachine 4 := unpackPartial4 860582402
noncomputable def d1144 : SubtreeDB4 := (.node 22473644894 ⟨3,4,false,p1153,b1153⟩ (.node 13468202189 ⟨3,4,false,p1149,b1149⟩ (.node 8064936566 ⟨3,4,false,p1147,b1147⟩ (.node 6263848025 ⟨3,4,false,p1146,b1146⟩ (.node 4462759484 ⟨3,4,false,p1145,b1145⟩ .empty .empty) .empty) (.node 9866025107 ⟨3,4,false,p1148,b1148⟩ .empty .empty)) (.node 17070379271 ⟨3,4,false,p1151,b1151⟩ (.node 15269290730 ⟨3,4,false,p1150,b1150⟩ .empty .empty) (.node 18871467812 ⟨3,4,false,p1152,b1152⟩ .empty .empty))) (.node 31479087599 ⟨3,4,false,p1253,b1253⟩ (.node 26075821976 ⟨3,4,false,p1251,b1251⟩ (.node 24274733435 ⟨3,4,false,p1202,b1202⟩ .empty .empty) (.node 27876910517 ⟨3,4,false,p1252,b1252⟩ .empty .empty)) (.node 35081264681 ⟨3,4,false,p1255,b1255⟩ (.node 33280176140 ⟨3,4,false,p1254,b1254⟩ .empty .empty) (.node 36882353222 ⟨3,4,false,p1336,b1336⟩ .empty .empty))))
theorem b1144 : SubtreeBound4 4 4 false p1144 :=
  checkPartition4_sound d1144 _ _ _ _ (by decide +kernel)
noncomputable def p1337 : PartialMachine 4 := unpackPartial4 1032114644
noncomputable def d1337 : SubtreeDB4 := (.node 1032225776 ⟨3,4,false,p1618,b1618⟩ (.node 1032179471 ⟨3,4,false,p1406,b1406⟩ (.node 1032151688 ⟨3,4,false,p1404,b1404⟩ (.node 1032142427 ⟨3,4,false,p1403,b1403⟩ (.node 1032133166 ⟨3,4,false,p1338,b1338⟩ .empty .empty) .empty) (.node 1032160949 ⟨3,4,false,p1405,b1405⟩ .empty .empty)) (.node 1032197993 ⟨3,4,false,p1472,b1472⟩ (.node 1032188732 ⟨3,4,false,p1471,b1471⟩ .empty .empty) (.node 1032207254 ⟨3,4,false,p1537,b1537⟩ .empty .empty))) (.node 1032272081 ⟨3,4,false,p1718,b1718⟩ (.node 1032244298 ⟨3,4,false,p1716,b1716⟩ (.node 1032235037 ⟨3,4,false,p1619,b1619⟩ .empty .empty) (.node 1032253559 ⟨3,4,false,p1717,b1717⟩ .empty .empty)) (.node 1032290603 ⟨3,4,false,p2008,b2008⟩ (.node 1032281342 ⟨3,4,false,p1847,b1847⟩ .empty .empty) (.node 1032299864 ⟨3,4,false,p2185,b2185⟩ .empty .empty))))
theorem b1337 : SubtreeBound4 4 4 false p1337 :=
  checkPartition4_sound d1337 _ _ _ _ (by decide +kernel)
noncomputable def p2378 : PartialMachine 4 := unpackPartial4 1117880765
noncomputable def d2378 : SubtreeDB4 := (.node 1166889977 ⟨3,4,false,p2579,b2579⟩ (.node 1146469472 ⟨3,4,false,p2383,b2383⟩ (.node 1134217169 ⟨3,4,false,p2381,b2381⟩ (.node 1130133068 ⟨3,4,false,p2380,b2380⟩ (.node 1126048967 ⟨3,4,false,p2379,b2379⟩ .empty .empty) .empty) (.node 1138301270 ⟨3,4,false,p2382,b2382⟩ .empty .empty)) (.node 1154637674 ⟨3,4,false,p2513,b2513⟩ (.node 1150553573 ⟨3,4,false,p2464,b2464⟩ .empty .empty) (.node 1158721775 ⟨3,4,false,p2514,b2514⟩ .empty .empty))) (.node 1187310482 ⟨3,4,false,p2679,b2679⟩ (.node 1175058179 ⟨3,4,false,p2677,b2677⟩ (.node 1170974078 ⟨3,4,false,p2676,b2676⟩ .empty .empty) (.node 1179142280 ⟨3,4,false,p2678,b2678⟩ .empty .empty)) (.node 1195478684 ⟨3,4,false,p2969,b2969⟩ (.node 1191394583 ⟨3,4,false,p2840,b2840⟩ .empty .empty) (.node 1199562785 ⟨3,4,false,p3130,b3130⟩ .empty .empty))))
theorem b2378 : SubtreeBound4 4 4 false p2378 :=
  checkPartition4_sound d2378 _ _ _ _ (by decide +kernel)
noncomputable def p3325 : PartialMachine 4 := unpackPartial4 1460945249
noncomputable def d3325 : SubtreeDB4 := (.node 1460945501 ⟨3,4,false,p3494,b3494⟩ (.node 1460945396 ⟨3,4,false,p3490,b3490⟩ (.node 1460945333 ⟨3,4,false,p3376,b3376⟩ (.node 1460945312 ⟨3,4,false,p3327,b3327⟩ (.node 1460945291 ⟨3,4,false,p3326,b3326⟩ .empty .empty) .empty) (.node 1460945354 ⟨3,4,false,p3425,b3425⟩ .empty .empty)) (.node 1460945438 ⟨3,4,false,p3492,b3492⟩ (.node 1460945417 ⟨3,4,false,p3491,b3491⟩ .empty .empty) (.node 1460945459 ⟨3,4,false,p3493,b3493⟩ .empty .empty))) (.node 1460945606 ⟨3,4,false,p4010,b4010⟩ (.node 1460945543 ⟨3,4,false,p3736,b3736⟩ (.node 1460945522 ⟨3,4,false,p3607,b3607⟩ .empty .empty) (.node 1460945564 ⟨3,4,false,p3865,b3865⟩ .empty .empty)) (.node 1460945648 ⟨3,4,false,p4012,b4012⟩ (.node 1460945627 ⟨3,4,false,p4011,b4011⟩ .empty .empty) (.node 1460945669 ⟨3,4,false,p4221,b4221⟩ .empty .empty))))
theorem b3325 : SubtreeBound4 4 4 false p3325 :=
  checkPartition4_sound d3325 _ _ _ _ (by decide +kernel)
noncomputable def p4222 : PartialMachine 4 := unpackPartial4 1546711370
noncomputable def d4222 : SubtreeDB4 := (.node 1546822502 ⟨3,4,false,p4407,b4407⟩ (.node 1546776197 ⟨3,4,false,p4403,b4403⟩ (.node 1546748414 ⟨3,4,false,p4289,b4289⟩ (.node 1546739153 ⟨3,4,false,p4288,b4288⟩ (.node 1546729892 ⟨3,4,false,p4223,b4223⟩ .empty .empty) .empty) (.node 1546757675 ⟨3,4,false,p4338,b4338⟩ .empty .empty)) (.node 1546794719 ⟨3,4,false,p4405,b4405⟩ (.node 1546785458 ⟨3,4,false,p4404,b4404⟩ .empty .empty) (.node 1546803980 ⟨3,4,false,p4406,b4406⟩ .empty .empty))) (.node 1546868807 ⟨3,4,false,p4875,b4875⟩ (.node 1546841024 ⟨3,4,false,p4633,b4633⟩ (.node 1546831763 ⟨3,4,false,p4536,b4536⟩ .empty .empty) (.node 1546850285 ⟨3,4,false,p4746,b4746⟩ .empty .empty)) (.node 1546887329 ⟨3,4,false,p4877,b4877⟩ (.node 1546878068 ⟨3,4,false,p4876,b4876⟩ .empty .empty) (.node 1546896590 ⟨3,4,false,p5086,b5086⟩ .empty .empty))))
theorem b4222 : SubtreeBound4 4 4 false p4222 :=
  checkPartition4_sound d4222 _ _ _ _ (by decide +kernel)
noncomputable def p5087 : PartialMachine 4 := unpackPartial4 1632477491
noncomputable def d5087 : SubtreeDB4 := (.node 1681486703 ⟨3,4,false,p5400,b5400⟩ (.node 1661066198 ⟨3,4,false,p5300,b5300⟩ (.node 1648813895 ⟨3,4,false,p5266,b5266⟩ (.node 1644729794 ⟨3,4,false,p5185,b5185⟩ (.node 1640645693 ⟨3,4,false,p5088,b5088⟩ .empty .empty) .empty) (.node 1652897996 ⟨3,4,false,p5267,b5267⟩ .empty .empty)) (.node 1669234400 ⟨3,4,false,p5302,b5302⟩ (.node 1665150299 ⟨3,4,false,p5301,b5301⟩ .empty .empty) (.node 1673318501 ⟨3,4,false,p5303,b5303⟩ .empty .empty))) (.node 1701907208 ⟨3,4,false,p5756,b5756⟩ (.node 1689654905 ⟨3,4,false,p5658,b5658⟩ (.node 1685570804 ⟨3,4,false,p5561,b5561⟩ .empty .empty) (.node 1693739006 ⟨3,4,false,p5659,b5659⟩ .empty .empty)) (.node 1710075410 ⟨3,4,false,p5758,b5758⟩ (.node 1705991309 ⟨3,4,false,p5757,b5757⟩ .empty .empty) (.node 1714159511 ⟨3,4,false,p5903,b5903⟩ .empty .empty))))
theorem b5087 : SubtreeBound4 4 4 false p5087 :=
  checkPartition4_sound d5087 _ _ _ _ (by decide +kernel)
noncomputable def p6048 : PartialMachine 4 := unpackPartial4 1718243612
noncomputable def d6048 : SubtreeDB4 := (.node 23331306104 ⟨3,4,false,p6185,b6185⟩ (.node 14325863399 ⟨3,4,false,p6181,b6181⟩ (.node 8922597776 ⟨3,4,false,p6147,b6147⟩ (.node 7121509235 ⟨3,4,false,p6114,b6114⟩ (.node 5320420694 ⟨3,4,false,p6049,b6049⟩ .empty .empty) .empty) (.node 10723686317 ⟨3,4,false,p6180,b6180⟩ .empty .empty)) (.node 17928040481 ⟨3,4,false,p6183,b6183⟩ (.node 16126951940 ⟨3,4,false,p6182,b6182⟩ .empty .empty) (.node 19729129022 ⟨3,4,false,p6184,b6184⟩ .empty .empty))) (.node 32336748809 ⟨3,4,false,p6589,b6589⟩ (.node 26933483186 ⟨3,4,false,p6491,b6491⟩ (.node 25132394645 ⟨3,4,false,p6346,b6346⟩ .empty .empty) (.node 28734571727 ⟨3,4,false,p6588,b6588⟩ .empty .empty)) (.node 35938925891 ⟨3,4,false,p6591,b6591⟩ (.node 34137837350 ⟨3,4,false,p6590,b6590⟩ .empty .empty) (.node 37740014432 ⟨3,4,false,p6672,b6672⟩ .empty .empty))))
theorem b6048 : SubtreeBound4 4 4 false p6048 :=
  checkPartition4_sound d6048 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part032
