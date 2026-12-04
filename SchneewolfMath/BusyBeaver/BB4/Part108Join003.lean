import SchneewolfMath.BusyBeaver.BB4.Part108Join000
import SchneewolfMath.BusyBeaver.BB4.Part108Join001
import SchneewolfMath.BusyBeaver.BB4.Part108Join002
import SchneewolfMath.BusyBeaver.BB4.Part108Tree000
import SchneewolfMath.BusyBeaver.BB4.Part108Tree001
import SchneewolfMath.BusyBeaver.BB4.Part108Tree002
import SchneewolfMath.BusyBeaver.BB4.Part108Tree003
import SchneewolfMath.BusyBeaver.BB4.Part108Tree004
import SchneewolfMath.BusyBeaver.BB4.Part108Tree005
import SchneewolfMath.BusyBeaver.BB4.Part108Tree006
import SchneewolfMath.BusyBeaver.BB4.Part108Tree007
import SchneewolfMath.BusyBeaver.BB4.Part108Tree008
import SchneewolfMath.BusyBeaver.BB4.Part108Tree009
import SchneewolfMath.BusyBeaver.BB4.Part108Tree010
import SchneewolfMath.BusyBeaver.BB4.Part108Tree011
import SchneewolfMath.BusyBeaver.BB4.Part108Tree012
import SchneewolfMath.BusyBeaver.BB4.Part108Tree013
import SchneewolfMath.BusyBeaver.BB4.Part108Tree014
import SchneewolfMath.BusyBeaver.BB4.Part108Tree015
import SchneewolfMath.BusyBeaver.BB4.Part108Tree017
import SchneewolfMath.BusyBeaver.BB4.Part108Tree018
import SchneewolfMath.BusyBeaver.BB4.Part108Tree020
import SchneewolfMath.BusyBeaver.BB4.Part108Tree021
import SchneewolfMath.BusyBeaver.BB4.Part108Tree022
import SchneewolfMath.BusyBeaver.BB4.Part108Tree025
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part108
noncomputable def p1 : PartialMachine 4 := unpackPartial4 566262
noncomputable def d1 : SubtreeDB4 := (.node 566514 ⟨3,3,false,p74,b74⟩ (.node 566409 ⟨3,3,false,p54,b54⟩ (.node 566346 ⟨3,3,false,p4,b4⟩ (.node 566325 ⟨3,3,false,p3,b3⟩ (.node 566304 ⟨3,3,false,p2,b2⟩ .empty .empty) .empty) (.node 566367 ⟨3,4,false,p5,b5⟩ .empty .empty)) (.node 566451 ⟨3,3,false,p56,b56⟩ (.node 566430 ⟨3,3,false,p55,b55⟩ .empty .empty) (.node 566472 ⟨3,4,false,p57,b57⟩ .empty .empty))) (.node 566619 ⟨3,3,false,p286,b286⟩ (.node 566556 ⟨3,3,false,p156,b156⟩ (.node 566535 ⟨3,3,false,p155,b155⟩ .empty .empty) (.node 566577 ⟨3,4,false,p157,b157⟩ .empty .empty)) (.node 566661 ⟨3,3,false,p288,b288⟩ (.node 566640 ⟨3,3,false,p287,b287⟩ .empty .empty) (.node 566682 ⟨3,4,false,p289,b289⟩ .empty .empty))))
theorem b1 : SubtreeBound4 4 3 false p1 :=
  checkPartition4_sound d1 _ _ _ _ (by decide +kernel)
noncomputable def p403 : PartialMachine 4 := unpackPartial4 955224
noncomputable def d403 : SubtreeDB4 := (.node 49964436 ⟨3,3,false,p476,b476⟩ (.node 29543931 ⟨3,3,false,p456,b456⟩ (.node 17291628 ⟨3,3,false,p406,b406⟩ (.node 13207527 ⟨3,3,false,p405,b405⟩ (.node 9123426 ⟨3,3,false,p404,b404⟩ .empty .empty) .empty) (.node 21375729 ⟨3,4,false,p407,b407⟩ .empty .empty)) (.node 37712133 ⟨3,3,false,p458,b458⟩ (.node 33628032 ⟨3,3,false,p457,b457⟩ .empty .empty) (.node 41796234 ⟨3,4,false,p459,b459⟩ .empty .empty))) (.node 70384941 ⟨3,3,false,p688,b688⟩ (.node 58132638 ⟨3,3,false,p558,b558⟩ (.node 54048537 ⟨3,3,false,p557,b557⟩ .empty .empty) (.node 62216739 ⟨3,4,false,p559,b559⟩ .empty .empty)) (.node 78553143 ⟨3,3,false,p690,b690⟩ (.node 74469042 ⟨3,3,false,p689,b689⟩ .empty .empty) (.node 82637244 ⟨3,4,false,p691,b691⟩ .empty .empty))))
theorem b403 : SubtreeBound4 4 3 false p403 :=
  checkPartition4_sound d403 _ _ _ _ (by decide +kernel)
noncomputable def p788 : PartialMachine 4 := unpackPartial4 1149705
noncomputable def d788 : SubtreeDB4 := (.node 21614212197 ⟨3,4,false,p909,b909⟩ (.node 12608769492 ⟨3,4,false,p857,b857⟩ (.node 7205503869 ⟨3,4,false,p791,b791⟩ (.node 5404415328 ⟨3,4,false,p790,b790⟩ (.node 3603326787 ⟨3,4,false,p789,b789⟩ .empty .empty) .empty) (.node 9006592410 ⟨3,4,false,p840,b840⟩ .empty .empty)) (.node 16210946574 ⟨3,4,false,p859,b859⟩ (.node 14409858033 ⟨3,4,false,p858,b858⟩ .empty .empty) (.node 18012035115 ⟨3,4,false,p892,b892⟩ .empty .empty))) (.node 30619654902 ⟨3,4,false,p1233,b1233⟩ (.node 25216389279 ⟨3,4,false,p1039,b1039⟩ (.node 23415300738 ⟨3,4,false,p1038,b1038⟩ .empty .empty) (.node 27017477820 ⟨3,4,false,p1120,b1120⟩ .empty .empty)) (.node 34221831984 ⟨3,4,false,p1235,b1235⟩ (.node 32420743443 ⟨3,4,false,p1234,b1234⟩ .empty .empty) (.node 36022920525 ⟨3,4,false,p1236,b1236⟩ .empty .empty))))
theorem b788 : SubtreeBound4 4 4 false p788 :=
  checkPartition4_sound d788 _ _ _ _ (by decide +kernel)
noncomputable def p1336 : PartialMachine 4 := unpackPartial4 2122110
noncomputable def d1336 : SubtreeDB4 := (.node 1031315562 ⟨3,4,false,p1377,b1377⟩ (.node 602484957 ⟨3,4,false,p1373,b1373⟩ (.node 345186594 ⟨3,4,false,p1339,b1339⟩ (.node 259420473 ⟨3,4,false,p1338,b1338⟩ (.node 173654352 ⟨3,4,false,p1337,b1337⟩ .empty .empty) .empty) (.node 430952715 ⟨3,4,false,p1340,b1340⟩ .empty .empty)) (.node 774017199 ⟨3,4,false,p1375,b1375⟩ (.node 688251078 ⟨3,4,false,p1374,b1374⟩ .empty .empty) (.node 859783320 ⟨3,4,false,p1376,b1376⟩ .empty .empty))) (.node 1460146167 ⟨3,4,false,p1653,b1653⟩ (.node 1202847804 ⟨3,4,false,p1443,b1443⟩ (.node 1117081683 ⟨3,4,false,p1378,b1378⟩ .empty .empty) (.node 1288613925 ⟨3,4,false,p1508,b1508⟩ .empty .empty)) (.node 1631678409 ⟨3,4,false,p1655,b1655⟩ (.node 1545912288 ⟨3,4,false,p1654,b1654⟩ .empty .empty) (.node 1717444530 ⟨3,4,false,p1656,b1656⟩ .empty .empty))))
theorem b1336 : SubtreeBound4 4 4 false p1336 :=
  checkPartition4_sound d1336 _ _ _ _ (by decide +kernel)
noncomputable def p1657 : PartialMachine 4 := unpackPartial4 2511072
noncomputable def d1657 : SubtreeDB4 := (.node 2511324 ⟨3,3,false,p2066,b2066⟩ (.node 2511219 ⟨3,3,false,p1886,b1886⟩ (.node 2511156 ⟨3,3,false,p1660,b1660⟩ (.node 2511135 ⟨3,3,false,p1659,b1659⟩ (.node 2511114 ⟨3,3,false,p1658,b1658⟩ .empty .empty) .empty) (.node 2511177 ⟨3,4,false,p1741,b1741⟩ .empty .empty)) (.node 2511261 ⟨3,3,false,p1888,b1888⟩ (.node 2511240 ⟨3,3,false,p1887,b1887⟩ .empty .empty) (.node 2511282 ⟨3,4,false,p1969,b1969⟩ .empty .empty))) (.node 2511429 ⟨3,3,false,p2406,b2406⟩ (.node 2511366 ⟨3,3,false,p2148,b2148⟩ (.node 2511345 ⟨3,3,false,p2147,b2147⟩ .empty .empty) (.node 2511387 ⟨3,4,false,p2229,b2229⟩ .empty .empty)) (.node 2511471 ⟨3,3,false,p2408,b2408⟩ (.node 2511450 ⟨3,3,false,p2407,b2407⟩ .empty .empty) (.node 2511492 ⟨3,4,false,p2489,b2489⟩ .empty .empty))))
theorem b1657 : SubtreeBound4 4 3 false p1657 :=
  checkPartition4_sound d1657 _ _ _ _ (by decide +kernel)
noncomputable def p2634 : PartialMachine 4 := unpackPartial4 2705553
noncomputable def d2634 : SubtreeDB4 := (.node 51714765 ⟨3,3,false,p2899,b2899⟩ (.node 31294260 ⟨3,3,false,p2815,b2815⟩ (.node 19041957 ⟨3,3,false,p2717,b2717⟩ (.node 14957856 ⟨3,3,false,p2716,b2716⟩ (.node 10873755 ⟨3,3,false,p2635,b2635⟩ .empty .empty) .empty) (.node 23126058 ⟨3,4,false,p2718,b2718⟩ .empty .empty)) (.node 39462462 ⟨3,3,false,p2817,b2817⟩ (.node 35378361 ⟨3,3,false,p2816,b2816⟩ .empty .empty) (.node 43546563 ⟨3,4,false,p2818,b2818⟩ .empty .empty))) (.node 72135270 ⟨3,3,false,p3127,b3127⟩ (.node 59882967 ⟨3,3,false,p2981,b2981⟩ (.node 55798866 ⟨3,3,false,p2980,b2980⟩ .empty .empty) (.node 63967068 ⟨3,4,false,p2982,b2982⟩ .empty .empty)) (.node 80303472 ⟨3,3,false,p3129,b3129⟩ (.node 76219371 ⟨3,3,false,p3128,b3128⟩ .empty .empty) (.node 84387573 ⟨3,4,false,p3130,b3130⟩ .empty .empty))))
theorem b2634 : SubtreeBound4 4 3 false p2634 :=
  checkPartition4_sound d2634 _ _ _ _ (by decide +kernel)
noncomputable def p3243 : PartialMachine 4 := unpackPartial4 2900034
noncomputable def d3243 : SubtreeDB4 := (.node 51909246 ⟨3,3,false,p3508,b3508⟩ (.node 31488741 ⟨3,3,false,p3344,b3344⟩ (.node 19236438 ⟨3,3,false,p3246,b3246⟩ (.node 15152337 ⟨3,3,false,p3245,b3245⟩ (.node 11068236 ⟨3,3,false,p3244,b3244⟩ .empty .empty) .empty) (.node 23320539 ⟨3,4,false,p3247,b3247⟩ .empty .empty)) (.node 39656943 ⟨3,3,false,p3426,b3426⟩ (.node 35572842 ⟨3,3,false,p3425,b3425⟩ .empty .empty) (.node 43741044 ⟨3,4,false,p3427,b3427⟩ .empty .empty))) (.node 72329751 ⟨3,3,false,p3736,b3736⟩ (.node 60077448 ⟨3,3,false,p3590,b3590⟩ (.node 55993347 ⟨3,3,false,p3589,b3589⟩ .empty .empty) (.node 64161549 ⟨3,4,false,p3591,b3591⟩ .empty .empty)) (.node 80497953 ⟨3,3,false,p3818,b3818⟩ (.node 76413852 ⟨3,3,false,p3817,b3817⟩ .empty .empty) (.node 84582054 ⟨3,4,false,p3819,b3819⟩ .empty .empty))))
theorem b3243 : SubtreeBound4 4 3 false p3243 :=
  checkPartition4_sound d3243 _ _ _ _ (by decide +kernel)
noncomputable def p3980 : PartialMachine 4 := unpackPartial4 3094515
noncomputable def d3980 : SubtreeDB4 := (.node 21616157007 ⟨3,4,false,p4453,b4453⟩ (.node 12610714302 ⟨3,4,false,p4161,b4161⟩ (.node 7207448679 ⟨3,4,false,p3983,b3983⟩ (.node 5406360138 ⟨3,4,false,p3982,b3982⟩ (.node 3605271597 ⟨3,4,false,p3981,b3981⟩ .empty .empty) .empty) (.node 9008537220 ⟨3,4,false,p4112,b4112⟩ .empty .empty)) (.node 16212891384 ⟨3,4,false,p4291,b4291⟩ (.node 14411802843 ⟨3,4,false,p4290,b4290⟩ .empty .empty) (.node 18013979925 ⟨3,4,false,p4420,b4420⟩ .empty .empty))) (.node 30621599712 ⟨3,4,false,p4969,b4969⟩ (.node 25218334089 ⟨3,4,false,p4695,b4695⟩ (.node 23417245548 ⟨3,4,false,p4694,b4694⟩ .empty .empty) (.node 27019422630 ⟨3,4,false,p4840,b4840⟩ .empty .empty)) (.node 34223776794 ⟨3,4,false,p5099,b5099⟩ (.node 32422688253 ⟨3,4,false,p5098,b5098⟩ .empty .empty) (.node 36024865335 ⟨3,4,false,p5228,b5228⟩ .empty .empty))))
theorem b3980 : SubtreeBound4 4 4 false p3980 :=
  checkPartition4_sound d3980 _ _ _ _ (by decide +kernel)
noncomputable def p5344 : PartialMachine 4 := unpackPartial4 4066920
noncomputable def d5344 : SubtreeDB4 := (.node 1033260372 ⟨3,4,false,p5657,b5657⟩ (.node 604429767 ⟨3,4,false,p5653,b5653⟩ (.node 347131404 ⟨3,4,false,p5459,b5459⟩ (.node 261365283 ⟨3,4,false,p5458,b5458⟩ (.node 175599162 ⟨3,4,false,p5345,b5345⟩ .empty .empty) .empty) (.node 432897525 ⟨3,4,false,p5556,b5556⟩ .empty .empty)) (.node 775962009 ⟨3,4,false,p5655,b5655⟩ (.node 690195888 ⟨3,4,false,p5654,b5654⟩ .empty .empty) (.node 861728130 ⟨3,4,false,p5656,b5656⟩ .empty .empty))) (.node 1462090977 ⟨3,4,false,p6301,b6301⟩ (.node 1204792614 ⟨3,4,false,p5963,b5963⟩ (.node 1119026493 ⟨3,4,false,p5850,b5850⟩ .empty .empty) (.node 1290558735 ⟨3,4,false,p6140,b6140⟩ .empty .empty)) (.node 1633623219 ⟨3,4,false,p6303,b6303⟩ (.node 1547857098 ⟨3,4,false,p6302,b6302⟩ .empty .empty) (.node 1719389340 ⟨3,4,false,p6304,b6304⟩ .empty .empty))))
theorem b5344 : SubtreeBound4 4 4 false p5344 :=
  checkPartition4_sound d5344 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part108
