import SchneewolfMath.BusyBeaver.BB4.Part151Join000
import SchneewolfMath.BusyBeaver.BB4.Part151Join001
import SchneewolfMath.BusyBeaver.BB4.Part151Join002
import SchneewolfMath.BusyBeaver.BB4.Part151Join003
import SchneewolfMath.BusyBeaver.BB4.Part151Join004
import SchneewolfMath.BusyBeaver.BB4.Part151Tree000
import SchneewolfMath.BusyBeaver.BB4.Part151Tree001
import SchneewolfMath.BusyBeaver.BB4.Part151Tree003
import SchneewolfMath.BusyBeaver.BB4.Part151Tree004
import SchneewolfMath.BusyBeaver.BB4.Part151Tree006
import SchneewolfMath.BusyBeaver.BB4.Part151Tree008
import SchneewolfMath.BusyBeaver.BB4.Part151Tree009
import SchneewolfMath.BusyBeaver.BB4.Part151Tree010
import SchneewolfMath.BusyBeaver.BB4.Part151Tree011
import SchneewolfMath.BusyBeaver.BB4.Part151Tree012
import SchneewolfMath.BusyBeaver.BB4.Part151Tree015
import SchneewolfMath.BusyBeaver.BB4.Part151Tree016
import SchneewolfMath.BusyBeaver.BB4.Part151Tree018
import SchneewolfMath.BusyBeaver.BB4.Part151Tree019
import SchneewolfMath.BusyBeaver.BB4.Part151Tree021
import SchneewolfMath.BusyBeaver.BB4.Part151Tree024
import SchneewolfMath.BusyBeaver.BB4.Part151Tree027
import SchneewolfMath.BusyBeaver.BB4.Part151Tree028
import SchneewolfMath.BusyBeaver.BB4.Part151Tree029
import SchneewolfMath.BusyBeaver.BB4.Part151Tree032
import SchneewolfMath.BusyBeaver.BB4.Part151Tree033
import SchneewolfMath.BusyBeaver.BB4.Part151Tree034
import SchneewolfMath.BusyBeaver.BB4.Part151Tree037
import SchneewolfMath.BusyBeaver.BB4.Part151Tree040
import SchneewolfMath.BusyBeaver.BB4.Part151Tree043
import SchneewolfMath.BusyBeaver.BB4.Part151Tree045
import SchneewolfMath.BusyBeaver.BB4.Part151Tree046
import SchneewolfMath.BusyBeaver.BB4.Part151Tree047
import SchneewolfMath.BusyBeaver.BB4.Part151Tree048
import SchneewolfMath.BusyBeaver.BB4.Part151Tree049
import SchneewolfMath.BusyBeaver.BB4.Part151Tree050
import SchneewolfMath.BusyBeaver.BB4.Part151Tree053
import SchneewolfMath.BusyBeaver.BB4.Part151Tree054
import SchneewolfMath.BusyBeaver.BB4.Part151Tree055
import SchneewolfMath.BusyBeaver.BB4.Part151Tree056
import SchneewolfMath.BusyBeaver.BB4.Part151Tree057
import SchneewolfMath.BusyBeaver.BB4.Part151Tree059
import SchneewolfMath.BusyBeaver.BB4.Part151Tree061
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part151
noncomputable def p2 : PartialMachine 4 := unpackPartial4 589047
noncomputable def d2 : SubtreeDB4 := (.node 700179 ⟨3,3,false,p395,b395⟩ (.node 653874 ⟨3,3,false,p199,b199⟩ (.node 626091 ⟨3,3,false,p5,b5⟩ (.node 616830 ⟨3,3,false,p4,b4⟩ (.node 607569 ⟨3,3,false,p3,b3⟩ .empty .empty) .empty) (.node 635352 ⟨3,4,false,p86,b86⟩ .empty .empty)) (.node 672396 ⟨3,3,false,p201,b201⟩ (.node 663135 ⟨3,3,false,p200,b200⟩ .empty .empty) (.node 681657 ⟨3,4,false,p202,b202⟩ .empty .empty))) (.node 746484 ⟨3,3,false,p623,b623⟩ (.node 718701 ⟨3,3,false,p397,b397⟩ (.node 709440 ⟨3,3,false,p396,b396⟩ .empty .empty) (.node 727962 ⟨3,4,false,p478,b478⟩ .empty .empty)) (.node 765006 ⟨3,3,false,p785,b785⟩ (.node 755745 ⟨3,3,false,p704,b704⟩ .empty .empty) (.node 774267 ⟨3,4,false,p786,b786⟩ .empty .empty))))
theorem b2 : SubtreeBound4 4 3 false p2 :=
  checkPartition4_sound d2 _ _ _ _ (by decide +kernel)
noncomputable def p1028 : PartialMachine 4 := unpackPartial4 978009
noncomputable def d1028 : SubtreeDB4 := (.node 1030171461 ⟨3,4,false,p1709,b1709⟩ (.node 601340856 ⟨3,4,false,p1177,b1177⟩ (.node 344042493 ⟨3,4,false,p1175,b1175⟩ (.node 258276372 ⟨3,4,false,p1030,b1030⟩ (.node 172510251 ⟨3,4,false,p1029,b1029⟩ .empty .empty) .empty) (.node 429808614 ⟨3,4,false,p1176,b1176⟩ .empty .empty)) (.node 772873098 ⟨3,4,false,p1563,b1563⟩ (.node 687106977 ⟨3,4,false,p1370,b1370⟩ .empty .empty) (.node 858639219 ⟨3,4,false,p1564,b1564⟩ .empty .empty))) (.node 1459002066 ⟨3,4,false,p2081,b2081⟩ (.node 1201703703 ⟨3,4,false,p2079,b2079⟩ (.node 1115937582 ⟨3,4,false,p1886,b1886⟩ .empty .empty) (.node 1287469824 ⟨3,4,false,p2080,b2080⟩ .empty .empty)) (.node 1630534308 ⟨3,4,false,p2307,b2307⟩ (.node 1544768187 ⟨3,4,false,p2306,b2306⟩ .empty .empty) (.node 1716300429 ⟨3,4,false,p2468,b2468⟩ .empty .empty))))
theorem b1028 : SubtreeBound4 4 4 false p1028 :=
  checkPartition4_sound d1028 _ _ _ _ (by decide +kernel)
noncomputable def p2678 : PartialMachine 4 := unpackPartial4 1561452
noncomputable def d2678 : SubtreeDB4 := (.node 1672584 ⟨3,3,false,p3247,b3247⟩ (.node 1626279 ⟨3,3,false,p2955,b2955⟩ (.node 1598496 ⟨3,3,false,p2681,b2681⟩ (.node 1589235 ⟨3,3,false,p2680,b2680⟩ (.node 1579974 ⟨3,3,false,p2679,b2679⟩ .empty .empty) .empty) (.node 1607757 ⟨3,4,false,p2762,b2762⟩ .empty .empty)) (.node 1644801 ⟨3,3,false,p2957,b2957⟩ (.node 1635540 ⟨3,3,false,p2956,b2956⟩ .empty .empty) (.node 1654062 ⟨3,4,false,p3038,b3038⟩ .empty .empty))) (.node 1718889 ⟨3,3,false,p3427,b3427⟩ (.node 1691106 ⟨3,3,false,p3249,b3249⟩ (.node 1681845 ⟨3,3,false,p3248,b3248⟩ .empty .empty) (.node 1700367 ⟨3,4,false,p3250,b3250⟩ .empty .empty)) (.node 1737411 ⟨3,3,false,p3589,b3589⟩ (.node 1728150 ⟨3,3,false,p3508,b3508⟩ .empty .empty) (.node 1746672 ⟨3,4,false,p3670,b3670⟩ .empty .empty))))
theorem b2678 : SubtreeBound4 4 3 false p2678 :=
  checkPartition4_sound d2678 _ _ _ _ (by decide +kernel)
noncomputable def p3895 : PartialMachine 4 := unpackPartial4 1755933
noncomputable def d3895 : SubtreeDB4 := (.node 50765145 ⟨3,3,false,p4368,b4368⟩ (.node 30344640 ⟨3,3,false,p4124,b4124⟩ (.node 18092337 ⟨3,3,false,p3978,b3978⟩ (.node 14008236 ⟨3,3,false,p3897,b3897⟩ (.node 9924135 ⟨3,3,false,p3896,b3896⟩ .empty .empty) .empty) (.node 22176438 ⟨3,4,false,p3979,b3979⟩ .empty .empty)) (.node 38512842 ⟨3,3,false,p4206,b4206⟩ (.node 34428741 ⟨3,3,false,p4125,b4125⟩ .empty .empty) (.node 42596943 ⟨3,4,false,p4207,b4207⟩ .empty .empty))) (.node 71185650 ⟨3,3,false,p4676,b4676⟩ (.node 58933347 ⟨3,3,false,p4530,b4530⟩ (.node 54849246 ⟨3,3,false,p4449,b4449⟩ .empty .empty) (.node 63017448 ⟨3,4,false,p4531,b4531⟩ .empty .empty)) (.node 79353852 ⟨3,3,false,p4758,b4758⟩ (.node 75269751 ⟨3,3,false,p4677,b4677⟩ .empty .empty) (.node 83437953 ⟨3,4,false,p4759,b4759⟩ .empty .empty))))
theorem b3895 : SubtreeBound4 4 3 false p3895 :=
  checkPartition4_sound d3895 _ _ _ _ (by decide +kernel)
noncomputable def p4936 : PartialMachine 4 := unpackPartial4 1950414
noncomputable def d4936 : SubtreeDB4 := (.node 21615012906 ⟨3,4,false,p5825,b5825⟩ (.node 12609570201 ⟨3,4,false,p5357,b5357⟩ (.node 7206304578 ⟨3,4,false,p5083,b5083⟩ (.node 5405216037 ⟨3,4,false,p4938,b4938⟩ (.node 3604127496 ⟨3,4,false,p4937,b4937⟩ .empty .empty) .empty) (.node 9007393119 ⟨3,4,false,p5244,b5244⟩ .empty .empty)) (.node 16211747283 ⟨3,4,false,p5519,b5519⟩ (.node 14410658742 ⟨3,4,false,p5358,b5358⟩ .empty .empty) (.node 18012835824 ⟨3,4,false,p5728,b5728⟩ .empty .empty))) (.node 30620455611 ⟨3,4,false,p6229,b6229⟩ (.node 25217189988 ⟨3,4,false,p6083,b6083⟩ (.node 23416101447 ⟨3,4,false,p5970,b5970⟩ .empty .empty) (.node 27018278529 ⟨3,4,false,p6084,b6084⟩ .empty .empty)) (.node 34222632693 ⟨3,4,false,p6551,b6551⟩ (.node 32421544152 ⟨3,4,false,p6406,b6406⟩ .empty .empty) (.node 36023721234 ⟨3,4,false,p6744,b6744⟩ .empty .empty))))
theorem b4936 : SubtreeBound4 4 4 false p4936 :=
  checkPartition4_sound d4936 _ _ _ _ (by decide +kernel)
noncomputable def p6905 : PartialMachine 4 := unpackPartial4 2339376
noncomputable def d6905 : SubtreeDB4 := (.node 2450508 ⟨3,3,false,p7362,b7362⟩ (.node 2404203 ⟨3,3,false,p7086,b7086⟩ (.node 2376420 ⟨3,3,false,p6908,b6908⟩ (.node 2367159 ⟨3,3,false,p6907,b6907⟩ (.node 2357898 ⟨3,3,false,p6906,b6906⟩ .empty .empty) .empty) (.node 2385681 ⟨3,4,false,p6989,b6989⟩ .empty .empty)) (.node 2422725 ⟨3,3,false,p7088,b7088⟩ (.node 2413464 ⟨3,3,false,p7087,b7087⟩ .empty .empty) (.node 2431986 ⟨3,4,false,p7169,b7169⟩ .empty .empty))) (.node 2496813 ⟨3,3,false,p7590,b7590⟩ (.node 2469030 ⟨3,3,false,p7364,b7364⟩ (.node 2459769 ⟨3,3,false,p7363,b7363⟩ .empty .empty) (.node 2478291 ⟨3,4,false,p7445,b7445⟩ .empty .empty)) (.node 2515335 ⟨3,3,false,p7752,b7752⟩ (.node 2506074 ⟨3,3,false,p7671,b7671⟩ .empty .empty) (.node 2524596 ⟨3,4,false,p7833,b7833⟩ .empty .empty))))
theorem b6905 : SubtreeBound4 4 3 false p6905 :=
  checkPartition4_sound d6905 _ _ _ _ (by decide +kernel)
noncomputable def p8090 : PartialMachine 4 := unpackPartial4 2533857
noncomputable def d8090 : SubtreeDB4 := (.node 2644989 ⟨3,3,false,p8547,b8547⟩ (.node 2598684 ⟨3,3,false,p8287,b8287⟩ (.node 2570901 ⟨3,3,false,p8093,b8093⟩ (.node 2561640 ⟨3,3,false,p8092,b8092⟩ (.node 2552379 ⟨3,3,false,p8091,b8091⟩ .empty .empty) .empty) (.node 2580162 ⟨3,4,false,p8174,b8174⟩ .empty .empty)) (.node 2617206 ⟨3,3,false,p8289,b8289⟩ (.node 2607945 ⟨3,3,false,p8288,b8288⟩ .empty .empty) (.node 2626467 ⟨3,4,false,p8370,b8370⟩ .empty .empty))) (.node 2691294 ⟨3,3,false,p8775,b8775⟩ (.node 2663511 ⟨3,3,false,p8549,b8549⟩ (.node 2654250 ⟨3,3,false,p8548,b8548⟩ .empty .empty) (.node 2672772 ⟨3,4,false,p8630,b8630⟩ .empty .empty)) (.node 2709816 ⟨3,3,false,p8937,b8937⟩ (.node 2700555 ⟨3,3,false,p8856,b8856⟩ .empty .empty) (.node 2719077 ⟨3,4,false,p9018,b9018⟩ .empty .empty))))
theorem b8090 : SubtreeBound4 4 3 false p8090 :=
  checkPartition4_sound d8090 _ _ _ _ (by decide +kernel)
noncomputable def p9260 : PartialMachine 4 := unpackPartial4 2922819
noncomputable def d9260 : SubtreeDB4 := (.node 1032116271 ⟨3,4,false,p9829,b9829⟩ (.node 603285666 ⟨3,4,false,p9409,b9409⟩ (.node 345987303 ⟨3,4,false,p9407,b9407⟩ (.node 260221182 ⟨3,4,false,p9262,b9262⟩ (.node 174455061 ⟨3,4,false,p9261,b9261⟩ .empty .empty) .empty) (.node 431753424 ⟨3,4,false,p9408,b9408⟩ .empty .empty)) (.node 774817908 ⟨3,4,false,p9539,b9539⟩ (.node 689051787 ⟨3,4,false,p9410,b9410⟩ .empty .empty) (.node 860584029 ⟨3,4,false,p9684,b9684⟩ .empty .empty))) (.node 1460946876 ⟨3,4,false,p10217,b10217⟩ (.node 1203648513 ⟨3,4,false,p10215,b10215⟩ (.node 1117882392 ⟨3,4,false,p10022,b10022⟩ .empty .empty) (.node 1289414634 ⟨3,4,false,p10216,b10216⟩ .empty .empty)) (.node 1632479118 ⟨3,4,false,p10571,b10571⟩ (.node 1546712997 ⟨3,4,false,p10378,b10378⟩ .empty .empty) (.node 1718245239 ⟨3,4,false,p10748,b10748⟩ .empty .empty))))
theorem b9260 : SubtreeBound4 4 4 false p9260 :=
  checkPartition4_sound d9260 _ _ _ _ (by decide +kernel)
noncomputable def p10909 : PartialMachine 4 := unpackPartial4 3311781
noncomputable def d10909 : SubtreeDB4 := (.node 52320993 ⟨3,3,false,p11526,b11526⟩ (.node 31900488 ⟨3,3,false,p11234,b11234⟩ (.node 19648185 ⟨3,3,false,p10992,b10992⟩ (.node 15564084 ⟨3,3,false,p10911,b10911⟩ (.node 11479983 ⟨3,3,false,p10910,b10910⟩ .empty .empty) .empty) (.node 23732286 ⟨3,4,false,p11073,b11073⟩ .empty .empty)) (.node 40068690 ⟨3,3,false,p11316,b11316⟩ (.node 35984589 ⟨3,3,false,p11235,b11235⟩ .empty .empty) (.node 44152791 ⟨3,4,false,p11317,b11317⟩ .empty .empty))) (.node 72741498 ⟨3,3,false,p11850,b11850⟩ (.node 60489195 ⟨3,3,false,p11688,b11688⟩ (.node 56405094 ⟨3,3,false,p11607,b11607⟩ .empty .empty) (.node 64573296 ⟨3,4,false,p11689,b11689⟩ .empty .empty)) (.node 80909700 ⟨3,3,false,p11932,b11932⟩ (.node 76825599 ⟨3,3,false,p11851,b11851⟩ .empty .empty) (.node 84993801 ⟨3,4,false,p11933,b11933⟩ .empty .empty))))
theorem b10909 : SubtreeBound4 4 3 false p10909 :=
  checkPartition4_sound d10909 _ _ _ _ (by decide +kernel)
noncomputable def p12126 : PartialMachine 4 := unpackPartial4 3506262
noncomputable def d12126 : SubtreeDB4 := (.node 3617394 ⟨3,3,false,p12599,b12599⟩ (.node 3571089 ⟨3,3,false,p12323,b12323⟩ (.node 3543306 ⟨3,3,false,p12129,b12129⟩ (.node 3534045 ⟨3,3,false,p12128,b12128⟩ (.node 3524784 ⟨3,3,false,p12127,b12127⟩ .empty .empty) .empty) (.node 3552567 ⟨3,4,false,p12210,b12210⟩ .empty .empty)) (.node 3589611 ⟨3,3,false,p12325,b12325⟩ (.node 3580350 ⟨3,3,false,p12324,b12324⟩ .empty .empty) (.node 3598872 ⟨3,4,false,p12406,b12406⟩ .empty .empty))) (.node 3663699 ⟨3,3,false,p12827,b12827⟩ (.node 3635916 ⟨3,3,false,p12601,b12601⟩ (.node 3626655 ⟨3,3,false,p12600,b12600⟩ .empty .empty) (.node 3645177 ⟨3,4,false,p12682,b12682⟩ .empty .empty)) (.node 3682221 ⟨3,3,false,p12989,b12989⟩ (.node 3672960 ⟨3,3,false,p12908,b12908⟩ .empty .empty) (.node 3691482 ⟨3,4,false,p13070,b13070⟩ .empty .empty))))
theorem b12126 : SubtreeBound4 4 3 false p12126 :=
  checkPartition4_sound d12126 _ _ _ _ (by decide +kernel)
noncomputable def p13295 : PartialMachine 4 := unpackPartial4 3700743
noncomputable def d13295 : SubtreeDB4 := (.node 52709955 ⟨3,3,false,p13768,b13768⟩ (.node 32289450 ⟨3,3,false,p13556,b13556⟩ (.node 20037147 ⟨3,3,false,p13378,b13378⟩ (.node 15953046 ⟨3,3,false,p13297,b13297⟩ (.node 11868945 ⟨3,3,false,p13296,b13296⟩ .empty .empty) .empty) (.node 24121248 ⟨3,4,false,p13379,b13379⟩ .empty .empty)) (.node 40457652 ⟨3,3,false,p13638,b13638⟩ (.node 36373551 ⟨3,3,false,p13557,b13557⟩ .empty .empty) (.node 44541753 ⟨3,4,false,p13639,b13639⟩ .empty .empty))) (.node 73130460 ⟨3,3,false,p14060,b14060⟩ (.node 60878157 ⟨3,3,false,p13850,b13850⟩ (.node 56794056 ⟨3,3,false,p13769,b13769⟩ .empty .empty) (.node 64962258 ⟨3,4,false,p13851,b13851⟩ .empty .empty)) (.node 81298662 ⟨3,3,false,p14142,b14142⟩ (.node 77214561 ⟨3,3,false,p14061,b14061⟩ .empty .empty) (.node 85382763 ⟨3,4,false,p14143,b14143⟩ .empty .empty))))
theorem b13295 : SubtreeBound4 4 3 false p13295 :=
  checkPartition4_sound d13295 _ _ _ _ (by decide +kernel)
noncomputable def p14320 : PartialMachine 4 := unpackPartial4 3895224
noncomputable def d14320 : SubtreeDB4 := (.node 21616957716 ⟨3,4,false,p15321,b15321⟩ (.node 12611515011 ⟨3,4,false,p14837,b14837⟩ (.node 7208249388 ⟨3,4,false,p14467,b14467⟩ (.node 5407160847 ⟨3,4,false,p14322,b14322⟩ (.node 3606072306 ⟨3,4,false,p14321,b14321⟩ .empty .empty) .empty) (.node 9009337929 ⟨3,4,false,p14692,b14692⟩ .empty .empty)) (.node 16213692093 ⟨3,4,false,p15031,b15031⟩ (.node 14412603552 ⟨3,4,false,p14838,b14838⟩ .empty .empty) (.node 18014780634 ⟨3,4,false,p15208,b15208⟩ .empty .empty))) (.node 30622400421 ⟨3,4,false,p15789,b15789⟩ (.node 25219134798 ⟨3,4,false,p15451,b15451⟩ (.node 23418046257 ⟨3,4,false,p15322,b15322⟩ .empty .empty) (.node 27020223339 ⟨3,4,false,p15628,b15628⟩ .empty .empty)) (.node 34224577503 ⟨3,4,false,p16159,b16159⟩ (.node 32423488962 ⟨3,4,false,p15966,b15966⟩ .empty .empty) (.node 36025666044 ⟨3,4,false,p16352,b16352⟩ .empty .empty))))
theorem b14320 : SubtreeBound4 4 4 false p14320 :=
  checkPartition4_sound d14320 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part151
