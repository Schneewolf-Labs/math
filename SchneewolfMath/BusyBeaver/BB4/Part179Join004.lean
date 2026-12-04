import SchneewolfMath.BusyBeaver.BB4.Part179Join000
import SchneewolfMath.BusyBeaver.BB4.Part179Join001
import SchneewolfMath.BusyBeaver.BB4.Part179Join002
import SchneewolfMath.BusyBeaver.BB4.Part179Join003
import SchneewolfMath.BusyBeaver.BB4.Part179Tree000
import SchneewolfMath.BusyBeaver.BB4.Part179Tree001
import SchneewolfMath.BusyBeaver.BB4.Part179Tree004
import SchneewolfMath.BusyBeaver.BB4.Part179Tree005
import SchneewolfMath.BusyBeaver.BB4.Part179Tree006
import SchneewolfMath.BusyBeaver.BB4.Part179Tree010
import SchneewolfMath.BusyBeaver.BB4.Part179Tree013
import SchneewolfMath.BusyBeaver.BB4.Part179Tree016
import SchneewolfMath.BusyBeaver.BB4.Part179Tree017
import SchneewolfMath.BusyBeaver.BB4.Part179Tree018
import SchneewolfMath.BusyBeaver.BB4.Part179Tree019
import SchneewolfMath.BusyBeaver.BB4.Part179Tree020
import SchneewolfMath.BusyBeaver.BB4.Part179Tree022
import SchneewolfMath.BusyBeaver.BB4.Part179Tree024
import SchneewolfMath.BusyBeaver.BB4.Part179Tree025
import SchneewolfMath.BusyBeaver.BB4.Part179Tree026
import SchneewolfMath.BusyBeaver.BB4.Part179Tree027
import SchneewolfMath.BusyBeaver.BB4.Part179Tree028
import SchneewolfMath.BusyBeaver.BB4.Part179Tree029
import SchneewolfMath.BusyBeaver.BB4.Part179Tree031
import SchneewolfMath.BusyBeaver.BB4.Part179Tree033
import SchneewolfMath.BusyBeaver.BB4.Part179Tree034
import SchneewolfMath.BusyBeaver.BB4.Part179Tree037
import SchneewolfMath.BusyBeaver.BB4.Part179Tree040
import SchneewolfMath.BusyBeaver.BB4.Part179Tree041
import SchneewolfMath.BusyBeaver.BB4.Part179Tree042
import SchneewolfMath.BusyBeaver.BB4.Part179Tree043
import SchneewolfMath.BusyBeaver.BB4.Part179Tree044
import SchneewolfMath.BusyBeaver.BB4.Part179Tree045
import SchneewolfMath.BusyBeaver.BB4.Part179Tree046
import SchneewolfMath.BusyBeaver.BB4.Part179Tree048
import SchneewolfMath.BusyBeaver.BB4.Part179Tree049
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part179
noncomputable def p2 : PartialMachine 4 := unpackPartial4 69435972
noncomputable def d2 : SubtreeDB4 := (.node 69547104 ⟨3,3,false,p619,b619⟩ (.node 69500799 ⟨3,3,false,p327,b327⟩ (.node 69473016 ⟨3,3,false,p85,b85⟩ (.node 69463755 ⟨3,3,false,p4,b4⟩ (.node 69454494 ⟨3,3,false,p3,b3⟩ .empty .empty) .empty) (.node 69482277 ⟨3,4,false,p166,b166⟩ .empty .empty)) (.node 69519321 ⟨3,3,false,p409,b409⟩ (.node 69510060 ⟨3,3,false,p328,b328⟩ .empty .empty) (.node 69528582 ⟨3,4,false,p490,b490⟩ .empty .empty))) (.node 69593409 ⟨3,3,false,p1055,b1055⟩ (.node 69565626 ⟨3,3,false,p781,b781⟩ (.node 69556365 ⟨3,3,false,p700,b700⟩ .empty .empty) (.node 69574887 ⟨3,4,false,p862,b862⟩ .empty .empty)) (.node 69611931 ⟨3,3,false,p1057,b1057⟩ (.node 69602670 ⟨3,3,false,p1056,b1056⟩ .empty .empty) (.node 69621192 ⟨3,4,false,p1138,b1138⟩ .empty .empty))))
theorem b2 : SubtreeBound4 4 3 false p2 :=
  checkPartition4_sound d2 _ _ _ _ (by decide +kernel)
noncomputable def p1284 : PartialMachine 4 := unpackPartial4 69436014
noncomputable def d1284 : SubtreeDB4 := (.node 21682498506 ⟨3,4,false,p2077,b2077⟩ (.node 12677055801 ⟨3,4,false,p1705,b1705⟩ (.node 7273790178 ⟨3,4,false,p1447,b1447⟩ (.node 5472701637 ⟨3,4,false,p1286,b1286⟩ (.node 3671613096 ⟨3,4,false,p1285,b1285⟩ .empty .empty) .empty) (.node 9074878719 ⟨3,4,false,p1560,b1560⟩ .empty .empty)) (.node 16279232883 ⟨3,4,false,p1819,b1819⟩ (.node 14478144342 ⟨3,4,false,p1706,b1706⟩ .empty .empty) (.node 18080321424 ⟨3,4,false,p1932,b1932⟩ .empty .empty))) (.node 30687941211 ⟨3,4,false,p2657,b2657⟩ (.node 25284675588 ⟨3,4,false,p2415,b2415⟩ (.node 23483587047 ⟨3,4,false,p2270,b2270⟩ .empty .empty) (.node 27085764129 ⟨3,4,false,p2528,b2528⟩ .empty .empty)) (.node 34290118293 ⟨3,4,false,p2659,b2659⟩ (.node 32489029752 ⟨3,4,false,p2658,b2658⟩ .empty .empty) (.node 36091206834 ⟨3,4,false,p2788,b2788⟩ .empty .empty))))
theorem b1284 : SubtreeBound4 4 4 false p1284 :=
  checkPartition4_sound d1284 _ _ _ _ (by decide +kernel)
noncomputable def p2902 : PartialMachine 4 := unpackPartial4 69436077
noncomputable def d2902 : SubtreeDB4 := (.node 71769849 ⟨3,3,false,p3631,b3631⟩ (.node 70797444 ⟨3,3,false,p3387,b3387⟩ (.node 70214001 ⟨3,3,false,p3065,b3065⟩ (.node 70019520 ⟨3,3,false,p2984,b2984⟩ (.node 69825039 ⟨3,3,false,p2903,b2903⟩ .empty .empty) .empty) (.node 70408482 ⟨3,4,false,p3146,b3146⟩ .empty .empty)) (.node 71186406 ⟨3,3,false,p3469,b3469⟩ (.node 70991925 ⟨3,3,false,p3388,b3388⟩ .empty .empty) (.node 71380887 ⟨3,4,false,p3470,b3470⟩ .empty .empty))) (.node 72742254 ⟨3,3,false,p4115,b4115⟩ (.node 72158811 ⟨3,3,false,p3793,b3793⟩ (.node 71964330 ⟨3,3,false,p3712,b3712⟩ .empty .empty) (.node 72353292 ⟨3,4,false,p3874,b3874⟩ .empty .empty)) (.node 73131216 ⟨3,3,false,p4197,b4197⟩ (.node 72936735 ⟨3,3,false,p4116,b4116⟩ .empty .empty) (.node 73325697 ⟨3,4,false,p4198,b4198⟩ .empty .empty))))
theorem b2902 : SubtreeBound4 4 3 false p2902 :=
  checkPartition4_sound d2902 _ _ _ _ (by decide +kernel)
noncomputable def p4359 : PartialMachine 4 := unpackPartial4 69436098
noncomputable def d4359 : SubtreeDB4 := (.node 71769870 ⟨3,3,false,p4688,b4688⟩ (.node 70797465 ⟨3,3,false,p4476,b4476⟩ (.node 70214022 ⟨3,3,false,p4362,b4362⟩ (.node 70019541 ⟨3,3,false,p4361,b4361⟩ (.node 69825060 ⟨3,3,false,p4360,b4360⟩ .empty .empty) .empty) (.node 70408503 ⟨3,4,false,p4363,b4363⟩ .empty .empty)) (.node 71186427 ⟨3,3,false,p4558,b4558⟩ (.node 70991946 ⟨3,3,false,p4477,b4477⟩ .empty .empty) (.node 71380908 ⟨3,4,false,p4559,b4559⟩ .empty .empty))) (.node 72742275 ⟨3,3,false,p4932,b4932⟩ (.node 72158832 ⟨3,3,false,p4770,b4770⟩ (.node 71964351 ⟨3,3,false,p4769,b4769⟩ .empty .empty) (.node 72353313 ⟨3,4,false,p4771,b4771⟩ .empty .empty)) (.node 73131237 ⟨3,3,false,p4934,b4934⟩ (.node 72936756 ⟨3,3,false,p4933,b4933⟩ .empty .empty) (.node 73325718 ⟨3,4,false,p4935,b4935⟩ .empty .empty))))
theorem b4359 : SubtreeBound4 4 3 false p4359 :=
  checkPartition4_sound d4359 _ _ _ _ (by decide +kernel)
noncomputable def p5032 : PartialMachine 4 := unpackPartial4 69436119
noncomputable def d5032 : SubtreeDB4 := (.node 1098629571 ⟨3,4,false,p5601,b5601⟩ (.node 669798966 ⟨3,4,false,p5293,b5293⟩ (.node 412500603 ⟨3,4,false,p5035,b5035⟩ (.node 326734482 ⟨3,4,false,p5034,b5034⟩ (.node 240968361 ⟨3,4,false,p5033,b5033⟩ .empty .empty) .empty) (.node 498266724 ⟨3,4,false,p5148,b5148⟩ .empty .empty)) (.node 841331208 ⟨3,4,false,p5503,b5503⟩ (.node 755565087 ⟨3,4,false,p5294,b5294⟩ .empty .empty) (.node 927097329 ⟨3,4,false,p5600,b5600⟩ .empty .empty))) (.node 1527460176 ⟨3,4,false,p6277,b6277⟩ (.node 1270161813 ⟨3,4,false,p5939,b5939⟩ (.node 1184395692 ⟨3,4,false,p5762,b5762⟩ .empty .empty) (.node 1355927934 ⟨3,4,false,p6148,b6148⟩ .empty .empty)) (.node 1698992418 ⟨3,4,false,p6279,b6279⟩ (.node 1613226297 ⟨3,4,false,p6278,b6278⟩ .empty .empty) (.node 1784758539 ⟨3,4,false,p6392,b6392⟩ .empty .empty))))
theorem b5032 : SubtreeBound4 4 4 false p5032 :=
  checkPartition4_sound d5032 _ _ _ _ (by decide +kernel)
noncomputable def p6393 : PartialMachine 4 := unpackPartial4 69436161
noncomputable def d6393 : SubtreeDB4 := (.node 69547293 ⟨3,3,false,p6930,b6930⟩ (.node 69500988 ⟨3,3,false,p6670,b6670⟩ (.node 69473205 ⟨3,3,false,p6476,b6476⟩ (.node 69463944 ⟨3,3,false,p6395,b6395⟩ (.node 69454683 ⟨3,3,false,p6394,b6394⟩ .empty .empty) .empty) (.node 69482466 ⟨3,4,false,p6477,b6477⟩ .empty .empty)) (.node 69519510 ⟨3,3,false,p6752,b6752⟩ (.node 69510249 ⟨3,3,false,p6671,b6671⟩ .empty .empty) (.node 69528771 ⟨3,4,false,p6753,b6753⟩ .empty .empty))) (.node 69593598 ⟨3,3,false,p7174,b7174⟩ (.node 69565815 ⟨3,3,false,p7012,b7012⟩ (.node 69556554 ⟨3,3,false,p6931,b6931⟩ .empty .empty) (.node 69575076 ⟨3,4,false,p7013,b7013⟩ .empty .empty)) (.node 69612120 ⟨3,3,false,p7176,b7176⟩ (.node 69602859 ⟨3,3,false,p7175,b7175⟩ .empty .empty) (.node 69621381 ⟨3,4,false,p7177,b7177⟩ .empty .empty))))
theorem b6393 : SubtreeBound4 4 3 false p6393 :=
  checkPartition4_sound d6393 _ _ _ _ (by decide +kernel)
noncomputable def p7322 : PartialMachine 4 := unpackPartial4 69436182
noncomputable def d7322 : SubtreeDB4 := (.node 69547314 ⟨3,3,false,p8067,b8067⟩ (.node 69501009 ⟨3,3,false,p7695,b7695⟩ (.node 69473226 ⟨3,3,false,p7405,b7405⟩ (.node 69463965 ⟨3,3,false,p7324,b7324⟩ (.node 69454704 ⟨3,3,false,p7323,b7323⟩ .empty .empty) .empty) (.node 69482487 ⟨3,4,false,p7486,b7486⟩ .empty .empty)) (.node 69519531 ⟨3,3,false,p7857,b7857⟩ (.node 69510270 ⟨3,3,false,p7776,b7776⟩ .empty .empty) (.node 69528792 ⟨3,4,false,p7858,b7858⟩ .empty .empty))) (.node 69593619 ⟨3,3,false,p8487,b8487⟩ (.node 69565836 ⟨3,3,false,p8229,b8229⟩ (.node 69556575 ⟨3,3,false,p8148,b8148⟩ .empty .empty) (.node 69575097 ⟨3,4,false,p8310,b8310⟩ .empty .empty)) (.node 69612141 ⟨3,3,false,p8489,b8489⟩ (.node 69602880 ⟨3,3,false,p8488,b8488⟩ .empty .empty) (.node 69621402 ⟨3,4,false,p8490,b8490⟩ .empty .empty))))
theorem b7322 : SubtreeBound4 4 3 false p7322 :=
  checkPartition4_sound d7322 _ _ _ _ (by decide +kernel)
noncomputable def p8668 : PartialMachine 4 := unpackPartial4 69436224
noncomputable def d8668 : SubtreeDB4 := (.node 21682498716 ⟨3,4,false,p9669,b9669⟩ (.node 12677056011 ⟨3,4,false,p9185,b9185⟩ (.node 7273790388 ⟨3,4,false,p8831,b8831⟩ (.node 5472701847 ⟨3,4,false,p8670,b8670⟩ (.node 3671613306 ⟨3,4,false,p8669,b8669⟩ .empty .empty) .empty) (.node 9074878929 ⟨3,4,false,p9008,b9008⟩ .empty .empty)) (.node 16279233093 ⟨3,4,false,p9523,b9523⟩ (.node 14478144552 ⟨3,4,false,p9314,b9314⟩ .empty .empty) (.node 18080321634 ⟨3,4,false,p9524,b9524⟩ .empty .empty))) (.node 30687941421 ⟨3,4,false,p10233,b10233⟩ (.node 25284675798 ⟨3,4,false,p9991,b9991⟩ (.node 23483587257 ⟨3,4,false,p9846,b9846⟩ .empty .empty) (.node 27085764339 ⟨3,4,false,p10104,b10104⟩ .empty .empty)) (.node 34290118503 ⟨3,4,false,p10395,b10395⟩ (.node 32489029962 ⟨3,4,false,p10234,b10234⟩ .empty .empty) (.node 36091207044 ⟨3,4,false,p10396,b10396⟩ .empty .empty))))
theorem b8668 : SubtreeBound4 4 4 false p8668 :=
  checkPartition4_sound d8668 _ _ _ _ (by decide +kernel)
noncomputable def p10495 : PartialMachine 4 := unpackPartial4 69436308
noncomputable def d10495 : SubtreeDB4 := (.node 71770080 ⟨3,3,false,p10904,b10904⟩ (.node 70797675 ⟨3,3,false,p10724,b10724⟩ (.node 70214232 ⟨3,3,false,p10578,b10578⟩ (.node 70019751 ⟨3,3,false,p10497,b10497⟩ (.node 69825270 ⟨3,3,false,p10496,b10496⟩ .empty .empty) .empty) (.node 70408713 ⟨3,4,false,p10579,b10579⟩ .empty .empty)) (.node 71186637 ⟨3,3,false,p10806,b10806⟩ (.node 70992156 ⟨3,3,false,p10725,b10725⟩ .empty .empty) (.node 71381118 ⟨3,4,false,p10807,b10807⟩ .empty .empty))) (.node 72742485 ⟨3,3,false,p11148,b11148⟩ (.node 72159042 ⟨3,3,false,p10986,b10986⟩ (.node 71964561 ⟨3,3,false,p10905,b10905⟩ .empty .empty) (.node 72353523 ⟨3,4,false,p10987,b10987⟩ .empty .empty)) (.node 73131447 ⟨3,3,false,p11150,b11150⟩ (.node 72936966 ⟨3,3,false,p11149,b11149⟩ .empty .empty) (.node 73325928 ⟨3,4,false,p11151,b11151⟩ .empty .empty))))
theorem b10495 : SubtreeBound4 4 3 false p10495 :=
  checkPartition4_sound d10495 _ _ _ _ (by decide +kernel)
noncomputable def p11248 : PartialMachine 4 := unpackPartial4 69436329
noncomputable def d11248 : SubtreeDB4 := (.node 1098629781 ⟨3,4,false,p11785,b11785⟩ (.node 669799176 ⟨3,4,false,p11493,b11493⟩ (.node 412500813 ⟨3,4,false,p11395,b11395⟩ (.node 326734692 ⟨3,4,false,p11250,b11250⟩ (.node 240968571 ⟨3,4,false,p11249,b11249⟩ .empty .empty) .empty) (.node 498266934 ⟨3,4,false,p11396,b11396⟩ .empty .empty)) (.node 841331418 ⟨3,4,false,p11703,b11703⟩ (.node 755565297 ⟨3,4,false,p11494,b11494⟩ .empty .empty) (.node 927097539 ⟨3,4,false,p11784,b11784⟩ .empty .empty))) (.node 1527460386 ⟨3,4,false,p12205,b12205⟩ (.node 1270162023 ⟨3,4,false,p12107,b12107⟩ (.node 1184395902 ⟨3,4,false,p11930,b11930⟩ .empty .empty) (.node 1355928144 ⟨3,4,false,p12108,b12108⟩ .empty .empty)) (.node 1698992628 ⟨3,4,false,p12207,b12207⟩ (.node 1613226507 ⟨3,4,false,p12206,b12206⟩ .empty .empty) (.node 1784758749 ⟨3,4,false,p12320,b12320⟩ .empty .empty))))
theorem b11248 : SubtreeBound4 4 4 false p11248 :=
  checkPartition4_sound d11248 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part179
