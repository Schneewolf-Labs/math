import SchneewolfMath.BusyBeaver.BB4.Part117Join000
import SchneewolfMath.BusyBeaver.BB4.Part117Join001
import SchneewolfMath.BusyBeaver.BB4.Part117Join002
import SchneewolfMath.BusyBeaver.BB4.Part117Join003
import SchneewolfMath.BusyBeaver.BB4.Part117Join004
import SchneewolfMath.BusyBeaver.BB4.Part117Tree000
import SchneewolfMath.BusyBeaver.BB4.Part117Tree001
import SchneewolfMath.BusyBeaver.BB4.Part117Tree002
import SchneewolfMath.BusyBeaver.BB4.Part117Tree003
import SchneewolfMath.BusyBeaver.BB4.Part117Tree004
import SchneewolfMath.BusyBeaver.BB4.Part117Tree005
import SchneewolfMath.BusyBeaver.BB4.Part117Tree006
import SchneewolfMath.BusyBeaver.BB4.Part117Tree007
import SchneewolfMath.BusyBeaver.BB4.Part117Tree008
import SchneewolfMath.BusyBeaver.BB4.Part117Tree010
import SchneewolfMath.BusyBeaver.BB4.Part117Tree012
import SchneewolfMath.BusyBeaver.BB4.Part117Tree013
import SchneewolfMath.BusyBeaver.BB4.Part117Tree015
import SchneewolfMath.BusyBeaver.BB4.Part117Tree016
import SchneewolfMath.BusyBeaver.BB4.Part117Tree017
import SchneewolfMath.BusyBeaver.BB4.Part117Tree018
import SchneewolfMath.BusyBeaver.BB4.Part117Tree019
import SchneewolfMath.BusyBeaver.BB4.Part117Tree021
import SchneewolfMath.BusyBeaver.BB4.Part117Tree023
import SchneewolfMath.BusyBeaver.BB4.Part117Tree024
import SchneewolfMath.BusyBeaver.BB4.Part117Tree025
import SchneewolfMath.BusyBeaver.BB4.Part117Tree026
import SchneewolfMath.BusyBeaver.BB4.Part117Tree027
import SchneewolfMath.BusyBeaver.BB4.Part117Tree028
import SchneewolfMath.BusyBeaver.BB4.Part117Tree029
import SchneewolfMath.BusyBeaver.BB4.Part117Tree030
import SchneewolfMath.BusyBeaver.BB4.Part117Tree033
import SchneewolfMath.BusyBeaver.BB4.Part117Tree035
import SchneewolfMath.BusyBeaver.BB4.Part117Tree036
import SchneewolfMath.BusyBeaver.BB4.Part117Tree037
import SchneewolfMath.BusyBeaver.BB4.Part117Tree038
import SchneewolfMath.BusyBeaver.BB4.Part117Tree039
import SchneewolfMath.BusyBeaver.BB4.Part117Tree040
import SchneewolfMath.BusyBeaver.BB4.Part117Tree041
import SchneewolfMath.BusyBeaver.BB4.Part117Tree042
import SchneewolfMath.BusyBeaver.BB4.Part117Tree043
import SchneewolfMath.BusyBeaver.BB4.Part117Tree044
import SchneewolfMath.BusyBeaver.BB4.Part117Tree045
import SchneewolfMath.BusyBeaver.BB4.Part117Tree048
import SchneewolfMath.BusyBeaver.BB4.Part117Tree050
import SchneewolfMath.BusyBeaver.BB4.Part117Tree051
import SchneewolfMath.BusyBeaver.BB4.Part117Tree052
import SchneewolfMath.BusyBeaver.BB4.Part117Tree057
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part117
noncomputable def p1 : PartialMachine 4 := unpackPartial4 49029516
noncomputable def d1 : SubtreeDB4 := (.node 49029768 ⟨3,3,false,p618,b618⟩ (.node 49029663 ⟨3,3,false,p310,b310⟩ (.node 49029600 ⟨3,3,false,p84,b84⟩ (.node 49029579 ⟨3,3,false,p3,b3⟩ (.node 49029558 ⟨3,3,false,p2,b2⟩ .empty .empty) .empty) (.node 49029621 ⟨3,4,false,p165,b165⟩ .empty .empty)) (.node 49029705 ⟨3,3,false,p392,b392⟩ (.node 49029684 ⟨3,3,false,p311,b311⟩ .empty .empty) (.node 49029726 ⟨3,4,false,p473,b473⟩ .empty .empty))) (.node 49029873 ⟨3,3,false,p910,b910⟩ (.node 49029810 ⟨3,3,false,p700,b700⟩ (.node 49029789 ⟨3,3,false,p619,b619⟩ .empty .empty) (.node 49029831 ⟨3,4,false,p781,b781⟩ .empty .empty)) (.node 49029915 ⟨3,3,false,p912,b912⟩ (.node 49029894 ⟨3,3,false,p911,b911⟩ .empty .empty) (.node 49029936 ⟨3,4,false,p993,b993⟩ .empty .empty))))
theorem b1 : SubtreeBound4 4 3 false p1 :=
  checkPartition4_sound d1 _ _ _ _ (by decide +kernel)
noncomputable def p1138 : PartialMachine 4 := unpackPartial4 49038777
noncomputable def d1138 : SubtreeDB4 := (.node 51372549 ⟨3,3,false,p1243,b1243⟩ (.node 50400144 ⟨3,3,false,p1191,b1191⟩ (.node 49816701 ⟨3,3,false,p1141,b1141⟩ (.node 49622220 ⟨3,3,false,p1140,b1140⟩ (.node 49427739 ⟨3,3,false,p1139,b1139⟩ .empty .empty) .empty) (.node 50011182 ⟨3,4,false,p1142,b1142⟩ .empty .empty)) (.node 50789106 ⟨3,3,false,p1193,b1193⟩ (.node 50594625 ⟨3,3,false,p1192,b1192⟩ .empty .empty) (.node 50983587 ⟨3,4,false,p1194,b1194⟩ .empty .empty))) (.node 52344954 ⟨3,3,false,p1343,b1343⟩ (.node 51761511 ⟨3,3,false,p1245,b1245⟩ (.node 51567030 ⟨3,3,false,p1244,b1244⟩ .empty .empty) (.node 51955992 ⟨3,4,false,p1246,b1246⟩ .empty .empty)) (.node 52733916 ⟨3,3,false,p1425,b1425⟩ (.node 52539435 ⟨3,3,false,p1424,b1424⟩ .empty .empty) (.node 52928397 ⟨3,4,false,p1426,b1426⟩ .empty .empty))))
theorem b1138 : SubtreeBound4 4 3 false p1138 :=
  checkPartition4_sound d1138 _ _ _ _ (by decide +kernel)
noncomputable def p1540 : PartialMachine 4 := unpackPartial4 49057299
noncomputable def d1540 : SubtreeDB4 := (.node 21662119791 ⟨3,4,false,p2221,b2221⟩ (.node 12656677086 ⟨3,4,false,p1881,b1881⟩ (.node 7253411463 ⟨3,4,false,p1639,b1639⟩ (.node 5452322922 ⟨3,4,false,p1542,b1542⟩ (.node 3651234381 ⟨3,4,false,p1541,b1541⟩ .empty .empty) .empty) (.node 9054500004 ⟨3,4,false,p1736,b1736⟩ .empty .empty)) (.node 16258854168 ⟨3,4,false,p1979,b1979⟩ (.node 14457765627 ⟨3,4,false,p1882,b1882⟩ .empty .empty) (.node 18059942709 ⟨3,4,false,p2076,b2076⟩ .empty .empty))) (.node 30667562496 ⟨3,4,false,p2593,b2593⟩ (.node 25264296873 ⟨3,4,false,p2335,b2335⟩ (.node 23463208332 ⟨3,4,false,p2222,b2222⟩ .empty .empty) (.node 27065385414 ⟨3,4,false,p2448,b2448⟩ .empty .empty)) (.node 34269739578 ⟨3,4,false,p2723,b2723⟩ (.node 32468651037 ⟨3,4,false,p2722,b2722⟩ .empty .empty) (.node 36070828119 ⟨3,4,false,p2884,b2884⟩ .empty .empty))))
theorem b1540 : SubtreeBound4 4 4 false p1540 :=
  checkPartition4_sound d1540 _ _ _ _ (by decide +kernel)
noncomputable def p3046 : PartialMachine 4 := unpackPartial4 49085082
noncomputable def d3046 : SubtreeDB4 := (.node 51418854 ⟨3,3,false,p3423,b3423⟩ (.node 50446449 ⟨3,3,false,p3323,b3323⟩ (.node 49863006 ⟨3,3,false,p3129,b3129⟩ (.node 49668525 ⟨3,3,false,p3128,b3128⟩ (.node 49474044 ⟨3,3,false,p3047,b3047⟩ .empty .empty) .empty) (.node 50057487 ⟨3,4,false,p3130,b3130⟩ .empty .empty)) (.node 50835411 ⟨3,3,false,p3325,b3325⟩ (.node 50640930 ⟨3,3,false,p3324,b3324⟩ .empty .empty) (.node 51029892 ⟨3,4,false,p3326,b3326⟩ .empty .empty))) (.node 52391259 ⟨3,3,false,p3731,b3731⟩ (.node 51807816 ⟨3,3,false,p3505,b3505⟩ (.node 51613335 ⟨3,3,false,p3504,b3504⟩ .empty .empty) (.node 52002297 ⟨3,4,false,p3506,b3506⟩ .empty .empty)) (.node 52780221 ⟨3,3,false,p3893,b3893⟩ (.node 52585740 ⟨3,3,false,p3812,b3812⟩ .empty .empty) (.node 52974702 ⟨3,4,false,p3894,b3894⟩ .empty .empty))))
theorem b3046 : SubtreeBound4 4 3 false p3046 :=
  checkPartition4_sound d3046 _ _ _ _ (by decide +kernel)
noncomputable def p4039 : PartialMachine 4 := unpackPartial4 49094343
noncomputable def d4039 : SubtreeDB4 := (.node 51428115 ⟨3,3,false,p4384,b4384⟩ (.node 50455710 ⟨3,3,false,p4284,b4284⟩ (.node 49872267 ⟨3,3,false,p4122,b4122⟩ (.node 49677786 ⟨3,3,false,p4121,b4121⟩ (.node 49483305 ⟨3,3,false,p4040,b4040⟩ .empty .empty) .empty) (.node 50066748 ⟨3,4,false,p4123,b4123⟩ .empty .empty)) (.node 50844672 ⟨3,3,false,p4286,b4286⟩ (.node 50650191 ⟨3,3,false,p4285,b4285⟩ .empty .empty) (.node 51039153 ⟨3,4,false,p4287,b4287⟩ .empty .empty))) (.node 52400520 ⟨3,3,false,p4644,b4644⟩ (.node 51817077 ⟨3,3,false,p4386,b4386⟩ (.node 51622596 ⟨3,3,false,p4385,b4385⟩ .empty .empty) (.node 52011558 ⟨3,4,false,p4467,b4467⟩ .empty .empty)) (.node 52789482 ⟨3,3,false,p4726,b4726⟩ (.node 52595001 ⟨3,3,false,p4725,b4725⟩ .empty .empty) (.node 52983963 ⟨3,4,false,p4727,b4727⟩ .empty .empty))))
theorem b4039 : SubtreeBound4 4 3 false p4039 :=
  checkPartition4_sound d4039 _ _ _ _ (by decide +kernel)
noncomputable def p4840 : PartialMachine 4 := unpackPartial4 49103604
noncomputable def d4840 : SubtreeDB4 := (.node 1078297056 ⟨3,4,false,p5425,b5425⟩ (.node 649466451 ⟨3,4,false,p5277,b5277⟩ (.node 392168088 ⟨3,4,false,p4971,b4971⟩ (.node 306401967 ⟨3,4,false,p4970,b4970⟩ (.node 220635846 ⟨3,4,false,p4841,b4841⟩ .empty .empty) .empty) (.node 477934209 ⟨3,4,false,p5132,b5132⟩ .empty .empty)) (.node 820998693 ⟨3,4,false,p5359,b5359⟩ (.node 735232572 ⟨3,4,false,p5278,b5278⟩ .empty .empty) (.node 906764814 ⟨3,4,false,p5424,b5424⟩ .empty .empty))) (.node 1507127661 ⟨3,4,false,p5797,b5797⟩ (.node 1249829298 ⟨3,4,false,p5427,b5427⟩ (.node 1164063177 ⟨3,4,false,p5426,b5426⟩ .empty .empty) (.node 1335595419 ⟨3,4,false,p5620,b5620⟩ .empty .empty)) (.node 1678659903 ⟨3,4,false,p5927,b5927⟩ (.node 1592893782 ⟨3,4,false,p5926,b5926⟩ .empty .empty) (.node 1764426024 ⟨3,4,false,p6072,b6072⟩ .empty .empty))))
theorem b4840 : SubtreeBound4 4 4 false p4840 :=
  checkPartition4_sound d4840 _ _ _ _ (by decide +kernel)
noncomputable def p6073 : PartialMachine 4 := unpackPartial4 49122126
noncomputable def d6073 : SubtreeDB4 := (.node 49122378 ⟨3,3,false,p6610,b6610⟩ (.node 49122273 ⟨3,3,false,p6414,b6414⟩ (.node 49122210 ⟨3,3,false,p6156,b6156⟩ (.node 49122189 ⟨3,3,false,p6075,b6075⟩ (.node 49122168 ⟨3,3,false,p6074,b6074⟩ .empty .empty) .empty) (.node 49122231 ⟨3,4,false,p6237,b6237⟩ .empty .empty)) (.node 49122315 ⟨3,3,false,p6416,b6416⟩ (.node 49122294 ⟨3,3,false,p6415,b6415⟩ .empty .empty) (.node 49122336 ⟨3,4,false,p6417,b6417⟩ .empty .empty))) (.node 49122483 ⟨3,3,false,p6902,b6902⟩ (.node 49122420 ⟨3,3,false,p6692,b6692⟩ (.node 49122399 ⟨3,3,false,p6611,b6611⟩ .empty .empty) (.node 49122441 ⟨3,4,false,p6773,b6773⟩ .empty .empty)) (.node 49122525 ⟨3,3,false,p6904,b6904⟩ (.node 49122504 ⟨3,3,false,p6903,b6903⟩ .empty .empty) (.node 49122546 ⟨3,4,false,p6905,b6905⟩ .empty .empty))))
theorem b6073 : SubtreeBound4 4 3 false p6073 :=
  checkPartition4_sound d6073 _ _ _ _ (by decide +kernel)
noncomputable def p7050 : PartialMachine 4 := unpackPartial4 49131387
noncomputable def d7050 : SubtreeDB4 := (.node 51465159 ⟨3,3,false,p7251,b7251⟩ (.node 50492754 ⟨3,3,false,p7135,b7135⟩ (.node 49909311 ⟨3,3,false,p7053,b7053⟩ (.node 49714830 ⟨3,3,false,p7052,b7052⟩ (.node 49520349 ⟨3,3,false,p7051,b7051⟩ .empty .empty) .empty) (.node 50103792 ⟨3,4,false,p7054,b7054⟩ .empty .empty)) (.node 50881716 ⟨3,3,false,p7137,b7137⟩ (.node 50687235 ⟨3,3,false,p7136,b7136⟩ .empty .empty) (.node 51076197 ⟨3,4,false,p7138,b7138⟩ .empty .empty))) (.node 52437564 ⟨3,3,false,p7351,b7351⟩ (.node 51854121 ⟨3,3,false,p7253,b7253⟩ (.node 51659640 ⟨3,3,false,p7252,b7252⟩ .empty .empty) (.node 52048602 ⟨3,4,false,p7254,b7254⟩ .empty .empty)) (.node 52826526 ⟨3,3,false,p7353,b7353⟩ (.node 52632045 ⟨3,3,false,p7352,b7352⟩ .empty .empty) (.node 53021007 ⟨3,4,false,p7434,b7434⟩ .empty .empty))))
theorem b7050 : SubtreeBound4 4 3 false p7050 :=
  checkPartition4_sound d7050 _ _ _ _ (by decide +kernel)
noncomputable def p7596 : PartialMachine 4 := unpackPartial4 49149909
noncomputable def d7596 : SubtreeDB4 := (.node 21662212401 ⟨3,4,false,p8453,b8453⟩ (.node 12656769696 ⟨3,4,false,p7953,b7953⟩ (.node 7253504073 ⟨3,4,false,p7711,b7711⟩ (.node 5452415532 ⟨3,4,false,p7598,b7598⟩ (.node 3651326991 ⟨3,4,false,p7597,b7597⟩ .empty .empty) .empty) (.node 9054592614 ⟨3,4,false,p7808,b7808⟩ .empty .empty)) (.node 16258946778 ⟨3,4,false,p8307,b8307⟩ (.node 14457858237 ⟨3,4,false,p8146,b8146⟩ .empty .empty) (.node 18060035319 ⟨3,4,false,p8308,b8308⟩ .empty .empty))) (.node 30667655106 ⟨3,4,false,p8809,b8809⟩ (.node 25264389483 ⟨3,4,false,p8567,b8567⟩ (.node 23463300942 ⟨3,4,false,p8454,b8454⟩ .empty .empty) (.node 27065478024 ⟨3,4,false,p8680,b8680⟩ .empty .empty)) (.node 34269832188 ⟨3,4,false,p8955,b8955⟩ (.node 32468743647 ⟨3,4,false,p8954,b8954⟩ .empty .empty) (.node 36070920729 ⟨3,4,false,p9116,b9116⟩ .empty .empty))))
theorem b7596 : SubtreeBound4 4 4 false p7596 :=
  checkPartition4_sound d7596 _ _ _ _ (by decide +kernel)
noncomputable def p9277 : PartialMachine 4 := unpackPartial4 49168431
noncomputable def d9277 : SubtreeDB4 := (.node 49168683 ⟨3,3,false,p9638,b9638⟩ (.node 49168578 ⟨3,3,false,p9474,b9474⟩ (.node 49168515 ⟨3,3,false,p9280,b9280⟩ (.node 49168494 ⟨3,3,false,p9279,b9279⟩ (.node 49168473 ⟨3,3,false,p9278,b9278⟩ .empty .empty) .empty) (.node 49168536 ⟨3,4,false,p9281,b9281⟩ .empty .empty)) (.node 49168620 ⟨3,3,false,p9476,b9476⟩ (.node 49168599 ⟨3,3,false,p9475,b9475⟩ .empty .empty) (.node 49168641 ⟨3,4,false,p9477,b9477⟩ .empty .empty))) (.node 49168788 ⟨3,3,false,p9946,b9946⟩ (.node 49168725 ⟨3,3,false,p9640,b9640⟩ (.node 49168704 ⟨3,3,false,p9639,b9639⟩ .empty .empty) (.node 49168746 ⟨3,4,false,p9721,b9721⟩ .empty .empty)) (.node 49168830 ⟨3,3,false,p9948,b9948⟩ (.node 49168809 ⟨3,3,false,p9947,b9947⟩ .empty .empty) (.node 49168851 ⟨3,4,false,p9949,b9949⟩ .empty .empty))))
theorem b9277 : SubtreeBound4 4 3 false p9277 :=
  checkPartition4_sound d9277 _ _ _ _ (by decide +kernel)
noncomputable def p10110 : PartialMachine 4 := unpackPartial4 49177692
noncomputable def d10110 : SubtreeDB4 := (.node 49177944 ⟨3,3,false,p10647,b10647⟩ (.node 49177839 ⟨3,3,false,p10451,b10451⟩ (.node 49177776 ⟨3,3,false,p10193,b10193⟩ (.node 49177755 ⟨3,3,false,p10112,b10112⟩ (.node 49177734 ⟨3,3,false,p10111,b10111⟩ .empty .empty) .empty) (.node 49177797 ⟨3,4,false,p10274,b10274⟩ .empty .empty)) (.node 49177881 ⟨3,3,false,p10453,b10453⟩ (.node 49177860 ⟨3,3,false,p10452,b10452⟩ .empty .empty) (.node 49177902 ⟨3,4,false,p10454,b10454⟩ .empty .empty))) (.node 49178049 ⟨3,3,false,p10987,b10987⟩ (.node 49177986 ⟨3,3,false,p10729,b10729⟩ (.node 49177965 ⟨3,3,false,p10648,b10648⟩ .empty .empty) (.node 49178007 ⟨3,4,false,p10810,b10810⟩ .empty .empty)) (.node 49178091 ⟨3,3,false,p10989,b10989⟩ (.node 49178070 ⟨3,3,false,p10988,b10988⟩ .empty .empty) (.node 49178112 ⟨3,4,false,p10990,b10990⟩ .empty .empty))))
theorem b10110 : SubtreeBound4 4 3 false p10110 :=
  checkPartition4_sound d10110 _ _ _ _ (by decide +kernel)
noncomputable def p11135 : PartialMachine 4 := unpackPartial4 49186953
noncomputable def d11135 : SubtreeDB4 := (.node 51520725 ⟨3,3,false,p11656,b11656⟩ (.node 50548320 ⟨3,3,false,p11524,b11524⟩ (.node 49964877 ⟨3,3,false,p11218,b11218⟩ (.node 49770396 ⟨3,3,false,p11217,b11217⟩ (.node 49575915 ⟨3,3,false,p11136,b11136⟩ .empty .empty) .empty) (.node 50159358 ⟨3,4,false,p11299,b11299⟩ .empty .empty)) (.node 50937282 ⟨3,3,false,p11526,b11526⟩ (.node 50742801 ⟨3,3,false,p11525,b11525⟩ .empty .empty) (.node 51131763 ⟨3,4,false,p11527,b11527⟩ .empty .empty))) (.node 52493130 ⟨3,3,false,p12108,b12108⟩ (.node 51909687 ⟨3,3,false,p11818,b11818⟩ (.node 51715206 ⟨3,3,false,p11737,b11737⟩ .empty .empty) (.node 52104168 ⟨3,4,false,p11899,b11899⟩ .empty .empty)) (.node 52882092 ⟨3,3,false,p12270,b12270⟩ (.node 52687611 ⟨3,3,false,p12189,b12189⟩ .empty .empty) (.node 53076573 ⟨3,4,false,p12271,b12271⟩ .empty .empty))))
theorem b11135 : SubtreeBound4 4 3 false p11135 :=
  checkPartition4_sound d11135 _ _ _ _ (by decide +kernel)
noncomputable def p12432 : PartialMachine 4 := unpackPartial4 49196214
noncomputable def d12432 : SubtreeDB4 := (.node 1078389666 ⟨3,4,false,p13209,b13209⟩ (.node 649559061 ⟨3,4,false,p12933,b12933⟩ (.node 392260698 ⟨3,4,false,p12611,b12611⟩ (.node 306494577 ⟨3,4,false,p12610,b12610⟩ (.node 220728456 ⟨3,4,false,p12433,b12433⟩ .empty .empty) .empty) (.node 478026819 ⟨3,4,false,p12772,b12772⟩ .empty .empty)) (.node 821091303 ⟨3,4,false,p13095,b13095⟩ (.node 735325182 ⟨3,4,false,p12934,b12934⟩ .empty .empty) (.node 906857424 ⟨3,4,false,p13208,b13208⟩ .empty .empty))) (.node 1507220271 ⟨3,4,false,p13901,b13901⟩ (.node 1249921908 ⟨3,4,false,p13563,b13563⟩ (.node 1164155787 ⟨3,4,false,p13354,b13354⟩ .empty .empty) (.node 1335688029 ⟨3,4,false,p13772,b13772⟩ .empty .empty)) (.node 1678752513 ⟨3,4,false,p14175,b14175⟩ (.node 1592986392 ⟨3,4,false,p14046,b14046⟩ .empty .empty) (.node 1764518634 ⟨3,4,false,p14336,b14336⟩ .empty .empty))))
theorem b12432 : SubtreeBound4 4 4 false p12432 :=
  checkPartition4_sound d12432 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part117
