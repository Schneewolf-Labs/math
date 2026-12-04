import SchneewolfMath.BusyBeaver.BB4.Part160Join000
import SchneewolfMath.BusyBeaver.BB4.Part160Join001
import SchneewolfMath.BusyBeaver.BB4.Part160Join002
import SchneewolfMath.BusyBeaver.BB4.Part160Tree000
import SchneewolfMath.BusyBeaver.BB4.Part160Tree001
import SchneewolfMath.BusyBeaver.BB4.Part160Tree002
import SchneewolfMath.BusyBeaver.BB4.Part160Tree003
import SchneewolfMath.BusyBeaver.BB4.Part160Tree004
import SchneewolfMath.BusyBeaver.BB4.Part160Tree005
import SchneewolfMath.BusyBeaver.BB4.Part160Tree006
import SchneewolfMath.BusyBeaver.BB4.Part160Tree007
import SchneewolfMath.BusyBeaver.BB4.Part160Tree008
import SchneewolfMath.BusyBeaver.BB4.Part160Tree009
import SchneewolfMath.BusyBeaver.BB4.Part160Tree010
import SchneewolfMath.BusyBeaver.BB4.Part160Tree011
import SchneewolfMath.BusyBeaver.BB4.Part160Tree012
import SchneewolfMath.BusyBeaver.BB4.Part160Tree014
import SchneewolfMath.BusyBeaver.BB4.Part160Tree015
import SchneewolfMath.BusyBeaver.BB4.Part160Tree016
import SchneewolfMath.BusyBeaver.BB4.Part160Tree017
import SchneewolfMath.BusyBeaver.BB4.Part160Tree018
import SchneewolfMath.BusyBeaver.BB4.Part160Tree019
import SchneewolfMath.BusyBeaver.BB4.Part160Tree020
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part160
noncomputable def p3 : PartialMachine 4 := unpackPartial4 16425504
noncomputable def d3 : SubtreeDB4 := (.node 18759276 ⟨3,3,false,p108,b108⟩ (.node 17786871 ⟨3,3,false,p72,b72⟩ (.node 17203428 ⟨3,3,false,p6,b6⟩ (.node 17008947 ⟨3,3,false,p5,b5⟩ (.node 16814466 ⟨3,3,false,p4,b4⟩ .empty .empty) .empty) (.node 17397909 ⟨3,4,false,p7,b7⟩ .empty .empty)) (.node 18175833 ⟨3,3,false,p74,b74⟩ (.node 17981352 ⟨3,3,false,p73,b73⟩ .empty .empty) (.node 18370314 ⟨3,4,false,p75,b75⟩ .empty .empty))) (.node 19731681 ⟨3,3,false,p208,b208⟩ (.node 19148238 ⟨3,3,false,p110,b110⟩ (.node 18953757 ⟨3,3,false,p109,b109⟩ .empty .empty) (.node 19342719 ⟨3,4,false,p111,b111⟩ .empty .empty)) (.node 20120643 ⟨3,3,false,p210,b210⟩ (.node 19926162 ⟨3,3,false,p209,b209⟩ .empty .empty) (.node 20315124 ⟨3,4,false,p211,b211⟩ .empty .empty))))
theorem b3 : SubtreeBound4 4 3 false p3 :=
  checkPartition4_sound d3 _ _ _ _ (by decide +kernel)
noncomputable def p292 : PartialMachine 4 := unpackPartial4 20509605
noncomputable def d292 : SubtreeDB4 := (.node 1049703057 ⟨3,4,false,p333,b333⟩ (.node 620872452 ⟨3,4,false,p313,b313⟩ (.node 363574089 ⟨3,4,false,p295,b295⟩ (.node 277807968 ⟨3,4,false,p294,b294⟩ (.node 192041847 ⟨3,4,false,p293,b293⟩ .empty .empty) .empty) (.node 449340210 ⟨3,4,false,p312,b312⟩ .empty .empty)) (.node 792404694 ⟨3,4,false,p315,b315⟩ (.node 706638573 ⟨3,4,false,p314,b314⟩ .empty .empty) (.node 878170815 ⟨3,4,false,p332,b332⟩ .empty .empty))) (.node 1478533662 ⟨3,4,false,p529,b529⟩ (.node 1221235299 ⟨3,4,false,p431,b431⟩ (.node 1135469178 ⟨3,4,false,p430,b430⟩ .empty .empty) (.node 1307001420 ⟨3,4,false,p528,b528⟩ .empty .empty)) (.node 1650065904 ⟨3,4,false,p531,b531⟩ (.node 1564299783 ⟨3,4,false,p530,b530⟩ .empty .empty) (.node 1735832025 ⟨3,4,false,p612,b612⟩ .empty .empty))))
theorem b292 : SubtreeBound4 4 4 false p292 :=
  checkPartition4_sound d292 _ _ _ _ (by decide +kernel)
noncomputable def p615 : PartialMachine 4 := unpackPartial4 36846009
noncomputable def d615 : SubtreeDB4 := (.node 39179781 ⟨3,3,false,p704,b704⟩ (.node 38207376 ⟨3,3,false,p668,b668⟩ (.node 37623933 ⟨3,3,false,p618,b618⟩ (.node 37429452 ⟨3,3,false,p617,b617⟩ (.node 37234971 ⟨3,3,false,p616,b616⟩ .empty .empty) .empty) (.node 37818414 ⟨3,4,false,p619,b619⟩ .empty .empty)) (.node 38596338 ⟨3,3,false,p670,b670⟩ (.node 38401857 ⟨3,3,false,p669,b669⟩ .empty .empty) (.node 38790819 ⟨3,4,false,p671,b671⟩ .empty .empty))) (.node 40152186 ⟨3,3,false,p788,b788⟩ (.node 39568743 ⟨3,3,false,p706,b706⟩ (.node 39374262 ⟨3,3,false,p705,b705⟩ .empty .empty) (.node 39763224 ⟨3,4,false,p707,b707⟩ .empty .empty)) (.node 40541148 ⟨3,3,false,p790,b790⟩ (.node 40346667 ⟨3,3,false,p789,b789⟩ .empty .empty) (.node 40735629 ⟨3,4,false,p791,b791⟩ .empty .empty))))
theorem b615 : SubtreeBound4 4 3 false p615 :=
  checkPartition4_sound d615 _ _ _ _ (by decide +kernel)
noncomputable def p872 : PartialMachine 4 := unpackPartial4 40930110
noncomputable def d872 : SubtreeDB4 := (.node 1070123562 ⟨3,4,false,p913,b913⟩ (.node 641292957 ⟨3,4,false,p893,b893⟩ (.node 383994594 ⟨3,4,false,p875,b875⟩ (.node 298228473 ⟨3,4,false,p874,b874⟩ (.node 212462352 ⟨3,4,false,p873,b873⟩ .empty .empty) .empty) (.node 469760715 ⟨3,4,false,p892,b892⟩ .empty .empty)) (.node 812825199 ⟨3,4,false,p895,b895⟩ (.node 727059078 ⟨3,4,false,p894,b894⟩ .empty .empty) (.node 898591320 ⟨3,4,false,p912,b912⟩ .empty .empty))) (.node 1498954167 ⟨3,4,false,p1125,b1125⟩ (.node 1241655804 ⟨3,4,false,p1027,b1027⟩ (.node 1155889683 ⟨3,4,false,p1026,b1026⟩ .empty .empty) (.node 1327421925 ⟨3,4,false,p1124,b1124⟩ .empty .empty)) (.node 1670486409 ⟨3,4,false,p1127,b1127⟩ (.node 1584720288 ⟨3,4,false,p1126,b1126⟩ .empty .empty) (.node 1756252530 ⟨3,4,false,p1240,b1240⟩ .empty .empty))))
theorem b872 : SubtreeBound4 4 4 false p872 :=
  checkPartition4_sound d872 _ _ _ _ (by decide +kernel)
noncomputable def p1241 : PartialMachine 4 := unpackPartial4 49098312
noncomputable def d1241 : SubtreeDB4 := (.node 51432084 ⟨3,3,false,p1426,b1426⟩ (.node 50459679 ⟨3,3,false,p1358,b1358⟩ (.node 49876236 ⟨3,3,false,p1244,b1244⟩ (.node 49681755 ⟨3,3,false,p1243,b1243⟩ (.node 49487274 ⟨3,3,false,p1242,b1242⟩ .empty .empty) .empty) (.node 50070717 ⟨3,4,false,p1245,b1245⟩ .empty .empty)) (.node 50848641 ⟨3,3,false,p1360,b1360⟩ (.node 50654160 ⟨3,3,false,p1359,b1359⟩ .empty .empty) (.node 51043122 ⟨3,4,false,p1361,b1361⟩ .empty .empty))) (.node 52404489 ⟨3,3,false,p1686,b1686⟩ (.node 51821046 ⟨3,3,false,p1428,b1428⟩ (.node 51626565 ⟨3,3,false,p1427,b1427⟩ .empty .empty) (.node 52015527 ⟨3,4,false,p1509,b1509⟩ .empty .empty)) (.node 52793451 ⟨3,3,false,p1688,b1688⟩ (.node 52598970 ⟨3,3,false,p1687,b1687⟩ .empty .empty) (.node 52987932 ⟨3,4,false,p1689,b1689⟩ .empty .empty))))
theorem b1241 : SubtreeBound4 4 3 false p1241 :=
  checkPartition4_sound d1241 _ _ _ _ (by decide +kernel)
noncomputable def p1771 : PartialMachine 4 := unpackPartial4 57266514
noncomputable def d1771 : SubtreeDB4 := (.node 59600286 ⟨3,3,false,p2100,b2100⟩ (.node 58627881 ⟨3,3,false,p1872,b1872⟩ (.node 58044438 ⟨3,3,false,p1774,b1774⟩ (.node 57849957 ⟨3,3,false,p1773,b1773⟩ (.node 57655476 ⟨3,3,false,p1772,b1772⟩ .empty .empty) .empty) (.node 58238919 ⟨3,4,false,p1775,b1775⟩ .empty .empty)) (.node 59016843 ⟨3,3,false,p1954,b1954⟩ (.node 58822362 ⟨3,3,false,p1953,b1953⟩ .empty .empty) (.node 59211324 ⟨3,4,false,p1955,b1955⟩ .empty .empty))) (.node 60572691 ⟨3,3,false,p2296,b2296⟩ (.node 59989248 ⟨3,3,false,p2182,b2182⟩ (.node 59794767 ⟨3,3,false,p2181,b2181⟩ .empty .empty) (.node 60183729 ⟨3,4,false,p2183,b2183⟩ .empty .empty)) (.node 60961653 ⟨3,3,false,p2378,b2378⟩ (.node 60767172 ⟨3,3,false,p2377,b2377⟩ .empty .empty) (.node 61156134 ⟨3,4,false,p2379,b2379⟩ .empty .empty))))
theorem b1771 : SubtreeBound4 4 3 false p1771 :=
  checkPartition4_sound d1771 _ _ _ _ (by decide +kernel)
noncomputable def p2556 : PartialMachine 4 := unpackPartial4 61350615
noncomputable def d2556 : SubtreeDB4 := (.node 1090544067 ⟨3,4,false,p2837,b2837⟩ (.node 661713462 ⟨3,4,false,p2625,b2625⟩ (.node 404415099 ⟨3,4,false,p2559,b2559⟩ (.node 318648978 ⟨3,4,false,p2558,b2558⟩ (.node 232882857 ⟨3,4,false,p2557,b2557⟩ .empty .empty) .empty) (.node 490181220 ⟨3,4,false,p2624,b2624⟩ .empty .empty)) (.node 833245704 ⟨3,4,false,p2739,b2739⟩ (.node 747479583 ⟨3,4,false,p2722,b2722⟩ .empty .empty) (.node 919011825 ⟨3,4,false,p2740,b2740⟩ .empty .empty))) (.node 1519374672 ⟨3,4,false,p3049,b3049⟩ (.node 1262076309 ⟨3,4,false,p2951,b2951⟩ (.node 1176310188 ⟨3,4,false,p2950,b2950⟩ .empty .empty) (.node 1347842430 ⟨3,4,false,p3048,b3048⟩ .empty .empty)) (.node 1690906914 ⟨3,4,false,p3195,b3195⟩ (.node 1605140793 ⟨3,4,false,p3162,b3162⟩ .empty .empty) (.node 1776673035 ⟨3,4,false,p3372,b3372⟩ .empty .empty))))
theorem b2556 : SubtreeBound4 4 4 false p2556 :=
  checkPartition4_sound d2556 _ _ _ _ (by decide +kernel)
noncomputable def p3487 : PartialMachine 4 := unpackPartial4 77687019
noncomputable def d3487 : SubtreeDB4 := (.node 80020791 ⟨3,3,false,p3784,b3784⟩ (.node 79048386 ⟨3,3,false,p3716,b3716⟩ (.node 78464943 ⟨3,3,false,p3570,b3570⟩ (.node 78270462 ⟨3,3,false,p3569,b3569⟩ (.node 78075981 ⟨3,3,false,p3488,b3488⟩ .empty .empty) .empty) (.node 78659424 ⟨3,4,false,p3571,b3571⟩ .empty .empty)) (.node 79437348 ⟨3,3,false,p3718,b3718⟩ (.node 79242867 ⟨3,3,false,p3717,b3717⟩ .empty .empty) (.node 79631829 ⟨3,4,false,p3719,b3719⟩ .empty .empty))) (.node 80993196 ⟨3,3,false,p4060,b4060⟩ (.node 80409753 ⟨3,3,false,p3866,b3866⟩ (.node 80215272 ⟨3,3,false,p3865,b3865⟩ .empty .empty) (.node 80604234 ⟨3,4,false,p3867,b3867⟩ .empty .empty)) (.node 81382158 ⟨3,3,false,p4062,b4062⟩ (.node 81187677 ⟨3,3,false,p4061,b4061⟩ .empty .empty) (.node 81576639 ⟨3,4,false,p4063,b4063⟩ .empty .empty))))
theorem b3487 : SubtreeBound4 4 3 false p3487 :=
  checkPartition4_sound d3487 _ _ _ _ (by decide +kernel)
noncomputable def p4144 : PartialMachine 4 := unpackPartial4 81771120
noncomputable def d4144 : SubtreeDB4 := (.node 1110964572 ⟨3,4,false,p4537,b4537⟩ (.node 682133967 ⟨3,4,false,p4373,b4373⟩ (.node 424835604 ⟨3,4,false,p4275,b4275⟩ (.node 339069483 ⟨3,4,false,p4258,b4258⟩ (.node 253303362 ⟨3,4,false,p4145,b4145⟩ .empty .empty) .empty) (.node 510601725 ⟨3,4,false,p4276,b4276⟩ .empty .empty)) (.node 853666209 ⟨3,4,false,p4471,b4471⟩ (.node 767900088 ⟨3,4,false,p4374,b4374⟩ .empty .empty) (.node 939432330 ⟨3,4,false,p4536,b4536⟩ .empty .empty))) (.node 1539795177 ⟨3,4,false,p4973,b4973⟩ (.node 1282496814 ⟨3,4,false,p4699,b4699⟩ (.node 1196730693 ⟨3,4,false,p4698,b4698⟩ .empty .empty) (.node 1368262935 ⟨3,4,false,p4844,b4844⟩ .empty .empty)) (.node 1711327419 ⟨3,4,false,p4975,b4975⟩ (.node 1625561298 ⟨3,4,false,p4974,b4974⟩ .empty .empty) (.node 1797093540 ⟨3,4,false,p5088,b5088⟩ .empty .empty))))
theorem b4144 : SubtreeBound4 4 4 false p4144 :=
  checkPartition4_sound d4144 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part160
