import SchneewolfMath.BusyBeaver.BB4.Part195Join000
import SchneewolfMath.BusyBeaver.BB4.Part195Join001
import SchneewolfMath.BusyBeaver.BB4.Part195Join002
import SchneewolfMath.BusyBeaver.BB4.Part195Join003
import SchneewolfMath.BusyBeaver.BB4.Part195Tree000
import SchneewolfMath.BusyBeaver.BB4.Part195Tree001
import SchneewolfMath.BusyBeaver.BB4.Part195Tree002
import SchneewolfMath.BusyBeaver.BB4.Part195Tree003
import SchneewolfMath.BusyBeaver.BB4.Part195Tree004
import SchneewolfMath.BusyBeaver.BB4.Part195Tree005
import SchneewolfMath.BusyBeaver.BB4.Part195Tree006
import SchneewolfMath.BusyBeaver.BB4.Part195Tree007
import SchneewolfMath.BusyBeaver.BB4.Part195Tree008
import SchneewolfMath.BusyBeaver.BB4.Part195Tree009
import SchneewolfMath.BusyBeaver.BB4.Part195Tree010
import SchneewolfMath.BusyBeaver.BB4.Part195Tree011
import SchneewolfMath.BusyBeaver.BB4.Part195Tree012
import SchneewolfMath.BusyBeaver.BB4.Part195Tree013
import SchneewolfMath.BusyBeaver.BB4.Part195Tree014
import SchneewolfMath.BusyBeaver.BB4.Part195Tree015
import SchneewolfMath.BusyBeaver.BB4.Part195Tree016
import SchneewolfMath.BusyBeaver.BB4.Part195Tree017
import SchneewolfMath.BusyBeaver.BB4.Part195Tree018
import SchneewolfMath.BusyBeaver.BB4.Part195Tree019
import SchneewolfMath.BusyBeaver.BB4.Part195Tree020
import SchneewolfMath.BusyBeaver.BB4.Part195Tree022
import SchneewolfMath.BusyBeaver.BB4.Part195Tree023
import SchneewolfMath.BusyBeaver.BB4.Part195Tree024
import SchneewolfMath.BusyBeaver.BB4.Part195Tree026
import SchneewolfMath.BusyBeaver.BB4.Part195Tree029
import SchneewolfMath.BusyBeaver.BB4.Part195Tree031
import SchneewolfMath.BusyBeaver.BB4.Part195Tree032
import SchneewolfMath.BusyBeaver.BB4.Part195Tree033
import SchneewolfMath.BusyBeaver.BB4.Part195Tree034
import SchneewolfMath.BusyBeaver.BB4.Part195Tree035
import SchneewolfMath.BusyBeaver.BB4.Part195Tree036
import SchneewolfMath.BusyBeaver.BB4.Part195Tree037
import SchneewolfMath.BusyBeaver.BB4.Part195Tree039
import SchneewolfMath.BusyBeaver.BB4.Part195Tree041
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part195
noncomputable def p1 : PartialMachine 4 := unpackPartial4 10899333
noncomputable def d1 : SubtreeDB4 := (.node 10899585 ⟨3,3,false,p410,b410⟩ (.node 10899480 ⟨3,3,false,p230,b230⟩ (.node 10899417 ⟨3,3,false,p84,b84⟩ (.node 10899396 ⟨3,3,false,p3,b3⟩ (.node 10899375 ⟨3,3,false,p2,b2⟩ .empty .empty) .empty) (.node 10899438 ⟨3,4,false,p85,b85⟩ .empty .empty)) (.node 10899522 ⟨3,3,false,p312,b312⟩ (.node 10899501 ⟨3,3,false,p311,b311⟩ .empty .empty) (.node 10899543 ⟨3,4,false,p313,b313⟩ .empty .empty))) (.node 10899690 ⟨3,3,false,p638,b638⟩ (.node 10899627 ⟨3,3,false,p492,b492⟩ (.node 10899606 ⟨3,3,false,p491,b491⟩ .empty .empty) (.node 10899648 ⟨3,4,false,p493,b493⟩ .empty .empty)) (.node 10899732 ⟨3,3,false,p720,b720⟩ (.node 10899711 ⟨3,3,false,p719,b719⟩ .empty .empty) (.node 10899753 ⟨3,4,false,p721,b721⟩ .empty .empty))))
theorem b1 : SubtreeBound4 4 3 false p1 :=
  checkPartition4_sound d1 _ _ _ _ (by decide +kernel)
noncomputable def p882 : PartialMachine 4 := unpackPartial4 14983434
noncomputable def d882 : SubtreeDB4 := (.node 15094566 ⟨3,3,false,p1083,b1083⟩ (.node 15048261 ⟨3,3,false,p983,b983⟩ (.node 15020478 ⟨3,3,false,p885,b885⟩ (.node 15011217 ⟨3,3,false,p884,b884⟩ (.node 15001956 ⟨3,3,false,p883,b883⟩ .empty .empty) .empty) (.node 15029739 ⟨3,4,false,p886,b886⟩ .empty .empty)) (.node 15066783 ⟨3,3,false,p985,b985⟩ (.node 15057522 ⟨3,3,false,p984,b984⟩ .empty .empty) (.node 15076044 ⟨3,4,false,p986,b986⟩ .empty .empty))) (.node 15140871 ⟨3,3,false,p1295,b1295⟩ (.node 15113088 ⟨3,3,false,p1165,b1165⟩ (.node 15103827 ⟨3,3,false,p1164,b1164⟩ .empty .empty) (.node 15122349 ⟨3,4,false,p1166,b1166⟩ .empty .empty)) (.node 15159393 ⟨3,3,false,p1297,b1297⟩ (.node 15150132 ⟨3,3,false,p1296,b1296⟩ .empty .empty) (.node 15168654 ⟨3,4,false,p1298,b1298⟩ .empty .empty))))
theorem b882 : SubtreeBound4 4 3 false p882 :=
  checkPartition4_sound d882 _ _ _ _ (by decide +kernel)
noncomputable def p1476 : PartialMachine 4 := unpackPartial4 23151636
noncomputable def d1476 : SubtreeDB4 := (.node 21636214128 ⟨3,4,false,p1949,b1949⟩ (.node 12630771423 ⟨3,4,false,p1609,b1609⟩ (.node 7227505800 ⟨3,4,false,p1575,b1575⟩ (.node 5426417259 ⟨3,4,false,p1478,b1478⟩ (.node 3625328718 ⟨3,4,false,p1477,b1477⟩ .empty .empty) .empty) (.node 9028594341 ⟨3,4,false,p1576,b1576⟩ .empty .empty)) (.node 16232948505 ⟨3,4,false,p1851,b1851⟩ (.node 14431859964 ⟨3,4,false,p1786,b1786⟩ .empty .empty) (.node 18034037046 ⟨3,4,false,p1852,b1852⟩ .empty .empty))) (.node 30641656833 ⟨3,4,false,p2241,b2241⟩ (.node 25238391210 ⟨3,4,false,p2143,b2143⟩ (.node 23437302669 ⟨3,4,false,p2142,b2142⟩ .empty .empty) (.node 27039479751 ⟨3,4,false,p2144,b2144⟩ .empty .empty)) (.node 34243833915 ⟨3,4,false,p2387,b2387⟩ (.node 32442745374 ⟨3,4,false,p2386,b2386⟩ .empty .empty) (.node 36044922456 ⟨3,4,false,p2452,b2452⟩ .empty .empty))))
theorem b1476 : SubtreeBound4 4 4 false p1476 :=
  checkPartition4_sound d1476 _ _ _ _ (by decide +kernel)
noncomputable def p2597 : PartialMachine 4 := unpackPartial4 31319838
noncomputable def d2597 : SubtreeDB4 := (.node 31320090 ⟨3,3,false,p2814,b2814⟩ (.node 31319985 ⟨3,3,false,p2698,b2698⟩ (.node 31319922 ⟨3,3,false,p2600,b2600⟩ (.node 31319901 ⟨3,3,false,p2599,b2599⟩ (.node 31319880 ⟨3,3,false,p2598,b2598⟩ .empty .empty) .empty) (.node 31319943 ⟨3,4,false,p2601,b2601⟩ .empty .empty)) (.node 31320027 ⟨3,3,false,p2700,b2700⟩ (.node 31320006 ⟨3,3,false,p2699,b2699⟩ .empty .empty) (.node 31320048 ⟨3,4,false,p2701,b2701⟩ .empty .empty))) (.node 31320195 ⟨3,3,false,p3106,b3106⟩ (.node 31320132 ⟨3,3,false,p2896,b2896⟩ (.node 31320111 ⟨3,3,false,p2895,b2895⟩ .empty .empty) (.node 31320153 ⟨3,4,false,p2897,b2897⟩ .empty .empty)) (.node 31320237 ⟨3,3,false,p3108,b3108⟩ (.node 31320216 ⟨3,3,false,p3107,b3107⟩ .empty .empty) (.node 31320258 ⟨3,4,false,p3109,b3109⟩ .empty .empty))))
theorem b2597 : SubtreeBound4 4 3 false p2597 :=
  checkPartition4_sound d2597 _ _ _ _ (by decide +kernel)
noncomputable def p3222 : PartialMachine 4 := unpackPartial4 35403939
noncomputable def d3222 : SubtreeDB4 := (.node 35515071 ⟨3,3,false,p3407,b3407⟩ (.node 35468766 ⟨3,3,false,p3307,b3307⟩ (.node 35440983 ⟨3,3,false,p3225,b3225⟩ (.node 35431722 ⟨3,3,false,p3224,b3224⟩ (.node 35422461 ⟨3,3,false,p3223,b3223⟩ .empty .empty) .empty) (.node 35450244 ⟨3,4,false,p3226,b3226⟩ .empty .empty)) (.node 35487288 ⟨3,3,false,p3309,b3309⟩ (.node 35478027 ⟨3,3,false,p3308,b3308⟩ .empty .empty) (.node 35496549 ⟨3,4,false,p3310,b3310⟩ .empty .empty))) (.node 35561376 ⟨3,3,false,p3651,b3651⟩ (.node 35533593 ⟨3,3,false,p3489,b3489⟩ (.node 35524332 ⟨3,3,false,p3488,b3488⟩ .empty .empty) (.node 35542854 ⟨3,4,false,p3490,b3490⟩ .empty .empty)) (.node 35579898 ⟨3,3,false,p3653,b3653⟩ (.node 35570637 ⟨3,3,false,p3652,b3652⟩ .empty .empty) (.node 35589159 ⟨3,4,false,p3654,b3654⟩ .empty .empty))))
theorem b3222 : SubtreeBound4 4 3 false p3222 :=
  checkPartition4_sound d3222 _ _ _ _ (by decide +kernel)
noncomputable def p3768 : PartialMachine 4 := unpackPartial4 43572141
noncomputable def d3768 : SubtreeDB4 := (.node 21656634633 ⟨3,4,false,p3889,b3889⟩ (.node 12651191928 ⟨3,4,false,p3853,b3853⟩ (.node 7247926305 ⟨3,4,false,p3771,b3771⟩ (.node 5446837764 ⟨3,4,false,p3770,b3770⟩ (.node 3645749223 ⟨3,4,false,p3769,b3769⟩ .empty .empty) .empty) (.node 9049014846 ⟨3,4,false,p3772,b3772⟩ .empty .empty)) (.node 16253369010 ⟨3,4,false,p3855,b3855⟩ (.node 14452280469 ⟨3,4,false,p3854,b3854⟩ .empty .empty) (.node 18054457551 ⟨3,4,false,p3856,b3856⟩ .empty .empty))) (.node 30662077338 ⟨3,4,false,p4245,b4245⟩ (.node 25258811715 ⟨3,4,false,p4099,b4099⟩ (.node 23457723174 ⟨3,4,false,p4034,b4034⟩ .empty .empty) (.node 27059900256 ⟨3,4,false,p4100,b4100⟩ .empty .empty)) (.node 34264254420 ⟨3,4,false,p4247,b4247⟩ (.node 32463165879 ⟨3,4,false,p4246,b4246⟩ .empty .empty) (.node 36065342961 ⟨3,4,false,p4248,b4248⟩ .empty .empty))))
theorem b3768 : SubtreeBound4 4 4 false p3768 :=
  checkPartition4_sound d3768 _ _ _ _ (by decide +kernel)
noncomputable def p4329 : PartialMachine 4 := unpackPartial4 51740343
noncomputable def d4329 : SubtreeDB4 := (.node 51740595 ⟨3,3,false,p4930,b4930⟩ (.node 51740490 ⟨3,3,false,p4558,b4558⟩ (.node 51740427 ⟨3,3,false,p4412,b4412⟩ (.node 51740406 ⟨3,3,false,p4331,b4331⟩ (.node 51740385 ⟨3,3,false,p4330,b4330⟩ .empty .empty) .empty) (.node 51740448 ⟨3,4,false,p4413,b4413⟩ .empty .empty)) (.node 51740532 ⟨3,3,false,p4640,b4640⟩ (.node 51740511 ⟨3,3,false,p4559,b4559⟩ .empty .empty) (.node 51740553 ⟨3,4,false,p4721,b4721⟩ .empty .empty))) (.node 51740700 ⟨3,3,false,p5174,b5174⟩ (.node 51740637 ⟨3,3,false,p5012,b5012⟩ (.node 51740616 ⟨3,3,false,p5011,b5011⟩ .empty .empty) (.node 51740658 ⟨3,4,false,p5013,b5013⟩ .empty .empty)) (.node 51740742 ⟨3,3,false,p5256,b5256⟩ (.node 51740721 ⟨3,3,false,p5175,b5175⟩ .empty .empty) (.node 51740763 ⟨3,4,false,p5257,b5257⟩ .empty .empty))))
theorem b4329 : SubtreeBound4 4 3 false p4329 :=
  checkPartition4_sound d4329 _ _ _ _ (by decide +kernel)
noncomputable def p5498 : PartialMachine 4 := unpackPartial4 55824444
noncomputable def d5498 : SubtreeDB4 := (.node 55935576 ⟨3,3,false,p5939,b5939⟩ (.node 55889271 ⟨3,3,false,p5695,b5695⟩ (.node 55861488 ⟨3,3,false,p5581,b5581⟩ (.node 55852227 ⟨3,3,false,p5580,b5580⟩ (.node 55842966 ⟨3,3,false,p5499,b5499⟩ .empty .empty) .empty) (.node 55870749 ⟨3,4,false,p5582,b5582⟩ .empty .empty)) (.node 55907793 ⟨3,3,false,p5777,b5777⟩ (.node 55898532 ⟨3,3,false,p5776,b5776⟩ .empty .empty) (.node 55917054 ⟨3,4,false,p5778,b5778⟩ .empty .empty))) (.node 55981881 ⟨3,3,false,p6151,b6151⟩ (.node 55954098 ⟨3,3,false,p6021,b6021⟩ (.node 55944837 ⟨3,3,false,p6020,b6020⟩ .empty .empty) (.node 55963359 ⟨3,4,false,p6022,b6022⟩ .empty .empty)) (.node 56000403 ⟨3,3,false,p6233,b6233⟩ (.node 55991142 ⟨3,3,false,p6232,b6232⟩ .empty .empty) (.node 56009664 ⟨3,4,false,p6234,b6234⟩ .empty .empty))))
theorem b5498 : SubtreeBound4 4 3 false p5498 :=
  checkPartition4_sound d5498 _ _ _ _ (by decide +kernel)
noncomputable def p6428 : PartialMachine 4 := unpackPartial4 63992646
noncomputable def d6428 : SubtreeDB4 := (.node 21677055138 ⟨3,4,false,p7285,b7285⟩ (.node 12671612433 ⟨3,4,false,p6785,b6785⟩ (.node 7268346810 ⟨3,4,false,p6719,b6719⟩ (.node 5467258269 ⟨3,4,false,p6590,b6590⟩ (.node 3666169728 ⟨3,4,false,p6429,b6429⟩ .empty .empty) .empty) (.node 9069435351 ⟨3,4,false,p6720,b6720⟩ .empty .empty)) (.node 16273789515 ⟨3,4,false,p7123,b7123⟩ (.node 14472700974 ⟨3,4,false,p6930,b6930⟩ .empty .empty) (.node 18074878056 ⟨3,4,false,p7236,b7236⟩ .empty .empty))) (.node 30682497843 ⟨3,4,false,p7609,b7609⟩ (.node 25279232220 ⟨3,4,false,p7511,b7511⟩ (.node 23478143679 ⟨3,4,false,p7510,b7510⟩ .empty .empty) (.node 27080320761 ⟨3,4,false,p7512,b7512⟩ .empty .empty)) (.node 34284674925 ⟨3,4,false,p7931,b7931⟩ (.node 32483586384 ⟨3,4,false,p7770,b7770⟩ .empty .empty) (.node 36085763466 ⟨3,4,false,p7932,b7932⟩ .empty .empty))))
theorem b6428 : SubtreeBound4 4 4 false p6428 :=
  checkPartition4_sound d6428 _ _ _ _ (by decide +kernel)
noncomputable def p8029 : PartialMachine 4 := unpackPartial4 72160848
noncomputable def d8029 : SubtreeDB4 := (.node 72161100 ⟨3,3,false,p8358,b8358⟩ (.node 72160995 ⟨3,3,false,p8258,b8258⟩ (.node 72160932 ⟨3,3,false,p8112,b8112⟩ (.node 72160911 ⟨3,3,false,p8031,b8031⟩ (.node 72160890 ⟨3,3,false,p8030,b8030⟩ .empty .empty) .empty) (.node 72160953 ⟨3,4,false,p8113,b8113⟩ .empty .empty)) (.node 72161037 ⟨3,3,false,p8260,b8260⟩ (.node 72161016 ⟨3,3,false,p8259,b8259⟩ .empty .empty) (.node 72161058 ⟨3,4,false,p8261,b8261⟩ .empty .empty))) (.node 72161205 ⟨3,3,false,p8730,b8730⟩ (.node 72161142 ⟨3,3,false,p8520,b8520⟩ (.node 72161121 ⟨3,3,false,p8439,b8439⟩ .empty .empty) (.node 72161163 ⟨3,4,false,p8521,b8521⟩ .empty .empty)) (.node 72161247 ⟨3,3,false,p8732,b8732⟩ (.node 72161226 ⟨3,3,false,p8731,b8731⟩ .empty .empty) (.node 72161268 ⟨3,4,false,p8733,b8733⟩ .empty .empty))))
theorem b8029 : SubtreeBound4 4 3 false p8029 :=
  checkPartition4_sound d8029 _ _ _ _ (by decide +kernel)
noncomputable def p8846 : PartialMachine 4 := unpackPartial4 76244949
noncomputable def d8846 : SubtreeDB4 := (.node 76356081 ⟨3,3,false,p9159,b9159⟩ (.node 76309776 ⟨3,3,false,p9075,b9075⟩ (.node 76281993 ⟨3,3,false,p8929,b8929⟩ (.node 76272732 ⟨3,3,false,p8928,b8928⟩ (.node 76263471 ⟨3,3,false,p8847,b8847⟩ .empty .empty) .empty) (.node 76291254 ⟨3,4,false,p8930,b8930⟩ .empty .empty)) (.node 76328298 ⟨3,3,false,p9077,b9077⟩ (.node 76319037 ⟨3,3,false,p9076,b9076⟩ .empty .empty) (.node 76337559 ⟨3,4,false,p9078,b9078⟩ .empty .empty))) (.node 76402386 ⟨3,3,false,p9435,b9435⟩ (.node 76374603 ⟨3,3,false,p9241,b9241⟩ (.node 76365342 ⟨3,3,false,p9240,b9240⟩ .empty .empty) (.node 76383864 ⟨3,4,false,p9242,b9242⟩ .empty .empty)) (.node 76420908 ⟨3,3,false,p9437,b9437⟩ (.node 76411647 ⟨3,3,false,p9436,b9436⟩ .empty .empty) (.node 76430169 ⟨3,4,false,p9438,b9438⟩ .empty .empty))))
theorem b8846 : SubtreeBound4 4 3 false p8846 :=
  checkPartition4_sound d8846 _ _ _ _ (by decide +kernel)
noncomputable def p9552 : PartialMachine 4 := unpackPartial4 84413151
noncomputable def d9552 : SubtreeDB4 := (.node 21697475643 ⟨3,4,false,p10073,b10073⟩ (.node 12692032938 ⟨3,4,false,p9941,b9941⟩ (.node 7288767315 ⟨3,4,false,p9811,b9811⟩ (.node 5487678774 ⟨3,4,false,p9682,b9682⟩ (.node 3686590233 ⟨3,4,false,p9553,b9553⟩ .empty .empty) .empty) (.node 9089855856 ⟨3,4,false,p9892,b9892⟩ .empty .empty)) (.node 16294210020 ⟨3,4,false,p9943,b9943⟩ (.node 14493121479 ⟨3,4,false,p9942,b9942⟩ .empty .empty) (.node 18095298561 ⟨3,4,false,p10024,b10024⟩ .empty .empty))) (.node 30702918348 ⟨3,4,false,p10525,b10525⟩ (.node 25299652725 ⟨3,4,false,p10427,b10427⟩ (.node 23498564184 ⟨3,4,false,p10266,b10266⟩ .empty .empty) (.node 27100741266 ⟨3,4,false,p10428,b10428⟩ .empty .empty)) (.node 34305095430 ⟨3,4,false,p10527,b10527⟩ (.node 32504006889 ⟨3,4,false,p10526,b10526⟩ .empty .empty) (.node 36106183971 ⟨3,4,false,p10528,b10528⟩ .empty .empty))))
theorem b9552 : SubtreeBound4 4 4 false p9552 :=
  checkPartition4_sound d9552 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part195
