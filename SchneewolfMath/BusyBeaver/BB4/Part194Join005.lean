import SchneewolfMath.BusyBeaver.BB4.Part194Join000
import SchneewolfMath.BusyBeaver.BB4.Part194Join001
import SchneewolfMath.BusyBeaver.BB4.Part194Join002
import SchneewolfMath.BusyBeaver.BB4.Part194Join003
import SchneewolfMath.BusyBeaver.BB4.Part194Join004
import SchneewolfMath.BusyBeaver.BB4.Part194Tree000
import SchneewolfMath.BusyBeaver.BB4.Part194Tree001
import SchneewolfMath.BusyBeaver.BB4.Part194Tree002
import SchneewolfMath.BusyBeaver.BB4.Part194Tree004
import SchneewolfMath.BusyBeaver.BB4.Part194Tree005
import SchneewolfMath.BusyBeaver.BB4.Part194Tree006
import SchneewolfMath.BusyBeaver.BB4.Part194Tree007
import SchneewolfMath.BusyBeaver.BB4.Part194Tree008
import SchneewolfMath.BusyBeaver.BB4.Part194Tree009
import SchneewolfMath.BusyBeaver.BB4.Part194Tree011
import SchneewolfMath.BusyBeaver.BB4.Part194Tree013
import SchneewolfMath.BusyBeaver.BB4.Part194Tree015
import SchneewolfMath.BusyBeaver.BB4.Part194Tree016
import SchneewolfMath.BusyBeaver.BB4.Part194Tree017
import SchneewolfMath.BusyBeaver.BB4.Part194Tree018
import SchneewolfMath.BusyBeaver.BB4.Part194Tree019
import SchneewolfMath.BusyBeaver.BB4.Part194Tree020
import SchneewolfMath.BusyBeaver.BB4.Part194Tree021
import SchneewolfMath.BusyBeaver.BB4.Part194Tree024
import SchneewolfMath.BusyBeaver.BB4.Part194Tree025
import SchneewolfMath.BusyBeaver.BB4.Part194Tree026
import SchneewolfMath.BusyBeaver.BB4.Part194Tree027
import SchneewolfMath.BusyBeaver.BB4.Part194Tree028
import SchneewolfMath.BusyBeaver.BB4.Part194Tree030
import SchneewolfMath.BusyBeaver.BB4.Part194Tree031
import SchneewolfMath.BusyBeaver.BB4.Part194Tree032
import SchneewolfMath.BusyBeaver.BB4.Part194Tree033
import SchneewolfMath.BusyBeaver.BB4.Part194Tree034
import SchneewolfMath.BusyBeaver.BB4.Part194Tree035
import SchneewolfMath.BusyBeaver.BB4.Part194Tree036
import SchneewolfMath.BusyBeaver.BB4.Part194Tree042
import SchneewolfMath.BusyBeaver.BB4.Part194Tree044
import SchneewolfMath.BusyBeaver.BB4.Part194Tree045
import SchneewolfMath.BusyBeaver.BB4.Part194Tree046
import SchneewolfMath.BusyBeaver.BB4.Part194Tree047
import SchneewolfMath.BusyBeaver.BB4.Part194Tree048
import SchneewolfMath.BusyBeaver.BB4.Part194Tree049
import SchneewolfMath.BusyBeaver.BB4.Part194Tree050
import SchneewolfMath.BusyBeaver.BB4.Part194Tree051
import SchneewolfMath.BusyBeaver.BB4.Part194Tree053
import SchneewolfMath.BusyBeaver.BB4.Part194Tree055
import SchneewolfMath.BusyBeaver.BB4.Part194Tree056
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part194
noncomputable def p1 : PartialMachine 4 := unpackPartial4 2555172
noncomputable def d1 : SubtreeDB4 := (.node 2555424 ⟨3,3,false,p682,b682⟩ (.node 2555319 ⟨3,3,false,p358,b358⟩ (.node 2555256 ⟨3,3,false,p84,b84⟩ (.node 2555235 ⟨3,3,false,p3,b3⟩ (.node 2555214 ⟨3,3,false,p2,b2⟩ .empty .empty) .empty) (.node 2555277 ⟨3,4,false,p165,b165⟩ .empty .empty)) (.node 2555361 ⟨3,3,false,p440,b440⟩ (.node 2555340 ⟨3,3,false,p359,b359⟩ .empty .empty) (.node 2555382 ⟨3,4,false,p521,b521⟩ .empty .empty))) (.node 2555529 ⟨3,3,false,p1022,b1022⟩ (.node 2555466 ⟨3,3,false,p764,b764⟩ (.node 2555445 ⟨3,3,false,p683,b683⟩ .empty .empty) (.node 2555487 ⟨3,4,false,p845,b845⟩ .empty .empty)) (.node 2555571 ⟨3,3,false,p1104,b1104⟩ (.node 2555550 ⟨3,3,false,p1023,b1023⟩ .empty .empty) (.node 2555592 ⟨3,4,false,p1185,b1185⟩ .empty .empty))))
theorem b1 : SubtreeBound4 4 3 false p1 :=
  checkPartition4_sound d1 _ _ _ _ (by decide +kernel)
noncomputable def p1363 : PartialMachine 4 := unpackPartial4 2573694
noncomputable def d1363 : SubtreeDB4 := (.node 51582906 ⟨3,3,false,p1676,b1676⟩ (.node 31162401 ⟨3,3,false,p1560,b1560⟩ (.node 18910098 ⟨3,3,false,p1366,b1366⟩ (.node 14825997 ⟨3,3,false,p1365,b1365⟩ (.node 10741896 ⟨3,3,false,p1364,b1364⟩ .empty .empty) .empty) (.node 22994199 ⟨3,4,false,p1367,b1367⟩ .empty .empty)) (.node 39330603 ⟨3,3,false,p1562,b1562⟩ (.node 35246502 ⟨3,3,false,p1561,b1561⟩ .empty .empty) (.node 43414704 ⟨3,4,false,p1563,b1563⟩ .empty .empty))) (.node 72003411 ⟨3,3,false,p1872,b1872⟩ (.node 59751108 ⟨3,3,false,p1678,b1678⟩ (.node 55667007 ⟨3,3,false,p1677,b1677⟩ .empty .empty) (.node 63835209 ⟨3,4,false,p1679,b1679⟩ .empty .empty)) (.node 80171613 ⟨3,3,false,p1874,b1874⟩ (.node 76087512 ⟨3,3,false,p1873,b1873⟩ .empty .empty) (.node 84255714 ⟨3,4,false,p1875,b1875⟩ .empty .empty))))
theorem b1363 : SubtreeBound4 4 3 false p1363 :=
  checkPartition4_sound d1363 _ _ _ _ (by decide +kernel)
noncomputable def p2036 : PartialMachine 4 := unpackPartial4 2582955
noncomputable def d2036 : SubtreeDB4 := (.node 21615645447 ⟨3,4,false,p2925,b2925⟩ (.node 12610202742 ⟨3,4,false,p2425,b2425⟩ (.node 7206937119 ⟨3,4,false,p2151,b2151⟩ (.node 5405848578 ⟨3,4,false,p2038,b2038⟩ (.node 3604760037 ⟨3,4,false,p2037,b2037⟩ .empty .empty) .empty) (.node 9008025660 ⟨3,4,false,p2296,b2296⟩ .empty .empty)) (.node 16212379824 ⟨3,4,false,p2587,b2587⟩ (.node 14411291283 ⟨3,4,false,p2426,b2426⟩ .empty .empty) (.node 18013468365 ⟨3,4,false,p2764,b2764⟩ .empty .empty))) (.node 30621088152 ⟨3,4,false,p3377,b3377⟩ (.node 25217822529 ⟨3,4,false,p3071,b3071⟩ (.node 23416733988 ⟨3,4,false,p2926,b2926⟩ .empty .empty) (.node 27018911070 ⟨3,4,false,p3216,b3216⟩ .empty .empty)) (.node 34223265234 ⟨3,4,false,p3475,b3475⟩ (.node 32422176693 ⟨3,4,false,p3378,b3378⟩ .empty .empty) (.node 36024353775 ⟨3,4,false,p3620,b3620⟩ .empty .empty))))
theorem b2036 : SubtreeBound4 4 4 false p2036 :=
  checkPartition4_sound d2036 _ _ _ _ (by decide +kernel)
noncomputable def p3797 : PartialMachine 4 := unpackPartial4 2601477
noncomputable def d3797 : SubtreeDB4 := (.node 2601729 ⟨3,3,false,p4190,b4190⟩ (.node 2601624 ⟨3,3,false,p3994,b3994⟩ (.node 2601561 ⟨3,3,false,p3800,b3800⟩ (.node 2601540 ⟨3,3,false,p3799,b3799⟩ (.node 2601519 ⟨3,3,false,p3798,b3798⟩ .empty .empty) .empty) (.node 2601582 ⟨3,4,false,p3881,b3881⟩ .empty .empty)) (.node 2601666 ⟨3,3,false,p3996,b3996⟩ (.node 2601645 ⟨3,3,false,p3995,b3995⟩ .empty .empty) (.node 2601687 ⟨3,4,false,p4077,b4077⟩ .empty .empty))) (.node 2601834 ⟨3,3,false,p4546,b4546⟩ (.node 2601771 ⟨3,3,false,p4272,b4272⟩ (.node 2601750 ⟨3,3,false,p4191,b4191⟩ .empty .empty) (.node 2601792 ⟨3,4,false,p4353,b4353⟩ .empty .empty)) (.node 2601876 ⟨3,3,false,p4548,b4548⟩ (.node 2601855 ⟨3,3,false,p4547,b4547⟩ .empty .empty) (.node 2601897 ⟨3,4,false,p4549,b4549⟩ .empty .empty))))
theorem b3797 : SubtreeBound4 4 3 false p3797 :=
  checkPartition4_sound d3797 _ _ _ _ (by decide +kernel)
noncomputable def p4663 : PartialMachine 4 := unpackPartial4 2619999
noncomputable def d4663 : SubtreeDB4 := (.node 51629211 ⟨3,3,false,p4896,b4896⟩ (.node 31208706 ⟨3,3,false,p4828,b4828⟩ (.node 18956403 ⟨3,3,false,p4666,b4666⟩ (.node 14872302 ⟨3,3,false,p4665,b4665⟩ (.node 10788201 ⟨3,3,false,p4664,b4664⟩ .empty .empty) .empty) (.node 23040504 ⟨3,4,false,p4667,b4667⟩ .empty .empty)) (.node 39376908 ⟨3,3,false,p4830,b4830⟩ (.node 35292807 ⟨3,3,false,p4829,b4829⟩ .empty .empty) (.node 43461009 ⟨3,4,false,p4831,b4831⟩ .empty .empty))) (.node 72049716 ⟨3,3,false,p5236,b5236⟩ (.node 59797413 ⟨3,3,false,p4978,b4978⟩ (.node 55713312 ⟨3,3,false,p4977,b4977⟩ .empty .empty) (.node 63881514 ⟨3,4,false,p4979,b4979⟩ .empty .empty)) (.node 80217918 ⟨3,3,false,p5238,b5238⟩ (.node 76133817 ⟨3,3,false,p5237,b5237⟩ .empty .empty) (.node 84302019 ⟨3,4,false,p5239,b5239⟩ .empty .empty))))
theorem b4663 : SubtreeBound4 4 3 false p4663 :=
  checkPartition4_sound d4663 _ _ _ _ (by decide +kernel)
noncomputable def p5336 : PartialMachine 4 := unpackPartial4 2629260
noncomputable def d5336 : SubtreeDB4 := (.node 21615691752 ⟨3,4,false,p5745,b5745⟩ (.node 12610249047 ⟨3,4,false,p5549,b5549⟩ (.node 7206983424 ⟨3,4,false,p5339,b5339⟩ (.node 5405894883 ⟨3,4,false,p5338,b5338⟩ (.node 3604806342 ⟨3,4,false,p5337,b5337⟩ .empty .empty) .empty) (.node 9008071965 ⟨3,4,false,p5436,b5436⟩ .empty .empty)) (.node 16212426129 ⟨3,4,false,p5551,b5551⟩ (.node 14411337588 ⟨3,4,false,p5550,b5550⟩ .empty .empty) (.node 18013514670 ⟨3,4,false,p5664,b5664⟩ .empty .empty))) (.node 30621134457 ⟨3,4,false,p6197,b6197⟩ (.node 25217868834 ⟨3,4,false,p5923,b5923⟩ (.node 23416780293 ⟨3,4,false,p5826,b5826⟩ .empty .empty) (.node 27018957375 ⟨3,4,false,p6036,b6036⟩ .empty .empty)) (.node 34223311539 ⟨3,4,false,p6199,b6199⟩ (.node 32422222998 ⟨3,4,false,p6198,b6198⟩ .empty .empty) (.node 36024400080 ⟨3,4,false,p6200,b6200⟩ .empty .empty))))
theorem b5336 : SubtreeBound4 4 4 false p5336 :=
  checkPartition4_sound d5336 _ _ _ _ (by decide +kernel)
noncomputable def p6297 : PartialMachine 4 := unpackPartial4 2647782
noncomputable def d6297 : SubtreeDB4 := (.node 2648034 ⟨3,3,false,p6914,b6914⟩ (.node 2647929 ⟨3,3,false,p6622,b6622⟩ (.node 2647866 ⟨3,3,false,p6380,b6380⟩ (.node 2647845 ⟨3,3,false,p6379,b6379⟩ (.node 2647824 ⟨3,3,false,p6298,b6298⟩ .empty .empty) .empty) (.node 2647887 ⟨3,4,false,p6461,b6461⟩ .empty .empty)) (.node 2647971 ⟨3,3,false,p6624,b6624⟩ (.node 2647950 ⟨3,3,false,p6623,b6623⟩ .empty .empty) (.node 2647992 ⟨3,4,false,p6705,b6705⟩ .empty .empty))) (.node 2648139 ⟨3,3,false,p7238,b7238⟩ (.node 2648076 ⟨3,3,false,p6996,b6996⟩ (.node 2648055 ⟨3,3,false,p6915,b6915⟩ .empty .empty) (.node 2648097 ⟨3,4,false,p7077,b7077⟩ .empty .empty)) (.node 2648181 ⟨3,3,false,p7240,b7240⟩ (.node 2648160 ⟨3,3,false,p7239,b7239⟩ .empty .empty) (.node 2648202 ⟨3,4,false,p7321,b7321⟩ .empty .empty))))
theorem b6297 : SubtreeBound4 4 3 false p6297 :=
  checkPartition4_sound d6297 _ _ _ _ (by decide +kernel)
noncomputable def p7514 : PartialMachine 4 := unpackPartial4 2657043
noncomputable def d7514 : SubtreeDB4 := (.node 51666255 ⟨3,3,false,p7955,b7955⟩ (.node 31245750 ⟨3,3,false,p7679,b7679⟩ (.node 18993447 ⟨3,3,false,p7597,b7597⟩ (.node 14909346 ⟨3,3,false,p7596,b7596⟩ (.node 10825245 ⟨3,3,false,p7515,b7515⟩ .empty .empty) .empty) (.node 23077548 ⟨3,4,false,p7598,b7598⟩ .empty .empty)) (.node 39413952 ⟨3,3,false,p7761,b7761⟩ (.node 35329851 ⟨3,3,false,p7760,b7760⟩ .empty .empty) (.node 43498053 ⟨3,4,false,p7762,b7762⟩ .empty .empty))) (.node 72086760 ⟨3,3,false,p8183,b8183⟩ (.node 59834457 ⟨3,3,false,p8037,b8037⟩ (.node 55750356 ⟨3,3,false,p8036,b8036⟩ .empty .empty) (.node 63918558 ⟨3,4,false,p8038,b8038⟩ .empty .empty)) (.node 80254962 ⟨3,3,false,p8265,b8265⟩ (.node 76170861 ⟨3,3,false,p8264,b8264⟩ .empty .empty) (.node 84339063 ⟨3,4,false,p8266,b8266⟩ .empty .empty))))
theorem b7514 : SubtreeBound4 4 3 false p7514 :=
  checkPartition4_sound d7514 _ _ _ _ (by decide +kernel)
noncomputable def p8475 : PartialMachine 4 := unpackPartial4 2666304
noncomputable def d8475 : SubtreeDB4 := (.node 51675516 ⟨3,3,false,p9028,b9028⟩ (.node 31255011 ⟨3,3,false,p8752,b8752⟩ (.node 19002708 ⟨3,3,false,p8558,b8558⟩ (.node 14918607 ⟨3,3,false,p8557,b8557⟩ (.node 10834506 ⟨3,3,false,p8476,b8476⟩ .empty .empty) .empty) (.node 23086809 ⟨3,4,false,p8559,b8559⟩ .empty .empty)) (.node 39423213 ⟨3,3,false,p8834,b8834⟩ (.node 35339112 ⟨3,3,false,p8833,b8833⟩ .empty .empty) (.node 43507314 ⟨3,4,false,p8835,b8835⟩ .empty .empty))) (.node 72096021 ⟨3,3,false,p9224,b9224⟩ (.node 59843718 ⟨3,3,false,p9030,b9030⟩ (.node 55759617 ⟨3,3,false,p9029,b9029⟩ .empty .empty) (.node 63927819 ⟨3,4,false,p9031,b9031⟩ .empty .empty)) (.node 80264223 ⟨3,3,false,p9306,b9306⟩ (.node 76180122 ⟨3,3,false,p9305,b9305⟩ .empty .empty) (.node 84348324 ⟨3,4,false,p9307,b9307⟩ .empty .empty))))
theorem b8475 : SubtreeBound4 4 3 false p8475 :=
  checkPartition4_sound d8475 _ _ _ _ (by decide +kernel)
noncomputable def p9500 : PartialMachine 4 := unpackPartial4 2675565
noncomputable def d9500 : SubtreeDB4 := (.node 21615738057 ⟨3,4,false,p10725,b10725⟩ (.node 12610295352 ⟨3,4,false,p10129,b10129⟩ (.node 7207029729 ⟨3,4,false,p9839,b9839⟩ (.node 5405941188 ⟨3,4,false,p9694,b9694⟩ (.node 3604852647 ⟨3,4,false,p9501,b9501⟩ .empty .empty) .empty) (.node 9008118270 ⟨3,4,false,p9984,b9984⟩ .empty .empty)) (.node 16212472434 ⟨3,4,false,p10451,b10451⟩ (.node 14411383893 ⟨3,4,false,p10306,b10306⟩ .empty .empty) (.node 18013560975 ⟨3,4,false,p10628,b10628⟩ .empty .empty))) (.node 30621180762 ⟨3,4,false,p11177,b11177⟩ (.node 25217915139 ⟨3,4,false,p10887,b10887⟩ (.node 23416826598 ⟨3,4,false,p10726,b10726⟩ .empty .empty) (.node 27019003680 ⟨3,4,false,p11032,b11032⟩ .empty .empty)) (.node 34223357844 ⟨3,4,false,p11307,b11307⟩ (.node 32422269303 ⟨3,4,false,p11306,b11306⟩ .empty .empty) (.node 36024446385 ⟨3,4,false,p11468,b11468⟩ .empty .empty))))
theorem b9500 : SubtreeBound4 4 4 false p9500 :=
  checkPartition4_sound d9500 _ _ _ _ (by decide +kernel)
noncomputable def p11565 : PartialMachine 4 := unpackPartial4 2694087
noncomputable def d11565 : SubtreeDB4 := (.node 2694339 ⟨3,3,false,p12006,b12006⟩ (.node 2694234 ⟨3,3,false,p11826,b11826⟩ (.node 2694171 ⟨3,3,false,p11568,b11568⟩ (.node 2694150 ⟨3,3,false,p11567,b11567⟩ (.node 2694129 ⟨3,3,false,p11566,b11566⟩ .empty .empty) .empty) (.node 2694192 ⟨3,4,false,p11649,b11649⟩ .empty .empty)) (.node 2694276 ⟨3,3,false,p11828,b11828⟩ (.node 2694255 ⟨3,3,false,p11827,b11827⟩ .empty .empty) (.node 2694297 ⟨3,4,false,p11909,b11909⟩ .empty .empty))) (.node 2694444 ⟨3,3,false,p12298,b12298⟩ (.node 2694381 ⟨3,3,false,p12008,b12008⟩ (.node 2694360 ⟨3,3,false,p12007,b12007⟩ .empty .empty) (.node 2694402 ⟨3,4,false,p12089,b12089⟩ .empty .empty)) (.node 2694486 ⟨3,3,false,p12300,b12300⟩ (.node 2694465 ⟨3,3,false,p12299,b12299⟩ .empty .empty) (.node 2694507 ⟨3,4,false,p12301,b12301⟩ .empty .empty))))
theorem b11565 : SubtreeBound4 4 3 false p11565 :=
  checkPartition4_sound d11565 _ _ _ _ (by decide +kernel)
noncomputable def p12415 : PartialMachine 4 := unpackPartial4 2712609
noncomputable def d12415 : SubtreeDB4 := (.node 51721821 ⟨3,3,false,p12712,b12712⟩ (.node 31301316 ⟨3,3,false,p12644,b12644⟩ (.node 19049013 ⟨3,3,false,p12498,b12498⟩ (.node 14964912 ⟨3,3,false,p12497,b12497⟩ (.node 10880811 ⟨3,3,false,p12416,b12416⟩ .empty .empty) .empty) (.node 23133114 ⟨3,4,false,p12499,b12499⟩ .empty .empty)) (.node 39469518 ⟨3,3,false,p12646,b12646⟩ (.node 35385417 ⟨3,3,false,p12645,b12645⟩ .empty .empty) (.node 43553619 ⟨3,4,false,p12647,b12647⟩ .empty .empty))) (.node 72142326 ⟨3,3,false,p12988,b12988⟩ (.node 59890023 ⟨3,3,false,p12794,b12794⟩ (.node 55805922 ⟨3,3,false,p12793,b12793⟩ .empty .empty) (.node 63974124 ⟨3,4,false,p12795,b12795⟩ .empty .empty)) (.node 80310528 ⟨3,3,false,p12990,b12990⟩ (.node 76226427 ⟨3,3,false,p12989,b12989⟩ .empty .empty) (.node 84394629 ⟨3,4,false,p12991,b12991⟩ .empty .empty))))
theorem b12415 : SubtreeBound4 4 3 false p12415 :=
  checkPartition4_sound d12415 _ _ _ _ (by decide +kernel)
noncomputable def p13088 : PartialMachine 4 := unpackPartial4 2721870
noncomputable def d13088 : SubtreeDB4 := (.node 21615784362 ⟨3,4,false,p13721,b13721⟩ (.node 12610341657 ⟨3,4,false,p13525,b13525⟩ (.node 7207076034 ⟨3,4,false,p13331,b13331⟩ (.node 5405987493 ⟨3,4,false,p13234,b13234⟩ (.node 3604898952 ⟨3,4,false,p13089,b13089⟩ .empty .empty) .empty) (.node 9008164575 ⟨3,4,false,p13428,b13428⟩ .empty .empty)) (.node 16212518739 ⟨3,4,false,p13527,b13527⟩ (.node 14411430198 ⟨3,4,false,p13526,b13526⟩ .empty .empty) (.node 18013607280 ⟨3,4,false,p13640,b13640⟩ .empty .empty))) (.node 30621227067 ⟨3,4,false,p14173,b14173⟩ (.node 25217961444 ⟨3,4,false,p13899,b13899⟩ (.node 23416872903 ⟨3,4,false,p13898,b13898⟩ .empty .empty) (.node 27019049985 ⟨3,4,false,p14028,b14028⟩ .empty .empty)) (.node 34223404149 ⟨3,4,false,p14175,b14175⟩ (.node 32422315608 ⟨3,4,false,p14174,b14174⟩ .empty .empty) (.node 36024492690 ⟨3,4,false,p14176,b14176⟩ .empty .empty))))
theorem b13088 : SubtreeBound4 4 4 false p13088 :=
  checkPartition4_sound d13088 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part194
