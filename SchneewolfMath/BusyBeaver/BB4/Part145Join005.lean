import SchneewolfMath.BusyBeaver.BB4.Part145Join000
import SchneewolfMath.BusyBeaver.BB4.Part145Join001
import SchneewolfMath.BusyBeaver.BB4.Part145Join002
import SchneewolfMath.BusyBeaver.BB4.Part145Join003
import SchneewolfMath.BusyBeaver.BB4.Part145Join004
import SchneewolfMath.BusyBeaver.BB4.Part145Tree000
import SchneewolfMath.BusyBeaver.BB4.Part145Tree001
import SchneewolfMath.BusyBeaver.BB4.Part145Tree003
import SchneewolfMath.BusyBeaver.BB4.Part145Tree004
import SchneewolfMath.BusyBeaver.BB4.Part145Tree005
import SchneewolfMath.BusyBeaver.BB4.Part145Tree007
import SchneewolfMath.BusyBeaver.BB4.Part145Tree009
import SchneewolfMath.BusyBeaver.BB4.Part145Tree010
import SchneewolfMath.BusyBeaver.BB4.Part145Tree011
import SchneewolfMath.BusyBeaver.BB4.Part145Tree012
import SchneewolfMath.BusyBeaver.BB4.Part145Tree013
import SchneewolfMath.BusyBeaver.BB4.Part145Tree014
import SchneewolfMath.BusyBeaver.BB4.Part145Tree017
import SchneewolfMath.BusyBeaver.BB4.Part145Tree018
import SchneewolfMath.BusyBeaver.BB4.Part145Tree019
import SchneewolfMath.BusyBeaver.BB4.Part145Tree020
import SchneewolfMath.BusyBeaver.BB4.Part145Tree021
import SchneewolfMath.BusyBeaver.BB4.Part145Tree024
import SchneewolfMath.BusyBeaver.BB4.Part145Tree026
import SchneewolfMath.BusyBeaver.BB4.Part145Tree027
import SchneewolfMath.BusyBeaver.BB4.Part145Tree028
import SchneewolfMath.BusyBeaver.BB4.Part145Tree031
import SchneewolfMath.BusyBeaver.BB4.Part145Tree032
import SchneewolfMath.BusyBeaver.BB4.Part145Tree033
import SchneewolfMath.BusyBeaver.BB4.Part145Tree036
import SchneewolfMath.BusyBeaver.BB4.Part145Tree040
import SchneewolfMath.BusyBeaver.BB4.Part145Tree043
import SchneewolfMath.BusyBeaver.BB4.Part145Tree044
import SchneewolfMath.BusyBeaver.BB4.Part145Tree045
import SchneewolfMath.BusyBeaver.BB4.Part145Tree048
import SchneewolfMath.BusyBeaver.BB4.Part145Tree049
import SchneewolfMath.BusyBeaver.BB4.Part145Tree050
import SchneewolfMath.BusyBeaver.BB4.Part145Tree051
import SchneewolfMath.BusyBeaver.BB4.Part145Tree052
import SchneewolfMath.BusyBeaver.BB4.Part145Tree053
import SchneewolfMath.BusyBeaver.BB4.Part145Tree055
import SchneewolfMath.BusyBeaver.BB4.Part145Tree056
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def p2 : PartialMachine 4 := unpackPartial4 588837
noncomputable def d2 : SubtreeDB4 := (.node 699969 ⟨3,3,false,p379,b379⟩ (.node 653664 ⟨3,3,false,p199,b199⟩ (.node 625881 ⟨3,3,false,p5,b5⟩ (.node 616620 ⟨3,3,false,p4,b4⟩ (.node 607359 ⟨3,3,false,p3,b3⟩ .empty .empty) .empty) (.node 635142 ⟨3,4,false,p86,b86⟩ .empty .empty)) (.node 672186 ⟨3,3,false,p201,b201⟩ (.node 662925 ⟨3,3,false,p200,b200⟩ .empty .empty) (.node 681447 ⟨3,4,false,p202,b202⟩ .empty .empty))) (.node 746274 ⟨3,3,false,p607,b607⟩ (.node 718491 ⟨3,3,false,p381,b381⟩ (.node 709230 ⟨3,3,false,p380,b380⟩ .empty .empty) (.node 727752 ⟨3,4,false,p462,b462⟩ .empty .empty)) (.node 764796 ⟨3,3,false,p769,b769⟩ (.node 755535 ⟨3,3,false,p688,b688⟩ .empty .empty) (.node 774057 ⟨3,4,false,p770,b770⟩ .empty .empty))))
theorem b2 : SubtreeBound4 4 3 false p2 :=
  checkPartition4_sound d2 _ _ _ _ (by decide +kernel)
noncomputable def p1012 : PartialMachine 4 := unpackPartial4 977799
noncomputable def d1012 : SubtreeDB4 := (.node 1030171251 ⟨3,4,false,p1421,b1421⟩ (.node 601340646 ⟨3,4,false,p1161,b1161⟩ (.node 344042283 ⟨3,4,false,p1159,b1159⟩ (.node 258276162 ⟨3,4,false,p1014,b1014⟩ (.node 172510041 ⟨3,4,false,p1013,b1013⟩ .empty .empty) .empty) (.node 429808404 ⟨3,4,false,p1160,b1160⟩ .empty .empty)) (.node 772872888 ⟨3,4,false,p1323,b1323⟩ (.node 687106767 ⟨3,4,false,p1162,b1162⟩ .empty .empty) (.node 858639009 ⟨3,4,false,p1324,b1324⟩ .empty .empty))) (.node 1459001856 ⟨3,4,false,p1793,b1793⟩ (.node 1201703493 ⟨3,4,false,p1791,b1791⟩ (.node 1115937372 ⟨3,4,false,p1598,b1598⟩ .empty .empty) (.node 1287469614 ⟨3,4,false,p1792,b1792⟩ .empty .empty)) (.node 1630534098 ⟨3,4,false,p1955,b1955⟩ (.node 1544767977 ⟨3,4,false,p1954,b1954⟩ .empty .empty) (.node 1716300219 ⟨3,4,false,p2100,b2100⟩ .empty .empty))))
theorem b1012 : SubtreeBound4 4 4 false p1012 :=
  checkPartition4_sound d1012 _ _ _ _ (by decide +kernel)
noncomputable def p2261 : PartialMachine 4 := unpackPartial4 1366761
noncomputable def d2261 : SubtreeDB4 := (.node 1477893 ⟨3,3,false,p2542,b2542⟩ (.node 1431588 ⟨3,3,false,p2442,b2442⟩ (.node 1403805 ⟨3,3,false,p2264,b2264⟩ (.node 1394544 ⟨3,3,false,p2263,b2263⟩ (.node 1385283 ⟨3,3,false,p2262,b2262⟩ .empty .empty) .empty) (.node 1413066 ⟨3,4,false,p2345,b2345⟩ .empty .empty)) (.node 1450110 ⟨3,3,false,p2444,b2444⟩ (.node 1440849 ⟨3,3,false,p2443,b2443⟩ .empty .empty) (.node 1459371 ⟨3,4,false,p2445,b2445⟩ .empty .empty))) (.node 1524198 ⟨3,3,false,p2770,b2770⟩ (.node 1496415 ⟨3,3,false,p2544,b2544⟩ (.node 1487154 ⟨3,3,false,p2543,b2543⟩ .empty .empty) (.node 1505676 ⟨3,4,false,p2625,b2625⟩ .empty .empty)) (.node 1542720 ⟨3,3,false,p2932,b2932⟩ (.node 1533459 ⟨3,3,false,p2851,b2851⟩ .empty .empty) (.node 1551981 ⟨3,4,false,p2933,b2933⟩ .empty .empty))))
theorem b2261 : SubtreeBound4 4 3 false p2261 :=
  checkPartition4_sound d2261 _ _ _ _ (by decide +kernel)
noncomputable def p3094 : PartialMachine 4 := unpackPartial4 1561242
noncomputable def d3094 : SubtreeDB4 := (.node 1672374 ⟨3,3,false,p3615,b3615⟩ (.node 1626069 ⟨3,3,false,p3323,b3323⟩ (.node 1598286 ⟨3,3,false,p3097,b3097⟩ (.node 1589025 ⟨3,3,false,p3096,b3096⟩ (.node 1579764 ⟨3,3,false,p3095,b3095⟩ .empty .empty) .empty) (.node 1607547 ⟨3,4,false,p3178,b3178⟩ .empty .empty)) (.node 1644591 ⟨3,3,false,p3325,b3325⟩ (.node 1635330 ⟨3,3,false,p3324,b3324⟩ .empty .empty) (.node 1653852 ⟨3,4,false,p3406,b3406⟩ .empty .empty))) (.node 1718679 ⟨3,3,false,p3859,b3859⟩ (.node 1690896 ⟨3,3,false,p3617,b3617⟩ (.node 1681635 ⟨3,3,false,p3616,b3616⟩ .empty .empty) (.node 1700157 ⟨3,4,false,p3698,b3698⟩ .empty .empty)) (.node 1737201 ⟨3,3,false,p4021,b4021⟩ (.node 1727940 ⟨3,3,false,p3940,b3940⟩ .empty .empty) (.node 1746462 ⟨3,4,false,p4102,b4102⟩ .empty .empty))))
theorem b3094 : SubtreeBound4 4 3 false p3094 :=
  checkPartition4_sound d3094 _ _ _ _ (by decide +kernel)
noncomputable def p4343 : PartialMachine 4 := unpackPartial4 1755723
noncomputable def d4343 : SubtreeDB4 := (.node 50764935 ⟨3,3,false,p4672,b4672⟩ (.node 30344430 ⟨3,3,false,p4508,b4508⟩ (.node 18092127 ⟨3,3,false,p4426,b4426⟩ (.node 14008026 ⟨3,3,false,p4345,b4345⟩ (.node 9923925 ⟨3,3,false,p4344,b4344⟩ .empty .empty) .empty) (.node 22176228 ⟨3,4,false,p4427,b4427⟩ .empty .empty)) (.node 38512632 ⟨3,3,false,p4590,b4590⟩ (.node 34428531 ⟨3,3,false,p4509,b4509⟩ .empty .empty) (.node 42596733 ⟨3,4,false,p4591,b4591⟩ .empty .empty))) (.node 71185440 ⟨3,3,false,p4980,b4980⟩ (.node 58933137 ⟨3,3,false,p4834,b4834⟩ (.node 54849036 ⟨3,3,false,p4753,b4753⟩ .empty .empty) (.node 63017238 ⟨3,4,false,p4835,b4835⟩ .empty .empty)) (.node 79353642 ⟨3,3,false,p5062,b5062⟩ (.node 75269541 ⟨3,3,false,p5061,b5061⟩ .empty .empty) (.node 83437743 ⟨3,4,false,p5063,b5063⟩ .empty .empty))))
theorem b4343 : SubtreeBound4 4 3 false p4343 :=
  checkPartition4_sound d4343 _ _ _ _ (by decide +kernel)
noncomputable def p5192 : PartialMachine 4 := unpackPartial4 1950204
noncomputable def d5192 : SubtreeDB4 := (.node 1031143656 ⟨3,4,false,p5633,b5633⟩ (.node 602313051 ⟨3,4,false,p5341,b5341⟩ (.node 345014688 ⟨3,4,false,p5339,b5339⟩ (.node 259248567 ⟨3,4,false,p5194,b5194⟩ (.node 173482446 ⟨3,4,false,p5193,b5193⟩ .empty .empty) .empty) (.node 430780809 ⟨3,4,false,p5340,b5340⟩ .empty .empty)) (.node 773845293 ⟨3,4,false,p5423,b5423⟩ (.node 688079172 ⟨3,4,false,p5342,b5342⟩ .empty .empty) (.node 859611414 ⟨3,4,false,p5536,b5536⟩ .empty .empty))) (.node 1459974261 ⟨3,4,false,p6149,b6149⟩ (.node 1202675898 ⟨3,4,false,p5987,b5987⟩ (.node 1116909777 ⟨3,4,false,p5810,b5810⟩ .empty .empty) (.node 1288442019 ⟨3,4,false,p6148,b6148⟩ .empty .empty)) (.node 1631506503 ⟨3,4,false,p6439,b6439⟩ (.node 1545740382 ⟨3,4,false,p6310,b6310⟩ .empty .empty) (.node 1717272624 ⟨3,4,false,p6584,b6584⟩ .empty .empty))))
theorem b5192 : SubtreeBound4 4 4 false p5192 :=
  checkPartition4_sound d5192 _ _ _ _ (by decide +kernel)
noncomputable def p6713 : PartialMachine 4 := unpackPartial4 2339166
noncomputable def d6713 : SubtreeDB4 := (.node 2450298 ⟨3,3,false,p7138,b7138⟩ (.node 2403993 ⟨3,3,false,p6894,b6894⟩ (.node 2376210 ⟨3,3,false,p6716,b6716⟩ (.node 2366949 ⟨3,3,false,p6715,b6715⟩ (.node 2357688 ⟨3,3,false,p6714,b6714⟩ .empty .empty) .empty) (.node 2385471 ⟨3,4,false,p6797,b6797⟩ .empty .empty)) (.node 2422515 ⟨3,3,false,p6896,b6896⟩ (.node 2413254 ⟨3,3,false,p6895,b6895⟩ .empty .empty) (.node 2431776 ⟨3,4,false,p6977,b6977⟩ .empty .empty))) (.node 2496603 ⟨3,3,false,p7366,b7366⟩ (.node 2468820 ⟨3,3,false,p7140,b7140⟩ (.node 2459559 ⟨3,3,false,p7139,b7139⟩ .empty .empty) (.node 2478081 ⟨3,4,false,p7221,b7221⟩ .empty .empty)) (.node 2515125 ⟨3,3,false,p7528,b7528⟩ (.node 2505864 ⟨3,3,false,p7447,b7447⟩ .empty .empty) (.node 2524386 ⟨3,4,false,p7609,b7609⟩ .empty .empty))))
theorem b6713 : SubtreeBound4 4 3 false p6713 :=
  checkPartition4_sound d6713 _ _ _ _ (by decide +kernel)
noncomputable def p7850 : PartialMachine 4 := unpackPartial4 2533647
noncomputable def d7850 : SubtreeDB4 := (.node 2644779 ⟨3,3,false,p8323,b8323⟩ (.node 2598474 ⟨3,3,false,p8047,b8047⟩ (.node 2570691 ⟨3,3,false,p7853,b7853⟩ (.node 2561430 ⟨3,3,false,p7852,b7852⟩ (.node 2552169 ⟨3,3,false,p7851,b7851⟩ .empty .empty) .empty) (.node 2579952 ⟨3,4,false,p7934,b7934⟩ .empty .empty)) (.node 2616996 ⟨3,3,false,p8049,b8049⟩ (.node 2607735 ⟨3,3,false,p8048,b8048⟩ .empty .empty) (.node 2626257 ⟨3,4,false,p8130,b8130⟩ .empty .empty))) (.node 2691084 ⟨3,3,false,p8551,b8551⟩ (.node 2663301 ⟨3,3,false,p8325,b8325⟩ (.node 2654040 ⟨3,3,false,p8324,b8324⟩ .empty .empty) (.node 2672562 ⟨3,4,false,p8406,b8406⟩ .empty .empty)) (.node 2709606 ⟨3,3,false,p8713,b8713⟩ (.node 2700345 ⟨3,3,false,p8632,b8632⟩ .empty .empty) (.node 2718867 ⟨3,4,false,p8794,b8794⟩ .empty .empty))))
theorem b7850 : SubtreeBound4 4 3 false p7850 :=
  checkPartition4_sound d7850 _ _ _ _ (by decide +kernel)
noncomputable def p9052 : PartialMachine 4 := unpackPartial4 2922609
noncomputable def d9052 : SubtreeDB4 := (.node 1032116061 ⟨3,4,false,p9573,b9573⟩ (.node 603285456 ⟨3,4,false,p9201,b9201⟩ (.node 345987093 ⟨3,4,false,p9199,b9199⟩ (.node 260220972 ⟨3,4,false,p9054,b9054⟩ (.node 174454851 ⟨3,4,false,p9053,b9053⟩ .empty .empty) .empty) (.node 431753214 ⟨3,4,false,p9200,b9200⟩ .empty .empty)) (.node 774817698 ⟨3,4,false,p9299,b9299⟩ (.node 689051577 ⟨3,4,false,p9202,b9202⟩ .empty .empty) (.node 860583819 ⟨3,4,false,p9428,b9428⟩ .empty .empty))) (.node 1460946666 ⟨3,4,false,p9961,b9961⟩ (.node 1203648303 ⟨3,4,false,p9959,b9959⟩ (.node 1117882182 ⟨3,4,false,p9766,b9766⟩ .empty .empty) (.node 1289414424 ⟨3,4,false,p9960,b9960⟩ .empty .empty)) (.node 1632478908 ⟨3,4,false,p10299,b10299⟩ (.node 1546712787 ⟨3,4,false,p10106,b10106⟩ .empty .empty) (.node 1718245029 ⟨3,4,false,p10476,b10476⟩ .empty .empty))))
theorem b9052 : SubtreeBound4 4 4 false p9052 :=
  checkPartition4_sound d9052 _ _ _ _ (by decide +kernel)
noncomputable def p10653 : PartialMachine 4 := unpackPartial4 3311571
noncomputable def d10653 : SubtreeDB4 := (.node 3422703 ⟨3,3,false,p11302,b11302⟩ (.node 3376398 ⟨3,3,false,p11042,b11042⟩ (.node 3348615 ⟨3,3,false,p10736,b10736⟩ (.node 3339354 ⟨3,3,false,p10735,b10735⟩ (.node 3330093 ⟨3,3,false,p10654,b10654⟩ .empty .empty) .empty) (.node 3357876 ⟨3,4,false,p10817,b10817⟩ .empty .empty)) (.node 3394920 ⟨3,3,false,p11044,b11044⟩ (.node 3385659 ⟨3,3,false,p11043,b11043⟩ .empty .empty) (.node 3404181 ⟨3,4,false,p11125,b11125⟩ .empty .empty))) (.node 3469008 ⟨3,3,false,p11706,b11706⟩ (.node 3441225 ⟨3,3,false,p11384,b11384⟩ (.node 3431964 ⟨3,3,false,p11383,b11383⟩ .empty .empty) (.node 3450486 ⟨3,4,false,p11465,b11465⟩ .empty .empty)) (.node 3487530 ⟨3,3,false,p11868,b11868⟩ (.node 3478269 ⟨3,3,false,p11787,b11787⟩ .empty .empty) (.node 3496791 ⟨3,4,false,p11949,b11949⟩ .empty .empty))))
theorem b10653 : SubtreeBound4 4 3 false p10653 :=
  checkPartition4_sound d10653 _ _ _ _ (by decide +kernel)
noncomputable def p12143 : PartialMachine 4 := unpackPartial4 3700533
noncomputable def d12143 : SubtreeDB4 := (.node 52709745 ⟨3,3,false,p12632,b12632⟩ (.node 32289240 ⟨3,3,false,p12420,b12420⟩ (.node 20036937 ⟨3,3,false,p12226,b12226⟩ (.node 15952836 ⟨3,3,false,p12145,b12145⟩ (.node 11868735 ⟨3,3,false,p12144,b12144⟩ .empty .empty) .empty) (.node 24121038 ⟨3,4,false,p12227,b12227⟩ .empty .empty)) (.node 40457442 ⟨3,3,false,p12502,b12502⟩ (.node 36373341 ⟨3,3,false,p12421,b12421⟩ .empty .empty) (.node 44541543 ⟨3,4,false,p12503,b12503⟩ .empty .empty))) (.node 73130250 ⟨3,3,false,p13020,b13020⟩ (.node 60877947 ⟨3,3,false,p12794,b12794⟩ (.node 56793846 ⟨3,3,false,p12713,b12713⟩ .empty .empty) (.node 64962048 ⟨3,4,false,p12795,b12795⟩ .empty .empty)) (.node 81298452 ⟨3,3,false,p13182,b13182⟩ (.node 77214351 ⟨3,3,false,p13101,b13101⟩ .empty .empty) (.node 85382553 ⟨3,4,false,p13183,b13183⟩ .empty .empty))))
theorem b12143 : SubtreeBound4 4 3 false p12143 :=
  checkPartition4_sound d12143 _ _ _ _ (by decide +kernel)
noncomputable def p13328 : PartialMachine 4 := unpackPartial4 3895014
noncomputable def d13328 : SubtreeDB4 := (.node 1033088466 ⟨3,4,false,p14025,b14025⟩ (.node 604257861 ⟨3,4,false,p13733,b13733⟩ (.node 346959498 ⟨3,4,false,p13443,b13443⟩ (.node 261193377 ⟨3,4,false,p13330,b13330⟩ (.node 175427256 ⟨3,4,false,p13329,b13329⟩ .empty .empty) .empty) (.node 432725619 ⟨3,4,false,p13604,b13604⟩ .empty .empty)) (.node 775790103 ⟨3,4,false,p13847,b13847⟩ (.node 690023982 ⟨3,4,false,p13734,b13734⟩ .empty .empty) (.node 861556224 ⟨3,4,false,p13928,b13928⟩ .empty .empty))) (.node 1461919071 ⟨3,4,false,p14541,b14541⟩ (.node 1204620708 ⟨3,4,false,p14187,b14187⟩ (.node 1118854587 ⟨3,4,false,p14026,b14026⟩ .empty .empty) (.node 1290386829 ⟨3,4,false,p14380,b14380⟩ .empty .empty)) (.node 1633451313 ⟨3,4,false,p14895,b14895⟩ (.node 1547685192 ⟨3,4,false,p14702,b14702⟩ .empty .empty) (.node 1719217434 ⟨3,4,false,p15056,b15056⟩ .empty .empty))))
theorem b13328 : SubtreeBound4 4 4 false p13328 :=
  checkPartition4_sound d13328 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part145
