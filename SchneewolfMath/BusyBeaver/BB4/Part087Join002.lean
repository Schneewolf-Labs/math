import SchneewolfMath.BusyBeaver.BB4.Part087Join000
import SchneewolfMath.BusyBeaver.BB4.Part087Join001
import SchneewolfMath.BusyBeaver.BB4.Part087Tree000
import SchneewolfMath.BusyBeaver.BB4.Part087Tree001
import SchneewolfMath.BusyBeaver.BB4.Part087Tree002
import SchneewolfMath.BusyBeaver.BB4.Part087Tree003
import SchneewolfMath.BusyBeaver.BB4.Part087Tree006
import SchneewolfMath.BusyBeaver.BB4.Part087Tree008
import SchneewolfMath.BusyBeaver.BB4.Part087Tree010
import SchneewolfMath.BusyBeaver.BB4.Part087Tree011
import SchneewolfMath.BusyBeaver.BB4.Part087Tree012
import SchneewolfMath.BusyBeaver.BB4.Part087Tree015
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part087
noncomputable def p4 : PartialMachine 4 := unpackPartial4 973389
noncomputable def d4 : SubtreeDB4 := (.node 1030166841 ⟨3,4,false,p13,b13⟩ (.node 601336236 ⟨3,4,false,p9,b9⟩ (.node 344037873 ⟨3,4,false,p7,b7⟩ (.node 258271752 ⟨3,4,false,p6,b6⟩ (.node 172505631 ⟨3,4,false,p5,b5⟩ .empty .empty) .empty) (.node 429803994 ⟨3,4,false,p8,b8⟩ .empty .empty)) (.node 772868478 ⟨3,4,false,p11,b11⟩ (.node 687102357 ⟨3,4,false,p10,b10⟩ .empty .empty) (.node 858634599 ⟨3,4,false,p12,b12⟩ .empty .empty))) (.node 1458997446 ⟨3,4,false,p193,b193⟩ (.node 1201699083 ⟨3,4,false,p191,b191⟩ (.node 1115932962 ⟨3,4,false,p190,b190⟩ .empty .empty) (.node 1287465204 ⟨3,4,false,p192,b192⟩ .empty .empty)) (.node 1630529688 ⟨3,4,false,p259,b259⟩ (.node 1544763567 ⟨3,4,false,p258,b258⟩ .empty .empty) (.node 1716295809 ⟨3,4,false,p324,b324⟩ .empty .empty))))
theorem b4 : SubtreeBound4 4 4 false p4 :=
  checkPartition4_sound d4 _ _ _ _ (by decide +kernel)
noncomputable def p328 : PartialMachine 4 := unpackPartial4 1945794
noncomputable def d328 : SubtreeDB4 := (.node 1031139246 ⟨3,4,false,p337,b337⟩ (.node 602308641 ⟨3,4,false,p333,b333⟩ (.node 345010278 ⟨3,4,false,p331,b331⟩ (.node 259244157 ⟨3,4,false,p330,b330⟩ (.node 173478036 ⟨3,4,false,p329,b329⟩ .empty .empty) .empty) (.node 430776399 ⟨3,4,false,p332,b332⟩ .empty .empty)) (.node 773840883 ⟨3,4,false,p335,b335⟩ (.node 688074762 ⟨3,4,false,p334,b334⟩ .empty .empty) (.node 859607004 ⟨3,4,false,p336,b336⟩ .empty .empty))) (.node 1459969851 ⟨3,4,false,p549,b549⟩ (.node 1202671488 ⟨3,4,false,p483,b483⟩ (.node 1116905367 ⟨3,4,false,p482,b482⟩ .empty .empty) (.node 1288437609 ⟨3,4,false,p548,b548⟩ .empty .empty)) (.node 1631502093 ⟨3,4,false,p615,b615⟩ (.node 1545735972 ⟨3,4,false,p614,b614⟩ .empty .empty) (.node 1717268214 ⟨3,4,false,p616,b616⟩ .empty .empty))))
theorem b328 : SubtreeBound4 4 4 false p328 :=
  checkPartition4_sound d328 _ _ _ _ (by decide +kernel)
noncomputable def p617 : PartialMachine 4 := unpackPartial4 2334756
noncomputable def d617 : SubtreeDB4 := (.node 2445888 ⟨3,3,false,p978,b978⟩ (.node 2399583 ⟨3,3,false,p798,b798⟩ (.node 2371800 ⟨3,3,false,p620,b620⟩ (.node 2362539 ⟨3,3,false,p619,b619⟩ (.node 2353278 ⟨3,3,false,p618,b618⟩ .empty .empty) .empty) (.node 2381061 ⟨3,4,false,p701,b701⟩ .empty .empty)) (.node 2418105 ⟨3,3,false,p880,b880⟩ (.node 2408844 ⟨3,3,false,p799,b799⟩ .empty .empty) (.node 2427366 ⟨3,4,false,p881,b881⟩ .empty .empty))) (.node 2492193 ⟨3,3,false,p1206,b1206⟩ (.node 2464410 ⟨3,3,false,p980,b980⟩ (.node 2455149 ⟨3,3,false,p979,b979⟩ .empty .empty) (.node 2473671 ⟨3,4,false,p1061,b1061⟩ .empty .empty)) (.node 2510715 ⟨3,3,false,p1368,b1368⟩ (.node 2501454 ⟨3,3,false,p1287,b1287⟩ .empty .empty) (.node 2519976 ⟨3,4,false,p1449,b1449⟩ .empty .empty))))
theorem b617 : SubtreeBound4 4 3 false p617 :=
  checkPartition4_sound d617 _ _ _ _ (by decide +kernel)
noncomputable def p1660 : PartialMachine 4 := unpackPartial4 2918199
noncomputable def d1660 : SubtreeDB4 := (.node 1032111651 ⟨3,4,false,p1845,b1845⟩ (.node 603281046 ⟨3,4,false,p1665,b1665⟩ (.node 345982683 ⟨3,4,false,p1663,b1663⟩ (.node 260216562 ⟨3,4,false,p1662,b1662⟩ (.node 174450441 ⟨3,4,false,p1661,b1661⟩ .empty .empty) .empty) (.node 431748804 ⟨3,4,false,p1664,b1664⟩ .empty .empty)) (.node 774813288 ⟨3,4,false,p1731,b1731⟩ (.node 689047167 ⟨3,4,false,p1666,b1666⟩ .empty .empty) (.node 860579409 ⟨3,4,false,p1780,b1780⟩ .empty .empty))) (.node 1460942256 ⟨3,4,false,p2057,b2057⟩ (.node 1203643893 ⟨3,4,false,p2055,b2055⟩ (.node 1117877772 ⟨3,4,false,p2054,b2054⟩ .empty .empty) (.node 1289410014 ⟨3,4,false,p2056,b2056⟩ .empty .empty)) (.node 1632474498 ⟨3,4,false,p2299,b2299⟩ (.node 1546708377 ⟨3,4,false,p2106,b2106⟩ .empty .empty) (.node 1718240619 ⟨3,4,false,p2444,b2444⟩ .empty .empty))))
theorem b1660 : SubtreeBound4 4 4 false p1660 :=
  checkPartition4_sound d1660 _ _ _ _ (by decide +kernel)
noncomputable def p2589 : PartialMachine 4 := unpackPartial4 3307161
noncomputable def d2589 : SubtreeDB4 := (.node 52316373 ⟨3,3,false,p2678,b2678⟩ (.node 31895868 ⟨3,3,false,p2642,b2642⟩ (.node 19643565 ⟨3,3,false,p2592,b2592⟩ (.node 15559464 ⟨3,3,false,p2591,b2591⟩ (.node 11475363 ⟨3,3,false,p2590,b2590⟩ .empty .empty) .empty) (.node 23727666 ⟨3,4,false,p2593,b2593⟩ .empty .empty)) (.node 40064070 ⟨3,3,false,p2644,b2644⟩ (.node 35979969 ⟨3,3,false,p2643,b2643⟩ .empty .empty) (.node 44148171 ⟨3,4,false,p2645,b2645⟩ .empty .empty))) (.node 72736878 ⟨3,3,false,p2890,b2890⟩ (.node 60484575 ⟨3,3,false,p2760,b2760⟩ (.node 56400474 ⟨3,3,false,p2759,b2759⟩ .empty .empty) (.node 64568676 ⟨3,4,false,p2761,b2761⟩ .empty .empty)) (.node 80905080 ⟨3,3,false,p2892,b2892⟩ (.node 76820979 ⟨3,3,false,p2891,b2891⟩ .empty .empty) (.node 84989181 ⟨3,4,false,p2893,b2893⟩ .empty .empty))))
theorem b2589 : SubtreeBound4 4 3 false p2589 :=
  checkPartition4_sound d2589 _ _ _ _ (by decide +kernel)
noncomputable def p3008 : PartialMachine 4 := unpackPartial4 3890604
noncomputable def d3008 : SubtreeDB4 := (.node 1033084056 ⟨3,4,false,p3241,b3241⟩ (.node 604253451 ⟨3,4,false,p3173,b3173⟩ (.node 346955088 ⟨3,4,false,p3059,b3059⟩ (.node 261188967 ⟨3,4,false,p3010,b3010⟩ (.node 175422846 ⟨3,4,false,p3009,b3009⟩ .empty .empty) .empty) (.node 432721209 ⟨3,4,false,p3108,b3108⟩ .empty .empty)) (.node 775785693 ⟨3,4,false,p3239,b3239⟩ (.node 690019572 ⟨3,4,false,p3174,b3174⟩ .empty .empty) (.node 861551814 ⟨3,4,false,p3240,b3240⟩ .empty .empty))) (.node 1461914661 ⟨3,4,false,p3645,b3645⟩ (.node 1204616298 ⟨3,4,false,p3371,b3371⟩ (.node 1118850177 ⟨3,4,false,p3242,b3242⟩ .empty .empty) (.node 1290382419 ⟨3,4,false,p3516,b3516⟩ .empty .empty)) (.node 1633446903 ⟨3,4,false,p3807,b3807⟩ (.node 1547680782 ⟨3,4,false,p3742,b3742⟩ .empty .empty) (.node 1719213024 ⟨3,4,false,p3808,b3808⟩ .empty .empty))))
theorem b3008 : SubtreeBound4 4 4 false p3008 :=
  checkPartition4_sound d3008 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part087
