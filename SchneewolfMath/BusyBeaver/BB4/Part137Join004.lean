import SchneewolfMath.BusyBeaver.BB4.Part137Join000
import SchneewolfMath.BusyBeaver.BB4.Part137Join001
import SchneewolfMath.BusyBeaver.BB4.Part137Join002
import SchneewolfMath.BusyBeaver.BB4.Part137Join003
import SchneewolfMath.BusyBeaver.BB4.Part137Tree000
import SchneewolfMath.BusyBeaver.BB4.Part137Tree001
import SchneewolfMath.BusyBeaver.BB4.Part137Tree002
import SchneewolfMath.BusyBeaver.BB4.Part137Tree003
import SchneewolfMath.BusyBeaver.BB4.Part137Tree004
import SchneewolfMath.BusyBeaver.BB4.Part137Tree006
import SchneewolfMath.BusyBeaver.BB4.Part137Tree007
import SchneewolfMath.BusyBeaver.BB4.Part137Tree008
import SchneewolfMath.BusyBeaver.BB4.Part137Tree009
import SchneewolfMath.BusyBeaver.BB4.Part137Tree010
import SchneewolfMath.BusyBeaver.BB4.Part137Tree011
import SchneewolfMath.BusyBeaver.BB4.Part137Tree012
import SchneewolfMath.BusyBeaver.BB4.Part137Tree013
import SchneewolfMath.BusyBeaver.BB4.Part137Tree014
import SchneewolfMath.BusyBeaver.BB4.Part137Tree016
import SchneewolfMath.BusyBeaver.BB4.Part137Tree018
import SchneewolfMath.BusyBeaver.BB4.Part137Tree019
import SchneewolfMath.BusyBeaver.BB4.Part137Tree021
import SchneewolfMath.BusyBeaver.BB4.Part137Tree024
import SchneewolfMath.BusyBeaver.BB4.Part137Tree025
import SchneewolfMath.BusyBeaver.BB4.Part137Tree026
import SchneewolfMath.BusyBeaver.BB4.Part137Tree029
import SchneewolfMath.BusyBeaver.BB4.Part137Tree030
import SchneewolfMath.BusyBeaver.BB4.Part137Tree032
import SchneewolfMath.BusyBeaver.BB4.Part137Tree033
import SchneewolfMath.BusyBeaver.BB4.Part137Tree034
import SchneewolfMath.BusyBeaver.BB4.Part137Tree035
import SchneewolfMath.BusyBeaver.BB4.Part137Tree036
import SchneewolfMath.BusyBeaver.BB4.Part137Tree042
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def p1 : PartialMachine 4 := unpackPartial4 10894923
noncomputable def d1 : SubtreeDB4 := (.node 10895175 ⟨3,3,false,p442,b442⟩ (.node 10895070 ⟨3,3,false,p198,b198⟩ (.node 10895007 ⟨3,3,false,p84,b84⟩ (.node 10894986 ⟨3,3,false,p3,b3⟩ (.node 10894965 ⟨3,3,false,p2,b2⟩ .empty .empty) .empty) (.node 10895028 ⟨3,4,false,p85,b85⟩ .empty .empty)) (.node 10895112 ⟨3,3,false,p280,b280⟩ (.node 10895091 ⟨3,3,false,p279,b279⟩ .empty .empty) (.node 10895133 ⟨3,4,false,p281,b281⟩ .empty .empty))) (.node 10895280 ⟨3,3,false,p798,b798⟩ (.node 10895217 ⟨3,3,false,p604,b604⟩ (.node 10895196 ⟨3,3,false,p523,b523⟩ .empty .empty) (.node 10895238 ⟨3,4,false,p605,b605⟩ .empty .empty)) (.node 10895322 ⟨3,3,false,p880,b880⟩ (.node 10895301 ⟨3,3,false,p879,b879⟩ .empty .empty) (.node 10895343 ⟨3,4,false,p881,b881⟩ .empty .empty))))
theorem b1 : SubtreeBound4 4 3 false p1 :=
  checkPartition4_sound d1 _ _ _ _ (by decide +kernel)
noncomputable def p1076 : PartialMachine 4 := unpackPartial4 23147226
noncomputable def d1076 : SubtreeDB4 := (.node 1052340678 ⟨3,4,false,p1357,b1357⟩ (.node 623510073 ⟨3,4,false,p1081,b1081⟩ (.node 366211710 ⟨3,4,false,p1079,b1079⟩ (.node 280445589 ⟨3,4,false,p1078,b1078⟩ (.node 194679468 ⟨3,4,false,p1077,b1077⟩ .empty .empty) .empty) (.node 451977831 ⟨3,4,false,p1080,b1080⟩ .empty .empty)) (.node 795042315 ⟨3,4,false,p1259,b1259⟩ (.node 709276194 ⟨3,4,false,p1258,b1258⟩ .empty .empty) (.node 880808436 ⟨3,4,false,p1260,b1260⟩ .empty .empty))) (.node 1481171283 ⟨3,4,false,p1553,b1553⟩ (.node 1223872920 ⟨3,4,false,p1551,b1551⟩ (.node 1138106799 ⟨3,4,false,p1550,b1550⟩ .empty .empty) (.node 1309639041 ⟨3,4,false,p1552,b1552⟩ .empty .empty)) (.node 1652703525 ⟨3,4,false,p1955,b1955⟩ (.node 1566937404 ⟨3,4,false,p1794,b1794⟩ .empty .empty) (.node 1738469646 ⟨3,4,false,p1956,b1956⟩ .empty .empty))))
theorem b1076 : SubtreeBound4 4 4 false p1076 :=
  checkPartition4_sound d1076 _ _ _ _ (by decide +kernel)
noncomputable def p2101 : PartialMachine 4 := unpackPartial4 31315428
noncomputable def d2101 : SubtreeDB4 := (.node 31315680 ⟨3,3,false,p2414,b2414⟩ (.node 31315575 ⟨3,3,false,p2218,b2218⟩ (.node 31315512 ⟨3,3,false,p2104,b2104⟩ (.node 31315491 ⟨3,3,false,p2103,b2103⟩ (.node 31315470 ⟨3,3,false,p2102,b2102⟩ .empty .empty) .empty) (.node 31315533 ⟨3,4,false,p2105,b2105⟩ .empty .empty)) (.node 31315617 ⟨3,3,false,p2300,b2300⟩ (.node 31315596 ⟨3,3,false,p2219,b2219⟩ .empty .empty) (.node 31315638 ⟨3,4,false,p2301,b2301⟩ .empty .empty))) (.node 31315785 ⟨3,3,false,p2610,b2610⟩ (.node 31315722 ⟨3,3,false,p2496,b2496⟩ (.node 31315701 ⟨3,3,false,p2495,b2495⟩ .empty .empty) (.node 31315743 ⟨3,4,false,p2497,b2497⟩ .empty .empty)) (.node 31315827 ⟨3,3,false,p2692,b2692⟩ (.node 31315806 ⟨3,3,false,p2611,b2611⟩ .empty .empty) (.node 31315848 ⟨3,4,false,p2693,b2693⟩ .empty .empty))))
theorem b2101 : SubtreeBound4 4 3 false p2101 :=
  checkPartition4_sound d2101 _ _ _ _ (by decide +kernel)
noncomputable def p2870 : PartialMachine 4 := unpackPartial4 35399529
noncomputable def d2870 : SubtreeDB4 := (.node 35510661 ⟨3,3,false,p3167,b3167⟩ (.node 35464356 ⟨3,3,false,p2971,b2971⟩ (.node 35436573 ⟨3,3,false,p2873,b2873⟩ (.node 35427312 ⟨3,3,false,p2872,b2872⟩ (.node 35418051 ⟨3,3,false,p2871,b2871⟩ .empty .empty) .empty) (.node 35445834 ⟨3,4,false,p2874,b2874⟩ .empty .empty)) (.node 35482878 ⟨3,3,false,p3053,b3053⟩ (.node 35473617 ⟨3,3,false,p3052,b3052⟩ .empty .empty) (.node 35492139 ⟨3,4,false,p3054,b3054⟩ .empty .empty))) (.node 35556966 ⟨3,3,false,p3379,b3379⟩ (.node 35529183 ⟨3,3,false,p3249,b3249⟩ (.node 35519922 ⟨3,3,false,p3248,b3248⟩ .empty .empty) (.node 35538444 ⟨3,4,false,p3250,b3250⟩ .empty .empty)) (.node 35575488 ⟨3,3,false,p3461,b3461⟩ (.node 35566227 ⟨3,3,false,p3460,b3460⟩ .empty .empty) (.node 35584749 ⟨3,4,false,p3462,b3462⟩ .empty .empty))))
theorem b2870 : SubtreeBound4 4 3 false p2870 :=
  checkPartition4_sound d2870 _ _ _ _ (by decide +kernel)
noncomputable def p3640 : PartialMachine 4 := unpackPartial4 43567731
noncomputable def d3640 : SubtreeDB4 := (.node 21656630223 ⟨3,4,false,p4033,b4033⟩ (.node 12651187518 ⟨3,4,false,p3741,b3741⟩ (.node 7247921895 ⟨3,4,false,p3675,b3675⟩ (.node 5446833354 ⟨3,4,false,p3674,b3674⟩ (.node 3645744813 ⟨3,4,false,p3641,b3641⟩ .empty .empty) .empty) (.node 9049010436 ⟨3,4,false,p3676,b3676⟩ .empty .empty)) (.node 16253364600 ⟨3,4,false,p3967,b3967⟩ (.node 14452276059 ⟨3,4,false,p3854,b3854⟩ .empty .empty) (.node 18054453141 ⟨3,4,false,p4000,b4000⟩ .empty .empty))) (.node 30662072928 ⟨3,4,false,p4325,b4325⟩ (.node 25258807305 ⟨3,4,false,p4227,b4227⟩ (.node 23457718764 ⟨3,4,false,p4194,b4194⟩ .empty .empty) (.node 27059895846 ⟨3,4,false,p4228,b4228⟩ .empty .empty)) (.node 34264250010 ⟨3,4,false,p4551,b4551⟩ (.node 32463161469 ⟨3,4,false,p4454,b4454⟩ .empty .empty) (.node 36065338551 ⟨3,4,false,p4584,b4584⟩ .empty .empty))))
theorem b3640 : SubtreeBound4 4 4 false p3640 :=
  checkPartition4_sound d3640 _ _ _ _ (by decide +kernel)
noncomputable def p4665 : PartialMachine 4 := unpackPartial4 51735933
noncomputable def d4665 : SubtreeDB4 := (.node 51847065 ⟨3,3,false,p5250,b5250⟩ (.node 51800760 ⟨3,3,false,p4862,b4862⟩ (.node 51772977 ⟨3,3,false,p4748,b4748⟩ (.node 51763716 ⟨3,3,false,p4747,b4747⟩ (.node 51754455 ⟨3,3,false,p4666,b4666⟩ .empty .empty) .empty) (.node 51782238 ⟨3,4,false,p4749,b4749⟩ .empty .empty)) (.node 51819282 ⟨3,3,false,p4944,b4944⟩ (.node 51810021 ⟨3,3,false,p4943,b4943⟩ .empty .empty) (.node 51828543 ⟨3,4,false,p5025,b5025⟩ .empty .empty))) (.node 51893370 ⟨3,3,false,p5494,b5494⟩ (.node 51865587 ⟨3,3,false,p5332,b5332⟩ (.node 51856326 ⟨3,3,false,p5331,b5331⟩ .empty .empty) (.node 51874848 ⟨3,4,false,p5333,b5333⟩ .empty .empty)) (.node 51911892 ⟨3,3,false,p5656,b5656⟩ (.node 51902631 ⟨3,3,false,p5575,b5575⟩ .empty .empty) (.node 51921153 ⟨3,4,false,p5737,b5737⟩ .empty .empty))))
theorem b4665 : SubtreeBound4 4 3 false p4665 :=
  checkPartition4_sound d4665 _ _ _ _ (by decide +kernel)
noncomputable def p5996 : PartialMachine 4 := unpackPartial4 63988236
noncomputable def d5996 : SubtreeDB4 := (.node 1093181688 ⟨3,4,false,p6485,b6485⟩ (.node 664351083 ⟨3,4,false,p6065,b6065⟩ (.node 407052720 ⟨3,4,false,p6063,b6063⟩ (.node 321286599 ⟨3,4,false,p6062,b6062⟩ (.node 235520478 ⟨3,4,false,p5997,b5997⟩ .empty .empty) .empty) (.node 492818841 ⟨3,4,false,p6064,b6064⟩ .empty .empty)) (.node 835883325 ⟨3,4,false,p6371,b6371⟩ (.node 750117204 ⟨3,4,false,p6226,b6226⟩ .empty .empty) (.node 921649446 ⟨3,4,false,p6372,b6372⟩ .empty .empty))) (.node 1522012293 ⟨3,4,false,p6681,b6681⟩ (.node 1264713930 ⟨3,4,false,p6679,b6679⟩ (.node 1178947809 ⟨3,4,false,p6678,b6678⟩ .empty .empty) (.node 1350480051 ⟨3,4,false,p6680,b6680⟩ .empty .empty)) (.node 1693544535 ⟨3,4,false,p7083,b7083⟩ (.node 1607778414 ⟨3,4,false,p6890,b6890⟩ .empty .empty) (.node 1779310656 ⟨3,4,false,p7196,b7196⟩ .empty .empty))))
theorem b5996 : SubtreeBound4 4 4 false p5996 :=
  checkPartition4_sound d5996 _ _ _ _ (by decide +kernel)
noncomputable def p7341 : PartialMachine 4 := unpackPartial4 72156438
noncomputable def d7341 : SubtreeDB4 := (.node 72156690 ⟨3,3,false,p7878,b7878⟩ (.node 72156585 ⟨3,3,false,p7650,b7650⟩ (.node 72156522 ⟨3,3,false,p7424,b7424⟩ (.node 72156501 ⟨3,3,false,p7343,b7343⟩ (.node 72156480 ⟨3,3,false,p7342,b7342⟩ .empty .empty) .empty) (.node 72156543 ⟨3,4,false,p7505,b7505⟩ .empty .empty)) (.node 72156627 ⟨3,3,false,p7732,b7732⟩ (.node 72156606 ⟨3,3,false,p7651,b7651⟩ .empty .empty) (.node 72156648 ⟨3,4,false,p7733,b7733⟩ .empty .empty))) (.node 72156795 ⟨3,3,false,p8202,b8202⟩ (.node 72156732 ⟨3,3,false,p8040,b8040⟩ (.node 72156711 ⟨3,3,false,p7959,b7959⟩ .empty .empty) (.node 72156753 ⟨3,4,false,p8041,b8041⟩ .empty .empty)) (.node 72156837 ⟨3,3,false,p8284,b8284⟩ (.node 72156816 ⟨3,3,false,p8203,b8203⟩ .empty .empty) (.node 72156858 ⟨3,4,false,p8285,b8285⟩ .empty .empty))))
theorem b7341 : SubtreeBound4 4 3 false p7341 :=
  checkPartition4_sound d7341 _ _ _ _ (by decide +kernel)
noncomputable def p8462 : PartialMachine 4 := unpackPartial4 76240539
noncomputable def d8462 : SubtreeDB4 := (.node 76351671 ⟨3,3,false,p8839,b8839⟩ (.node 76305366 ⟨3,3,false,p8627,b8627⟩ (.node 76277583 ⟨3,3,false,p8545,b8545⟩ (.node 76268322 ⟨3,3,false,p8544,b8544⟩ (.node 76259061 ⟨3,3,false,p8463,b8463⟩ .empty .empty) .empty) (.node 76286844 ⟨3,4,false,p8546,b8546⟩ .empty .empty)) (.node 76323888 ⟨3,3,false,p8709,b8709⟩ (.node 76314627 ⟨3,3,false,p8708,b8708⟩ .empty .empty) (.node 76333149 ⟨3,4,false,p8710,b8710⟩ .empty .empty))) (.node 76397976 ⟨3,3,false,p9051,b9051⟩ (.node 76370193 ⟨3,3,false,p8921,b8921⟩ (.node 76360932 ⟨3,3,false,p8920,b8920⟩ .empty .empty) (.node 76379454 ⟨3,4,false,p8922,b8922⟩ .empty .empty)) (.node 76416498 ⟨3,3,false,p9133,b9133⟩ (.node 76407237 ⟨3,3,false,p9132,b9132⟩ .empty .empty) (.node 76425759 ⟨3,4,false,p9134,b9134⟩ .empty .empty))))
theorem b8462 : SubtreeBound4 4 3 false p8462 :=
  checkPartition4_sound d8462 _ _ _ _ (by decide +kernel)
noncomputable def p9312 : PartialMachine 4 := unpackPartial4 84408741
noncomputable def d9312 : SubtreeDB4 := (.node 21697471233 ⟨3,4,false,p10265,b10265⟩ (.node 12692028528 ⟨3,4,false,p9829,b9829⟩ (.node 7288762905 ⟨3,4,false,p9635,b9635⟩ (.node 5487674364 ⟨3,4,false,p9490,b9490⟩ (.node 3686585823 ⟨3,4,false,p9313,b9313⟩ .empty .empty) .empty) (.node 9089851446 ⟨3,4,false,p9780,b9780⟩ .empty .empty)) (.node 16294205610 ⟨3,4,false,p10135,b10135⟩ (.node 14493117069 ⟨3,4,false,p9974,b9974⟩ .empty .empty) (.node 18095294151 ⟨3,4,false,p10216,b10216⟩ .empty .empty))) (.node 30702913938 ⟨3,4,false,p10701,b10701⟩ (.node 25299648315 ⟨3,4,false,p10587,b10587⟩ (.node 23498559774 ⟨3,4,false,p10426,b10426⟩ .empty .empty) (.node 27100736856 ⟨3,4,false,p10588,b10588⟩ .empty .empty)) (.node 34305091020 ⟨3,4,false,p10927,b10927⟩ (.node 32504002479 ⟨3,4,false,p10830,b10830⟩ .empty .empty) (.node 36106179561 ⟨3,4,false,p11008,b11008⟩ .empty .empty))))
theorem b9312 : SubtreeBound4 4 4 false p9312 :=
  checkPartition4_sound d9312 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part137
