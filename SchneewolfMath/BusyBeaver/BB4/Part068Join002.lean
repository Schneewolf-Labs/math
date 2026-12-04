import SchneewolfMath.BusyBeaver.BB4.Part068Join000
import SchneewolfMath.BusyBeaver.BB4.Part068Join001
import SchneewolfMath.BusyBeaver.BB4.Part068Tree000
import SchneewolfMath.BusyBeaver.BB4.Part068Tree001
import SchneewolfMath.BusyBeaver.BB4.Part068Tree003
import SchneewolfMath.BusyBeaver.BB4.Part068Tree005
import SchneewolfMath.BusyBeaver.BB4.Part068Tree006
import SchneewolfMath.BusyBeaver.BB4.Part068Tree007
import SchneewolfMath.BusyBeaver.BB4.Part068Tree009
import SchneewolfMath.BusyBeaver.BB4.Part068Tree010
import SchneewolfMath.BusyBeaver.BB4.Part068Tree011
import SchneewolfMath.BusyBeaver.BB4.Part068Tree013
import SchneewolfMath.BusyBeaver.BB4.Part068Tree016
import SchneewolfMath.BusyBeaver.BB4.Part068Tree018
import SchneewolfMath.BusyBeaver.BB4.Part068Tree019
import SchneewolfMath.BusyBeaver.BB4.Part068Tree021
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part068
noncomputable def p4 : PartialMachine 4 := unpackPartial4 397454
noncomputable def d4 : SubtreeDB4 := (.node 1029590906 ⟨3,4,false,p13,b13⟩ (.node 600760301 ⟨3,4,false,p9,b9⟩ (.node 343461938 ⟨3,4,false,p7,b7⟩ (.node 257695817 ⟨3,4,false,p6,b6⟩ (.node 171929696 ⟨3,4,false,p5,b5⟩ .empty .empty) .empty) (.node 429228059 ⟨3,4,false,p8,b8⟩ .empty .empty)) (.node 772292543 ⟨3,4,false,p11,b11⟩ (.node 686526422 ⟨3,4,false,p10,b10⟩ .empty .empty) (.node 858058664 ⟨3,4,false,p12,b12⟩ .empty .empty))) (.node 1458421511 ⟨3,4,false,p417,b417⟩ (.node 1201123148 ⟨3,4,false,p255,b255⟩ (.node 1115357027 ⟨3,4,false,p78,b78⟩ .empty .empty) (.node 1286889269 ⟨3,4,false,p416,b416⟩ .empty .empty)) (.node 1629953753 ⟨3,4,false,p499,b499⟩ (.node 1544187632 ⟨3,4,false,p418,b418⟩ .empty .empty) (.node 1715719874 ⟨3,4,false,p500,b500⟩ .empty .empty))))
theorem b4 : SubtreeBound4 4 4 false p4 :=
  checkPartition4_sound d4 _ _ _ _ (by decide +kernel)
noncomputable def p504 : PartialMachine 4 := unpackPartial4 397559
noncomputable def d504 : SubtreeDB4 := (.node 1029591011 ⟨3,4,false,p513,b513⟩ (.node 600760406 ⟨3,4,false,p509,b509⟩ (.node 343462043 ⟨3,4,false,p507,b507⟩ (.node 257695922 ⟨3,4,false,p506,b506⟩ (.node 171929801 ⟨3,4,false,p505,b505⟩ .empty .empty) .empty) (.node 429228164 ⟨3,4,false,p508,b508⟩ .empty .empty)) (.node 772292648 ⟨3,4,false,p511,b511⟩ (.node 686526527 ⟨3,4,false,p510,b510⟩ .empty .empty) (.node 858058769 ⟨3,4,false,p512,b512⟩ .empty .empty))) (.node 1458421616 ⟨3,4,false,p837,b837⟩ (.node 1201123253 ⟨3,4,false,p691,b691⟩ (.node 1115357132 ⟨3,4,false,p578,b578⟩ .empty .empty) (.node 1286889374 ⟨3,4,false,p836,b836⟩ .empty .empty)) (.node 1629953858 ⟨3,4,false,p839,b839⟩ (.node 1544187737 ⟨3,4,false,p838,b838⟩ .empty .empty) (.node 1715719979 ⟨3,4,false,p840,b840⟩ .empty .empty))))
theorem b504 : SubtreeBound4 4 4 false p504 :=
  checkPartition4_sound d504 _ _ _ _ (by decide +kernel)
noncomputable def p841 : PartialMachine 4 := unpackPartial4 397601
noncomputable def d841 : SubtreeDB4 := (.node 508733 ⟨3,3,false,p978,b978⟩ (.node 462428 ⟨3,3,false,p910,b910⟩ (.node 434645 ⟨3,3,false,p844,b844⟩ (.node 425384 ⟨3,3,false,p843,b843⟩ (.node 416123 ⟨3,3,false,p842,b842⟩ .empty .empty) .empty) (.node 443906 ⟨3,4,false,p845,b845⟩ .empty .empty)) (.node 480950 ⟨3,3,false,p912,b912⟩ (.node 471689 ⟨3,3,false,p911,b911⟩ .empty .empty) (.node 490211 ⟨3,4,false,p913,b913⟩ .empty .empty))) (.node 555038 ⟨3,3,false,p1286,b1286⟩ (.node 527255 ⟨3,3,false,p1060,b1060⟩ (.node 517994 ⟨3,3,false,p979,b979⟩ .empty .empty) (.node 536516 ⟨3,4,false,p1141,b1141⟩ .empty .empty)) (.node 573560 ⟨3,3,false,p1288,b1288⟩ (.node 564299 ⟨3,3,false,p1287,b1287⟩ .empty .empty) (.node 582821 ⟨3,4,false,p1289,b1289⟩ .empty .empty))))
theorem b841 : SubtreeBound4 4 3 false p841 :=
  checkPartition4_sound d841 _ _ _ _ (by decide +kernel)
noncomputable def p1434 : PartialMachine 4 := unpackPartial4 397622
noncomputable def d1434 : SubtreeDB4 := (.node 49406834 ⟨3,3,false,p1731,b1731⟩ (.node 28986329 ⟨3,3,false,p1631,b1631⟩ (.node 16734026 ⟨3,3,false,p1517,b1517⟩ (.node 12649925 ⟨3,3,false,p1436,b1436⟩ (.node 8565824 ⟨3,3,false,p1435,b1435⟩ .empty .empty) .empty) (.node 20818127 ⟨3,4,false,p1518,b1518⟩ .empty .empty)) (.node 37154531 ⟨3,3,false,p1633,b1633⟩ (.node 33070430 ⟨3,3,false,p1632,b1632⟩ .empty .empty) (.node 41238632 ⟨3,4,false,p1634,b1634⟩ .empty .empty))) (.node 69827339 ⟨3,3,false,p1975,b1975⟩ (.node 57575036 ⟨3,3,false,p1813,b1813⟩ (.node 53490935 ⟨3,3,false,p1732,b1732⟩ .empty .empty) (.node 61659137 ⟨3,4,false,p1814,b1814⟩ .empty .empty)) (.node 77995541 ⟨3,3,false,p2057,b2057⟩ (.node 73911440 ⟨3,3,false,p1976,b1976⟩ .empty .empty) (.node 82079642 ⟨3,4,false,p2138,b2138⟩ .empty .empty))))
theorem b1434 : SubtreeBound4 4 3 false p1434 :=
  checkPartition4_sound d1434 _ _ _ _ (by decide +kernel)
noncomputable def p2299 : PartialMachine 4 := unpackPartial4 397643
noncomputable def d2299 : SubtreeDB4 := (.node 49406855 ⟨3,3,false,p2612,b2612⟩ (.node 28986350 ⟨3,3,false,p2496,b2496⟩ (.node 16734047 ⟨3,3,false,p2382,b2382⟩ (.node 12649946 ⟨3,3,false,p2301,b2301⟩ (.node 8565845 ⟨3,3,false,p2300,b2300⟩ .empty .empty) .empty) (.node 20818148 ⟨3,4,false,p2383,b2383⟩ .empty .empty)) (.node 37154552 ⟨3,3,false,p2498,b2498⟩ (.node 33070451 ⟨3,3,false,p2497,b2497⟩ .empty .empty) (.node 41238653 ⟨3,4,false,p2499,b2499⟩ .empty .empty))) (.node 69827360 ⟨3,3,false,p2856,b2856⟩ (.node 57575057 ⟨3,3,false,p2694,b2694⟩ (.node 53490956 ⟨3,3,false,p2613,b2613⟩ .empty .empty) (.node 61659158 ⟨3,4,false,p2695,b2695⟩ .empty .empty)) (.node 77995562 ⟨3,3,false,p2938,b2938⟩ (.node 73911461 ⟨3,3,false,p2857,b2857⟩ .empty .empty) (.node 82079663 ⟨3,4,false,p2939,b2939⟩ .empty .empty))))
theorem b2299 : SubtreeBound4 4 3 false p2299 :=
  checkPartition4_sound d2299 _ _ _ _ (by decide +kernel)
noncomputable def p3148 : PartialMachine 4 := unpackPartial4 397664
noncomputable def d3148 : SubtreeDB4 := (.node 1029591116 ⟨3,4,false,p3509,b3509⟩ (.node 600760511 ⟨3,4,false,p3297,b3297⟩ (.node 343462148 ⟨3,4,false,p3295,b3295⟩ (.node 257696027 ⟨3,4,false,p3294,b3294⟩ (.node 171929906 ⟨3,4,false,p3149,b3149⟩ .empty .empty) .empty) (.node 429228269 ⟨3,4,false,p3296,b3296⟩ .empty .empty)) (.node 772292753 ⟨3,4,false,p3363,b3363⟩ (.node 686526632 ⟨3,4,false,p3298,b3298⟩ .empty .empty) (.node 858058874 ⟨3,4,false,p3428,b3428⟩ .empty .empty))) (.node 1458421721 ⟨3,4,false,p4041,b4041⟩ (.node 1201123358 ⟨3,4,false,p3863,b3863⟩ (.node 1115357237 ⟨3,4,false,p3670,b3670⟩ .empty .empty) (.node 1286889479 ⟨3,4,false,p4040,b4040⟩ .empty .empty)) (.node 1629953963 ⟨3,4,false,p4363,b4363⟩ (.node 1544187842 ⟨3,4,false,p4202,b4202⟩ .empty .empty) (.node 1715720084 ⟨3,4,false,p4492,b4492⟩ .empty .empty))))
theorem b3148 : SubtreeBound4 4 4 false p3148 :=
  checkPartition4_sound d3148 _ _ _ _ (by decide +kernel)
noncomputable def p4608 : PartialMachine 4 := unpackPartial4 397769
noncomputable def d4608 : SubtreeDB4 := (.node 1029591221 ⟨3,4,false,p4777,b4777⟩ (.node 600760616 ⟨3,4,false,p4773,b4773⟩ (.node 343462253 ⟨3,4,false,p4659,b4659⟩ (.node 257696132 ⟨3,4,false,p4610,b4610⟩ (.node 171930011 ⟨3,4,false,p4609,b4609⟩ .empty .empty) .empty) (.node 429228374 ⟨3,4,false,p4708,b4708⟩ .empty .empty)) (.node 772292858 ⟨3,4,false,p4775,b4775⟩ (.node 686526737 ⟨3,4,false,p4774,b4774⟩ .empty .empty) (.node 858058979 ⟨3,4,false,p4776,b4776⟩ .empty .empty))) (.node 1458421826 ⟨3,4,false,p5357,b5357⟩ (.node 1201123463 ⟨3,4,false,p5067,b5067⟩ (.node 1115357342 ⟨3,4,false,p4906,b4906⟩ .empty .empty) (.node 1286889584 ⟨3,4,false,p5212,b5212⟩ .empty .empty)) (.node 1629954068 ⟨3,4,false,p5359,b5359⟩ (.node 1544187947 ⟨3,4,false,p5358,b5358⟩ .empty .empty) (.node 1715720189 ⟨3,4,false,p5360,b5360⟩ .empty .empty))))
theorem b4608 : SubtreeBound4 4 4 false p4608 :=
  checkPartition4_sound d4608 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part068
