import SchneewolfMath.BusyBeaver.BB4.Part186Join000
import SchneewolfMath.BusyBeaver.BB4.Part186Join001
import SchneewolfMath.BusyBeaver.BB4.Part186Join002
import SchneewolfMath.BusyBeaver.BB4.Part186Tree000
import SchneewolfMath.BusyBeaver.BB4.Part186Tree001
import SchneewolfMath.BusyBeaver.BB4.Part186Tree002
import SchneewolfMath.BusyBeaver.BB4.Part186Tree003
import SchneewolfMath.BusyBeaver.BB4.Part186Tree005
import SchneewolfMath.BusyBeaver.BB4.Part186Tree006
import SchneewolfMath.BusyBeaver.BB4.Part186Tree007
import SchneewolfMath.BusyBeaver.BB4.Part186Tree008
import SchneewolfMath.BusyBeaver.BB4.Part186Tree009
import SchneewolfMath.BusyBeaver.BB4.Part186Tree010
import SchneewolfMath.BusyBeaver.BB4.Part186Tree011
import SchneewolfMath.BusyBeaver.BB4.Part186Tree012
import SchneewolfMath.BusyBeaver.BB4.Part186Tree013
import SchneewolfMath.BusyBeaver.BB4.Part186Tree014
import SchneewolfMath.BusyBeaver.BB4.Part186Tree015
import SchneewolfMath.BusyBeaver.BB4.Part186Tree016
import SchneewolfMath.BusyBeaver.BB4.Part186Tree021
import SchneewolfMath.BusyBeaver.BB4.Part186Tree023
import SchneewolfMath.BusyBeaver.BB4.Part186Tree025
import SchneewolfMath.BusyBeaver.BB4.Part186Tree028
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part186
noncomputable def p1 : PartialMachine 4 := unpackPartial4 610362
noncomputable def d1 : SubtreeDB4 := (.node 610614 ⟨3,3,false,p90,b90⟩ (.node 610509 ⟨3,3,false,p54,b54⟩ (.node 610446 ⟨3,3,false,p4,b4⟩ (.node 610425 ⟨3,3,false,p3,b3⟩ (.node 610404 ⟨3,3,false,p2,b2⟩ .empty .empty) .empty) (.node 610467 ⟨3,4,false,p5,b5⟩ .empty .empty)) (.node 610551 ⟨3,3,false,p56,b56⟩ (.node 610530 ⟨3,3,false,p55,b55⟩ .empty .empty) (.node 610572 ⟨3,4,false,p57,b57⟩ .empty .empty))) (.node 610719 ⟨3,3,false,p302,b302⟩ (.node 610656 ⟨3,3,false,p172,b172⟩ (.node 610635 ⟨3,3,false,p91,b91⟩ .empty .empty) (.node 610677 ⟨3,4,false,p173,b173⟩ .empty .empty)) (.node 610761 ⟨3,3,false,p304,b304⟩ (.node 610740 ⟨3,3,false,p303,b303⟩ .empty .empty) (.node 610782 ⟨3,4,false,p305,b305⟩ .empty .empty))))
theorem b1 : SubtreeBound4 4 3 false p1 :=
  checkPartition4_sound d1 _ _ _ _ (by decide +kernel)
noncomputable def p419 : PartialMachine 4 := unpackPartial4 628884
noncomputable def d419 : SubtreeDB4 := (.node 49638096 ⟨3,3,false,p492,b492⟩ (.node 29217591 ⟨3,3,false,p472,b472⟩ (.node 16965288 ⟨3,3,false,p422,b422⟩ (.node 12881187 ⟨3,3,false,p421,b421⟩ (.node 8797086 ⟨3,3,false,p420,b420⟩ .empty .empty) .empty) (.node 21049389 ⟨3,4,false,p423,b423⟩ .empty .empty)) (.node 37385793 ⟨3,3,false,p474,b474⟩ (.node 33301692 ⟨3,3,false,p473,b473⟩ .empty .empty) (.node 41469894 ⟨3,4,false,p475,b475⟩ .empty .empty))) (.node 70058601 ⟨3,3,false,p624,b624⟩ (.node 57806298 ⟨3,3,false,p494,b494⟩ (.node 53722197 ⟨3,3,false,p493,b493⟩ .empty .empty) (.node 61890399 ⟨3,4,false,p495,b495⟩ .empty .empty)) (.node 78226803 ⟨3,3,false,p626,b626⟩ (.node 74142702 ⟨3,3,false,p625,b625⟩ .empty .empty) (.node 82310904 ⟨3,4,false,p627,b627⟩ .empty .empty))))
theorem b419 : SubtreeBound4 4 3 false p419 :=
  checkPartition4_sound d419 _ _ _ _ (by decide +kernel)
noncomputable def p724 : PartialMachine 4 := unpackPartial4 638145
noncomputable def d724 : SubtreeDB4 := (.node 21613700637 ⟨3,4,false,p941,b941⟩ (.node 12608257932 ⟨3,4,false,p841,b841⟩ (.node 7204992309 ⟨3,4,false,p759,b759⟩ (.node 5403903768 ⟨3,4,false,p726,b726⟩ (.node 3602815227 ⟨3,4,false,p725,b725⟩ .empty .empty) .empty) (.node 9006080850 ⟨3,4,false,p808,b808⟩ .empty .empty)) (.node 16210435014 ⟨3,4,false,p875,b875⟩ (.node 14409346473 ⟨3,4,false,p842,b842⟩ .empty .empty) (.node 18011523555 ⟨3,4,false,p908,b908⟩ .empty .empty))) (.node 30619143342 ⟨3,4,false,p1313,b1313⟩ (.node 25215877719 ⟨3,4,false,p1119,b1119⟩ (.node 23414789178 ⟨3,4,false,p942,b942⟩ .empty .empty) (.node 27016966260 ⟨3,4,false,p1200,b1200⟩ .empty .empty)) (.node 34221320424 ⟨3,4,false,p1315,b1315⟩ (.node 32420231883 ⟨3,4,false,p1314,b1314⟩ .empty .empty) (.node 36022408965 ⟨3,4,false,p1348,b1348⟩ .empty .empty))))
theorem b724 : SubtreeBound4 4 4 false p724 :=
  checkPartition4_sound d724 _ _ _ _ (by decide +kernel)
noncomputable def p1448 : PartialMachine 4 := unpackPartial4 684450
noncomputable def d1448 : SubtreeDB4 := (.node 1029877902 ⟨3,4,false,p1489,b1489⟩ (.node 601047297 ⟨3,4,false,p1485,b1485⟩ (.node 343748934 ⟨3,4,false,p1451,b1451⟩ (.node 257982813 ⟨3,4,false,p1450,b1450⟩ (.node 172216692 ⟨3,4,false,p1449,b1449⟩ .empty .empty) .empty) (.node 429515055 ⟨3,4,false,p1452,b1452⟩ .empty .empty)) (.node 772579539 ⟨3,4,false,p1487,b1487⟩ (.node 686813418 ⟨3,4,false,p1486,b1486⟩ .empty .empty) (.node 858345660 ⟨3,4,false,p1488,b1488⟩ .empty .empty))) (.node 1458708507 ⟨3,4,false,p1733,b1733⟩ (.node 1201410144 ⟨3,4,false,p1603,b1603⟩ (.node 1115644023 ⟨3,4,false,p1490,b1490⟩ .empty .empty) (.node 1287176265 ⟨3,4,false,p1604,b1604⟩ .empty .empty)) (.node 1630240749 ⟨3,4,false,p1735,b1735⟩ (.node 1544474628 ⟨3,4,false,p1734,b1734⟩ .empty .empty) (.node 1716006870 ⟨3,4,false,p1736,b1736⟩ .empty .empty))))
theorem b1448 : SubtreeBound4 4 4 false p1448 :=
  checkPartition4_sound d1448 _ _ _ _ (by decide +kernel)
noncomputable def p1737 : PartialMachine 4 := unpackPartial4 702972
noncomputable def d1737 : SubtreeDB4 := (.node 703224 ⟨3,3,false,p2114,b2114⟩ (.node 703119 ⟨3,3,false,p1934,b1934⟩ (.node 703056 ⟨3,3,false,p1820,b1820⟩ (.node 703035 ⟨3,3,false,p1819,b1819⟩ (.node 703014 ⟨3,3,false,p1738,b1738⟩ .empty .empty) .empty) (.node 703077 ⟨3,4,false,p1821,b1821⟩ .empty .empty)) (.node 703161 ⟨3,3,false,p1936,b1936⟩ (.node 703140 ⟨3,3,false,p1935,b1935⟩ .empty .empty) (.node 703182 ⟨3,4,false,p2017,b2017⟩ .empty .empty))) (.node 703329 ⟨3,3,false,p2326,b2326⟩ (.node 703266 ⟨3,3,false,p2196,b2196⟩ (.node 703245 ⟨3,3,false,p2115,b2115⟩ .empty .empty) (.node 703287 ⟨3,4,false,p2197,b2197⟩ .empty .empty)) (.node 703371 ⟨3,3,false,p2328,b2328⟩ (.node 703350 ⟨3,3,false,p2327,b2327⟩ .empty .empty) (.node 703392 ⟨3,4,false,p2409,b2409⟩ .empty .empty))))
theorem b1737 : SubtreeBound4 4 3 false p1737 :=
  checkPartition4_sound d1737 _ _ _ _ (by decide +kernel)
noncomputable def p2538 : PartialMachine 4 := unpackPartial4 712233
noncomputable def d2538 : SubtreeDB4 := (.node 49721445 ⟨3,3,false,p2995,b2995⟩ (.node 29300940 ⟨3,3,false,p2703,b2703⟩ (.node 17048637 ⟨3,3,false,p2621,b2621⟩ (.node 12964536 ⟨3,3,false,p2620,b2620⟩ (.node 8880435 ⟨3,3,false,p2539,b2539⟩ .empty .empty) .empty) (.node 21132738 ⟨3,4,false,p2622,b2622⟩ .empty .empty)) (.node 37469142 ⟨3,3,false,p2785,b2785⟩ (.node 33385041 ⟨3,3,false,p2784,b2784⟩ .empty .empty) (.node 41553243 ⟨3,4,false,p2786,b2786⟩ .empty .empty))) (.node 70141950 ⟨3,3,false,p3223,b3223⟩ (.node 57889647 ⟨3,3,false,p3077,b3077⟩ (.node 53805546 ⟨3,3,false,p3076,b3076⟩ .empty .empty) (.node 61973748 ⟨3,4,false,p3078,b3078⟩ .empty .empty)) (.node 78310152 ⟨3,3,false,p3305,b3305⟩ (.node 74226051 ⟨3,3,false,p3304,b3304⟩ .empty .empty) (.node 82394253 ⟨3,4,false,p3306,b3306⟩ .empty .empty))))
theorem b2538 : SubtreeBound4 4 3 false p2538 :=
  checkPartition4_sound d2538 _ _ _ _ (by decide +kernel)
noncomputable def p3499 : PartialMachine 4 := unpackPartial4 721494
noncomputable def d3499 : SubtreeDB4 := (.node 49730706 ⟨3,3,false,p3876,b3876⟩ (.node 29310201 ⟨3,3,false,p3696,b3696⟩ (.node 17057898 ⟨3,3,false,p3582,b3582⟩ (.node 12973797 ⟨3,3,false,p3581,b3581⟩ (.node 8889696 ⟨3,3,false,p3500,b3500⟩ .empty .empty) .empty) (.node 21141999 ⟨3,4,false,p3583,b3583⟩ .empty .empty)) (.node 37478403 ⟨3,3,false,p3778,b3778⟩ (.node 33394302 ⟨3,3,false,p3777,b3777⟩ .empty .empty) (.node 41562504 ⟨3,4,false,p3779,b3779⟩ .empty .empty))) (.node 70151211 ⟨3,3,false,p4008,b4008⟩ (.node 57898908 ⟨3,3,false,p3878,b3878⟩ (.node 53814807 ⟨3,3,false,p3877,b3877⟩ .empty .empty) (.node 61983009 ⟨3,4,false,p3879,b3879⟩ .empty .empty)) (.node 78319413 ⟨3,3,false,p4090,b4090⟩ (.node 74235312 ⟨3,3,false,p4089,b4089⟩ .empty .empty) (.node 82403514 ⟨3,4,false,p4091,b4091⟩ .empty .empty))))
theorem b3499 : SubtreeBound4 4 3 false p3499 :=
  checkPartition4_sound d3499 _ _ _ _ (by decide +kernel)
noncomputable def p4220 : PartialMachine 4 := unpackPartial4 730755
noncomputable def d4220 : SubtreeDB4 := (.node 21613793247 ⟨3,4,false,p5365,b5365⟩ (.node 12608350542 ⟨3,4,false,p4801,b4801⟩ (.node 7205084919 ⟨3,4,false,p4559,b4559⟩ (.node 5403996378 ⟨3,4,false,p4446,b4446⟩ (.node 3602907837 ⟨3,4,false,p4221,b4221⟩ .empty .empty) .empty) (.node 9006173460 ⟨3,4,false,p4688,b4688⟩ .empty .empty)) (.node 16210527624 ⟨3,4,false,p5107,b5107⟩ (.node 14409439083 ⟨3,4,false,p4994,b4994⟩ .empty .empty) (.node 18011616165 ⟨3,4,false,p5300,b5300⟩ .empty .empty))) (.node 30619235952 ⟨3,4,false,p5833,b5833⟩ (.node 25215970329 ⟨3,4,false,p5591,b5591⟩ (.node 23414881788 ⟨3,4,false,p5366,b5366⟩ .empty .empty) (.node 27017058870 ⟨3,4,false,p5720,b5720⟩ .empty .empty)) (.node 34221413034 ⟨3,4,false,p5963,b5963⟩ (.node 32420324493 ⟨3,4,false,p5962,b5962⟩ .empty .empty) (.node 36022501575 ⟨3,4,false,p6140,b6140⟩ .empty .empty))))
theorem b4220 : SubtreeBound4 4 4 false p4220 :=
  checkPartition4_sound d4220 _ _ _ _ (by decide +kernel)
noncomputable def p6224 : PartialMachine 4 := unpackPartial4 777060
noncomputable def d6224 : SubtreeDB4 := (.node 1029970512 ⟨3,4,false,p6521,b6521⟩ (.node 601139907 ⟨3,4,false,p6517,b6517⟩ (.node 343841544 ⟨3,4,false,p6339,b6339⟩ (.node 258075423 ⟨3,4,false,p6338,b6338⟩ (.node 172309302 ⟨3,4,false,p6225,b6225⟩ .empty .empty) .empty) (.node 429607665 ⟨3,4,false,p6436,b6436⟩ .empty .empty)) (.node 772672149 ⟨3,4,false,p6519,b6519⟩ (.node 686906028 ⟨3,4,false,p6518,b6518⟩ .empty .empty) (.node 858438270 ⟨3,4,false,p6520,b6520⟩ .empty .empty))) (.node 1458801117 ⟨3,4,false,p7133,b7133⟩ (.node 1201502754 ⟨3,4,false,p6827,b6827⟩ (.node 1115736633 ⟨3,4,false,p6698,b6698⟩ .empty .empty) (.node 1287268875 ⟨3,4,false,p6988,b6988⟩ .empty .empty)) (.node 1630333359 ⟨3,4,false,p7135,b7135⟩ (.node 1544567238 ⟨3,4,false,p7134,b7134⟩ .empty .empty) (.node 1716099480 ⟨3,4,false,p7136,b7136⟩ .empty .empty))))
theorem b6224 : SubtreeBound4 4 4 false p6224 :=
  checkPartition4_sound d6224 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part186
