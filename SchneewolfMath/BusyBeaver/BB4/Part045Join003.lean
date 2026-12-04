import SchneewolfMath.BusyBeaver.BB4.Part045Join000
import SchneewolfMath.BusyBeaver.BB4.Part045Join001
import SchneewolfMath.BusyBeaver.BB4.Part045Join002
import SchneewolfMath.BusyBeaver.BB4.Part045Tree000
import SchneewolfMath.BusyBeaver.BB4.Part045Tree001
import SchneewolfMath.BusyBeaver.BB4.Part045Tree002
import SchneewolfMath.BusyBeaver.BB4.Part045Tree003
import SchneewolfMath.BusyBeaver.BB4.Part045Tree004
import SchneewolfMath.BusyBeaver.BB4.Part045Tree005
import SchneewolfMath.BusyBeaver.BB4.Part045Tree007
import SchneewolfMath.BusyBeaver.BB4.Part045Tree008
import SchneewolfMath.BusyBeaver.BB4.Part045Tree011
import SchneewolfMath.BusyBeaver.BB4.Part045Tree012
import SchneewolfMath.BusyBeaver.BB4.Part045Tree013
import SchneewolfMath.BusyBeaver.BB4.Part045Tree014
import SchneewolfMath.BusyBeaver.BB4.Part045Tree015
import SchneewolfMath.BusyBeaver.BB4.Part045Tree016
import SchneewolfMath.BusyBeaver.BB4.Part045Tree017
import SchneewolfMath.BusyBeaver.BB4.Part045Tree018
import SchneewolfMath.BusyBeaver.BB4.Part045Tree019
import SchneewolfMath.BusyBeaver.BB4.Part045Tree020
import SchneewolfMath.BusyBeaver.BB4.Part045Tree021
import SchneewolfMath.BusyBeaver.BB4.Part045Tree022
import SchneewolfMath.BusyBeaver.BB4.Part045Tree023
import SchneewolfMath.BusyBeaver.BB4.Part045Tree024
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part045
noncomputable def p4 : PartialMachine 4 := unpackPartial4 1107359
noncomputable def d4 : SubtreeDB4 := (.node 1030300811 ⟨3,4,false,p45,b45⟩ (.node 601470206 ⟨3,4,false,p9,b9⟩ (.node 344171843 ⟨3,4,false,p7,b7⟩ (.node 258405722 ⟨3,4,false,p6,b6⟩ (.node 172639601 ⟨3,4,false,p5,b5⟩ .empty .empty) .empty) (.node 429937964 ⟨3,4,false,p8,b8⟩ .empty .empty)) (.node 773002448 ⟨3,4,false,p11,b11⟩ (.node 687236327 ⟨3,4,false,p10,b10⟩ .empty .empty) (.node 858768569 ⟨3,4,false,p12,b12⟩ .empty .empty))) (.node 1459131416 ⟨3,4,false,p49,b49⟩ (.node 1201833053 ⟨3,4,false,p47,b47⟩ (.node 1116066932 ⟨3,4,false,p46,b46⟩ .empty .empty) (.node 1287599174 ⟨3,4,false,p48,b48⟩ .empty .empty)) (.node 1630663658 ⟨3,4,false,p259,b259⟩ (.node 1544897537 ⟨3,4,false,p130,b130⟩ .empty .empty) (.node 1716429779 ⟨3,4,false,p340,b340⟩ .empty .empty))))
theorem b4 : SubtreeBound4 4 4 false p4 :=
  checkPartition4_sound d4 _ _ _ _ (by decide +kernel)
noncomputable def p469 : PartialMachine 4 := unpackPartial4 1496321
noncomputable def d469 : SubtreeDB4 := (.node 1496573 ⟨3,3,false,p542,b542⟩ (.node 1496468 ⟨3,3,false,p490,b490⟩ (.node 1496405 ⟨3,3,false,p472,b472⟩ (.node 1496384 ⟨3,3,false,p471,b471⟩ (.node 1496363 ⟨3,3,false,p470,b470⟩ .empty .empty) .empty) (.node 1496426 ⟨3,4,false,p473,b473⟩ .empty .empty)) (.node 1496510 ⟨3,3,false,p492,b492⟩ (.node 1496489 ⟨3,3,false,p491,b491⟩ .empty .empty) (.node 1496531 ⟨3,4,false,p493,b493⟩ .empty .empty))) (.node 1496678 ⟨3,3,false,p658,b658⟩ (.node 1496615 ⟨3,3,false,p544,b544⟩ (.node 1496594 ⟨3,3,false,p543,b543⟩ .empty .empty) (.node 1496636 ⟨3,4,false,p545,b545⟩ .empty .empty)) (.node 1496720 ⟨3,3,false,p740,b740⟩ (.node 1496699 ⟨3,3,false,p659,b659⟩ .empty .empty) (.node 1496741 ⟨3,4,false,p741,b741⟩ .empty .empty))))
theorem b469 : SubtreeBound4 4 3 false p469 :=
  checkPartition4_sound d469 _ _ _ _ (by decide +kernel)
noncomputable def p871 : PartialMachine 4 := unpackPartial4 1885283
noncomputable def d871 : SubtreeDB4 := (.node 50894495 ⟨3,3,false,p960,b960⟩ (.node 30473990 ⟨3,3,false,p908,b908⟩ (.node 18221687 ⟨3,3,false,p874,b874⟩ (.node 14137586 ⟨3,3,false,p873,b873⟩ (.node 10053485 ⟨3,3,false,p872,b872⟩ .empty .empty) .empty) (.node 22305788 ⟨3,4,false,p875,b875⟩ .empty .empty)) (.node 38642192 ⟨3,3,false,p910,b910⟩ (.node 34558091 ⟨3,3,false,p909,b909⟩ .empty .empty) (.node 42726293 ⟨3,4,false,p911,b911⟩ .empty .empty))) (.node 71315000 ⟨3,3,false,p1060,b1060⟩ (.node 59062697 ⟨3,3,false,p962,b962⟩ (.node 54978596 ⟨3,3,false,p961,b961⟩ .empty .empty) (.node 63146798 ⟨3,4,false,p963,b963⟩ .empty .empty)) (.node 79483202 ⟨3,3,false,p1142,b1142⟩ (.node 75399101 ⟨3,3,false,p1061,b1061⟩ .empty .empty) (.node 83567303 ⟨3,4,false,p1143,b1143⟩ .empty .empty))))
theorem b871 : SubtreeBound4 4 3 false p871 :=
  checkPartition4_sound d871 _ _ _ _ (by decide +kernel)
noncomputable def p1272 : PartialMachine 4 := unpackPartial4 2079764
noncomputable def d1272 : SubtreeDB4 := (.node 21615142256 ⟨3,4,false,p1425,b1425⟩ (.node 12609699551 ⟨3,4,false,p1341,b1341⟩ (.node 7206433928 ⟨3,4,false,p1275,b1275⟩ (.node 5405345387 ⟨3,4,false,p1274,b1274⟩ (.node 3604256846 ⟨3,4,false,p1273,b1273⟩ .empty .empty) .empty) (.node 9007522469 ⟨3,4,false,p1308,b1308⟩ .empty .empty)) (.node 16211876633 ⟨3,4,false,p1343,b1343⟩ (.node 14410788092 ⟨3,4,false,p1342,b1342⟩ .empty .empty) (.node 18012965174 ⟨3,4,false,p1392,b1392⟩ .empty .empty))) (.node 30620584961 ⟨3,4,false,p1525,b1525⟩ (.node 25217319338 ⟨3,4,false,p1427,b1427⟩ (.node 23416230797 ⟨3,4,false,p1426,b1426⟩ .empty .empty) (.node 27018407879 ⟨3,4,false,p1428,b1428⟩ .empty .empty)) (.node 34222762043 ⟨3,4,false,p1703,b1703⟩ (.node 32421673502 ⟨3,4,false,p1526,b1526⟩ .empty .empty) (.node 36023850584 ⟨3,4,false,p1784,b1784⟩ .empty .empty))))
theorem b1272 : SubtreeBound4 4 4 false p1272 :=
  checkPartition4_sound d1272 _ _ _ _ (by decide +kernel)
noncomputable def p1900 : PartialMachine 4 := unpackPartial4 3052169
noncomputable def d1900 : SubtreeDB4 := (.node 1032245621 ⟨3,4,false,p2213,b2213⟩ (.node 603415016 ⟨3,4,false,p1905,b1905⟩ (.node 346116653 ⟨3,4,false,p1903,b1903⟩ (.node 260350532 ⟨3,4,false,p1902,b1902⟩ (.node 174584411 ⟨3,4,false,p1901,b1901⟩ .empty .empty) .empty) (.node 431882774 ⟨3,4,false,p1904,b1904⟩ .empty .empty)) (.node 774947258 ⟨3,4,false,p2019,b2019⟩ (.node 689181137 ⟨3,4,false,p2018,b2018⟩ .empty .empty) (.node 860713379 ⟨3,4,false,p2116,b2116⟩ .empty .empty))) (.node 1461076226 ⟨3,4,false,p2217,b2217⟩ (.node 1203777863 ⟨3,4,false,p2215,b2215⟩ (.node 1118011742 ⟨3,4,false,p2214,b2214⟩ .empty .empty) (.node 1289543984 ⟨3,4,false,p2216,b2216⟩ .empty .empty)) (.node 1632608468 ⟨3,4,false,p2523,b2523⟩ (.node 1546842347 ⟨3,4,false,p2410,b2410⟩ .empty .empty) (.node 1718374589 ⟨3,4,false,p2700,b2700⟩ .empty .empty))))
theorem b1900 : SubtreeBound4 4 4 false p1900 :=
  checkPartition4_sound d1900 _ _ _ _ (by decide +kernel)
noncomputable def p2861 : PartialMachine 4 := unpackPartial4 3441131
noncomputable def d2861 : SubtreeDB4 := (.node 3441383 ⟨3,3,false,p3158,b3158⟩ (.node 3441278 ⟨3,3,false,p3058,b3058⟩ (.node 3441215 ⟨3,3,false,p2864,b2864⟩ (.node 3441194 ⟨3,3,false,p2863,b2863⟩ (.node 3441173 ⟨3,3,false,p2862,b2862⟩ .empty .empty) .empty) (.node 3441236 ⟨3,4,false,p2945,b2945⟩ .empty .empty)) (.node 3441320 ⟨3,3,false,p3060,b3060⟩ (.node 3441299 ⟨3,3,false,p3059,b3059⟩ .empty .empty) (.node 3441341 ⟨3,4,false,p3061,b3061⟩ .empty .empty))) (.node 3441488 ⟨3,3,false,p3402,b3402⟩ (.node 3441425 ⟨3,3,false,p3160,b3160⟩ (.node 3441404 ⟨3,3,false,p3159,b3159⟩ .empty .empty) (.node 3441446 ⟨3,4,false,p3241,b3241⟩ .empty .empty)) (.node 3441530 ⟨3,3,false,p3484,b3484⟩ (.node 3441509 ⟨3,3,false,p3403,b3403⟩ .empty .empty) (.node 3441551 ⟨3,4,false,p3485,b3485⟩ .empty .empty))))
theorem b2861 : SubtreeBound4 4 3 false p2861 :=
  checkPartition4_sound d2861 _ _ _ _ (by decide +kernel)
noncomputable def p3630 : PartialMachine 4 := unpackPartial4 3635612
noncomputable def d3630 : SubtreeDB4 := (.node 52644824 ⟨3,3,false,p4135,b4135⟩ (.node 32224319 ⟨3,3,false,p3827,b3827⟩ (.node 19972016 ⟨3,3,false,p3633,b3633⟩ (.node 15887915 ⟨3,3,false,p3632,b3632⟩ (.node 11803814 ⟨3,3,false,p3631,b3631⟩ .empty .empty) .empty) (.node 24056117 ⟨3,4,false,p3714,b3714⟩ .empty .empty)) (.node 40392521 ⟨3,3,false,p3909,b3909⟩ (.node 36308420 ⟨3,3,false,p3908,b3908⟩ .empty .empty) (.node 44476622 ⟨3,4,false,p3990,b3990⟩ .empty .empty))) (.node 73065329 ⟨3,3,false,p4251,b4251⟩ (.node 60813026 ⟨3,3,false,p4137,b4137⟩ (.node 56728925 ⟨3,3,false,p4136,b4136⟩ .empty .empty) (.node 64897127 ⟨3,4,false,p4138,b4138⟩ .empty .empty)) (.node 81233531 ⟨3,3,false,p4333,b4333⟩ (.node 77149430 ⟨3,3,false,p4332,b4332⟩ .empty .empty) (.node 85317632 ⟨3,4,false,p4414,b4414⟩ .empty .empty))))
theorem b3630 : SubtreeBound4 4 3 false p3630 :=
  checkPartition4_sound d3630 _ _ _ _ (by decide +kernel)
noncomputable def p4591 : PartialMachine 4 := unpackPartial4 3830093
noncomputable def d4591 : SubtreeDB4 := (.node 52839305 ⟨3,3,false,p4872,b4872⟩ (.node 32418800 ⟨3,3,false,p4772,b4772⟩ (.node 20166497 ⟨3,3,false,p4674,b4674⟩ (.node 16082396 ⟨3,3,false,p4673,b4673⟩ (.node 11998295 ⟨3,3,false,p4592,b4592⟩ .empty .empty) .empty) (.node 24250598 ⟨3,4,false,p4675,b4675⟩ .empty .empty)) (.node 40587002 ⟨3,3,false,p4774,b4774⟩ (.node 36502901 ⟨3,3,false,p4773,b4773⟩ .empty .empty) (.node 44671103 ⟨3,4,false,p4775,b4775⟩ .empty .empty))) (.node 73259810 ⟨3,3,false,p5116,b5116⟩ (.node 61007507 ⟨3,3,false,p4954,b4954⟩ (.node 56923406 ⟨3,3,false,p4953,b4953⟩ .empty .empty) (.node 65091608 ⟨3,4,false,p4955,b4955⟩ .empty .empty)) (.node 81428012 ⟨3,3,false,p5198,b5198⟩ (.node 77343911 ⟨3,3,false,p5117,b5117⟩ .empty .empty) (.node 85512113 ⟨3,4,false,p5199,b5199⟩ .empty .empty))))
theorem b4591 : SubtreeBound4 4 3 false p4591 :=
  checkPartition4_sound d4591 _ _ _ _ (by decide +kernel)
noncomputable def p5344 : PartialMachine 4 := unpackPartial4 4024574
noncomputable def d5344 : SubtreeDB4 := (.node 21617087066 ⟨3,4,false,p5897,b5897⟩ (.node 12611644361 ⟨3,4,false,p5685,b5685⟩ (.node 7208378738 ⟨3,4,false,p5491,b5491⟩ (.node 5407290197 ⟨3,4,false,p5490,b5490⟩ (.node 3606201656 ⟨3,4,false,p5345,b5345⟩ .empty .empty) .empty) (.node 9009467279 ⟨3,4,false,p5636,b5636⟩ .empty .empty)) (.node 16213821443 ⟨3,4,false,p5687,b5687⟩ (.node 14412732902 ⟨3,4,false,p5686,b5686⟩ .empty .empty) (.node 18014909984 ⟨3,4,false,p5816,b5816⟩ .empty .empty))) (.node 30622529771 ⟨3,4,false,p6253,b6253⟩ (.node 25219264148 ⟨3,4,false,p6011,b6011⟩ (.node 23418175607 ⟨3,4,false,p6010,b6010⟩ .empty .empty) (.node 27020352689 ⟨3,4,false,p6140,b6140⟩ .empty .empty)) (.node 34224706853 ⟨3,4,false,p6415,b6415⟩ (.node 32423618312 ⟨3,4,false,p6254,b6254⟩ .empty .empty) (.node 36025795394 ⟨3,4,false,p6560,b6560⟩ .empty .empty))))
theorem b5344 : SubtreeBound4 4 4 false p5344 :=
  checkPartition4_sound d5344 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part045
