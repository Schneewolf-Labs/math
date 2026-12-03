import SchneewolfMath.BusyBeaver.BB4.Part018Join000
import SchneewolfMath.BusyBeaver.BB4.Part018Join001
import SchneewolfMath.BusyBeaver.BB4.Part018Join002
import SchneewolfMath.BusyBeaver.BB4.Part018Tree000
import SchneewolfMath.BusyBeaver.BB4.Part018Tree001
import SchneewolfMath.BusyBeaver.BB4.Part018Tree002
import SchneewolfMath.BusyBeaver.BB4.Part018Tree003
import SchneewolfMath.BusyBeaver.BB4.Part018Tree004
import SchneewolfMath.BusyBeaver.BB4.Part018Tree005
import SchneewolfMath.BusyBeaver.BB4.Part018Tree007
import SchneewolfMath.BusyBeaver.BB4.Part018Tree008
import SchneewolfMath.BusyBeaver.BB4.Part018Tree009
import SchneewolfMath.BusyBeaver.BB4.Part018Tree010
import SchneewolfMath.BusyBeaver.BB4.Part018Tree011
import SchneewolfMath.BusyBeaver.BB4.Part018Tree013
import SchneewolfMath.BusyBeaver.BB4.Part018Tree015
import SchneewolfMath.BusyBeaver.BB4.Part018Tree016
import SchneewolfMath.BusyBeaver.BB4.Part018Tree017
import SchneewolfMath.BusyBeaver.BB4.Part018Tree018
import SchneewolfMath.BusyBeaver.BB4.Part018Tree019
import SchneewolfMath.BusyBeaver.BB4.Part018Tree022
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part018
noncomputable def p1 : PartialMachine 4 := unpackPartial4 175423634
noncomputable def d1 : SubtreeDB4 := (.node 175423886 ⟨3,4,false,p10,b10⟩ (.node 175423781 ⟨3,4,false,p6,b6⟩ (.node 175423718 ⟨3,4,false,p4,b4⟩ (.node 175423697 ⟨3,4,false,p3,b3⟩ (.node 175423676 ⟨3,4,false,p2,b2⟩ .empty .empty) .empty) (.node 175423739 ⟨3,4,false,p5,b5⟩ .empty .empty)) (.node 175423823 ⟨3,4,false,p8,b8⟩ (.node 175423802 ⟨3,4,false,p7,b7⟩ .empty .empty) (.node 175423844 ⟨3,4,false,p9,b9⟩ .empty .empty))) (.node 175423991 ⟨3,4,false,p254,b254⟩ (.node 175423928 ⟨3,4,false,p76,b76⟩ (.node 175423907 ⟨3,4,false,p75,b75⟩ .empty .empty) (.node 175423949 ⟨3,4,false,p253,b253⟩ .empty .empty)) (.node 175424033 ⟨3,4,false,p304,b304⟩ (.node 175424012 ⟨3,4,false,p255,b255⟩ .empty .empty) (.node 175424054 ⟨3,4,false,p305,b305⟩ .empty .empty))))
theorem b1 : SubtreeBound4 4 4 false p1 :=
  checkPartition4_sound d1 _ _ _ _ (by decide +kernel)
noncomputable def p306 : PartialMachine 4 := unpackPartial4 261189755
noncomputable def d306 : SubtreeDB4 := (.node 261300887 ⟨3,4,false,p315,b315⟩ (.node 261254582 ⟨3,4,false,p311,b311⟩ (.node 261226799 ⟨3,4,false,p309,b309⟩ (.node 261217538 ⟨3,4,false,p308,b308⟩ (.node 261208277 ⟨3,4,false,p307,b307⟩ .empty .empty) .empty) (.node 261236060 ⟨3,4,false,p310,b310⟩ .empty .empty)) (.node 261273104 ⟨3,4,false,p313,b313⟩ (.node 261263843 ⟨3,4,false,p312,b312⟩ .empty .empty) (.node 261282365 ⟨3,4,false,p314,b314⟩ .empty .empty))) (.node 261347192 ⟨3,4,false,p495,b495⟩ (.node 261319409 ⟨3,4,false,p317,b317⟩ (.node 261310148 ⟨3,4,false,p316,b316⟩ .empty .empty) (.node 261328670 ⟨3,4,false,p494,b494⟩ .empty .empty)) (.node 261365714 ⟨3,4,false,p529,b529⟩ (.node 261356453 ⟨3,4,false,p496,b496⟩ .empty .empty) (.node 261374975 ⟨3,4,false,p530,b530⟩ .empty .empty))))
theorem b306 : SubtreeBound4 4 4 false p306 :=
  checkPartition4_sound d306 _ _ _ _ (by decide +kernel)
noncomputable def p531 : PartialMachine 4 := unpackPartial4 346955876
noncomputable def d531 : SubtreeDB4 := (.node 395965088 ⟨3,4,false,p540,b540⟩ (.node 375544583 ⟨3,4,false,p536,b536⟩ (.node 363292280 ⟨3,4,false,p534,b534⟩ (.node 359208179 ⟨3,4,false,p533,b533⟩ (.node 355124078 ⟨3,4,false,p532,b532⟩ .empty .empty) .empty) (.node 367376381 ⟨3,4,false,p535,b535⟩ .empty .empty)) (.node 383712785 ⟨3,4,false,p538,b538⟩ (.node 379628684 ⟨3,4,false,p537,b537⟩ .empty .empty) (.node 387796886 ⟨3,4,false,p539,b539⟩ .empty .empty))) (.node 416385593 ⟨3,4,false,p736,b736⟩ (.node 404133290 ⟨3,4,false,p606,b606⟩ (.node 400049189 ⟨3,4,false,p605,b605⟩ .empty .empty) (.node 408217391 ⟨3,4,false,p735,b735⟩ .empty .empty)) (.node 424553795 ⟨3,4,false,p738,b738⟩ (.node 420469694 ⟨3,4,false,p737,b737⟩ .empty .empty) (.node 428637896 ⟨3,4,false,p739,b739⟩ .empty .empty))))
theorem b531 : SubtreeBound4 4 4 false p531 :=
  checkPartition4_sound d531 _ _ _ _ (by decide +kernel)
noncomputable def p740 : PartialMachine 4 := unpackPartial4 432721997
noncomputable def d740 : SubtreeDB4 := (.node 22045784489 ⟨3,4,false,p749,b749⟩ (.node 13040341784 ⟨3,4,false,p745,b745⟩ (.node 7637076161 ⟨3,4,false,p743,b743⟩ (.node 5835987620 ⟨3,4,false,p742,b742⟩ (.node 4034899079 ⟨3,4,false,p741,b741⟩ .empty .empty) .empty) (.node 9438164702 ⟨3,4,false,p744,b744⟩ .empty .empty)) (.node 16642518866 ⟨3,4,false,p747,b747⟩ (.node 14841430325 ⟨3,4,false,p746,b746⟩ .empty .empty) (.node 18443607407 ⟨3,4,false,p748,b748⟩ .empty .empty))) (.node 31051227194 ⟨3,4,false,p929,b929⟩ (.node 25647961571 ⟨3,4,false,p831,b831⟩ (.node 23846873030 ⟨3,4,false,p830,b830⟩ .empty .empty) (.node 27449050112 ⟨3,4,false,p928,b928⟩ .empty .empty)) (.node 34653404276 ⟨3,4,false,p979,b979⟩ (.node 32852315735 ⟨3,4,false,p930,b930⟩ .empty .empty) (.node 36454492817 ⟨3,4,false,p980,b980⟩ .empty .empty))))
theorem b740 : SubtreeBound4 4 4 false p740 :=
  checkPartition4_sound d740 _ _ _ _ (by decide +kernel)
noncomputable def p985 : PartialMachine 4 := unpackPartial4 1033084844
noncomputable def d985 : SubtreeDB4 := (.node 1033085096 ⟨3,4,false,p1362,b1362⟩ (.node 1033084991 ⟨3,4,false,p1102,b1102⟩ (.node 1033084928 ⟨3,4,false,p988,b988⟩ (.node 1033084907 ⟨3,4,false,p987,b987⟩ (.node 1033084886 ⟨3,4,false,p986,b986⟩ .empty .empty) .empty) (.node 1033084949 ⟨3,4,false,p989,b989⟩ .empty .empty)) (.node 1033085033 ⟨3,4,false,p1152,b1152⟩ (.node 1033085012 ⟨3,4,false,p1103,b1103⟩ .empty .empty) (.node 1033085054 ⟨3,4,false,p1249,b1249⟩ .empty .empty))) (.node 1033085201 ⟨3,4,false,p1830,b1830⟩ (.node 1033085138 ⟨3,4,false,p1476,b1476⟩ (.node 1033085117 ⟨3,4,false,p1475,b1475⟩ .empty .empty) (.node 1033085159 ⟨3,4,false,p1701,b1701⟩ .empty .empty)) (.node 1033085243 ⟨3,4,false,p1944,b1944⟩ (.node 1033085222 ⟨3,4,false,p1831,b1831⟩ .empty .empty) (.node 1033085264 ⟨3,4,false,p2057,b2057⟩ .empty .empty))))
theorem b985 : SubtreeBound4 4 4 false p985 :=
  checkPartition4_sound d985 _ _ _ _ (by decide +kernel)
noncomputable def p2202 : PartialMachine 4 := unpackPartial4 1118850965
noncomputable def d2202 : SubtreeDB4 := (.node 1118962097 ⟨3,4,false,p2371,b2371⟩ (.node 1118915792 ⟨3,4,false,p2207,b2207⟩ (.node 1118888009 ⟨3,4,false,p2205,b2205⟩ (.node 1118878748 ⟨3,4,false,p2204,b2204⟩ (.node 1118869487 ⟨3,4,false,p2203,b2203⟩ .empty .empty) .empty) (.node 1118897270 ⟨3,4,false,p2206,b2206⟩ .empty .empty)) (.node 1118934314 ⟨3,4,false,p2273,b2273⟩ (.node 1118925053 ⟨3,4,false,p2272,b2272⟩ .empty .empty) (.node 1118943575 ⟨3,4,false,p2322,b2322⟩ .empty .empty))) (.node 1119008402 ⟨3,4,false,p2583,b2583⟩ (.node 1118980619 ⟨3,4,false,p2373,b2373⟩ (.node 1118971358 ⟨3,4,false,p2372,b2372⟩ .empty .empty) (.node 1118989880 ⟨3,4,false,p2582,b2582⟩ .empty .empty)) (.node 1119026924 ⟨3,4,false,p2793,b2793⟩ (.node 1119017663 ⟨3,4,false,p2696,b2696⟩ .empty .empty) (.node 1119036185 ⟨3,4,false,p2906,b2906⟩ .empty .empty))))
theorem b2202 : SubtreeBound4 4 4 false p2202 :=
  checkPartition4_sound d2202 _ _ _ _ (by decide +kernel)
noncomputable def p3019 : PartialMachine 4 := unpackPartial4 1204617086
noncomputable def d3019 : SubtreeDB4 := (.node 1253626298 ⟨3,4,false,p3348,b3348⟩ (.node 1233205793 ⟨3,4,false,p3136,b3136⟩ (.node 1220953490 ⟨3,4,false,p3022,b3022⟩ (.node 1216869389 ⟨3,4,false,p3021,b3021⟩ (.node 1212785288 ⟨3,4,false,p3020,b3020⟩ .empty .empty) .empty) (.node 1225037591 ⟨3,4,false,p3023,b3023⟩ .empty .empty)) (.node 1241373995 ⟨3,4,false,p3314,b3314⟩ (.node 1237289894 ⟨3,4,false,p3233,b3233⟩ .empty .empty) (.node 1245458096 ⟨3,4,false,p3315,b3315⟩ .empty .empty))) (.node 1274046803 ⟨3,4,false,p3800,b3800⟩ (.node 1261794500 ⟨3,4,false,p3510,b3510⟩ (.node 1257710399 ⟨3,4,false,p3509,b3509⟩ .empty .empty) (.node 1265878601 ⟨3,4,false,p3655,b3655⟩ .empty .empty)) (.node 1282215005 ⟨3,4,false,p4010,b4010⟩ (.node 1278130904 ⟨3,4,false,p3913,b3913⟩ .empty .empty) (.node 1286299106 ⟨3,4,false,p4011,b4011⟩ .empty .empty))))
theorem b3019 : SubtreeBound4 4 4 false p3019 :=
  checkPartition4_sound d3019 _ _ _ _ (by decide +kernel)
noncomputable def p4092 : PartialMachine 4 := unpackPartial4 1290383207
noncomputable def d4092 : SubtreeDB4 := (.node 22903445699 ⟨3,4,false,p4213,b4213⟩ (.node 13898002994 ⟨3,4,false,p4097,b4097⟩ (.node 8494737371 ⟨3,4,false,p4095,b4095⟩ (.node 6693648830 ⟨3,4,false,p4094,b4094⟩ (.node 4892560289 ⟨3,4,false,p4093,b4093⟩ .empty .empty) .empty) (.node 10295825912 ⟨3,4,false,p4096,b4096⟩ .empty .empty)) (.node 17500180076 ⟨3,4,false,p4179,b4179⟩ (.node 15699091535 ⟨3,4,false,p4146,b4146⟩ .empty .empty) (.node 19301268617 ⟨3,4,false,p4212,b4212⟩ .empty .empty))) (.node 31908888404 ⟨3,4,false,p4441,b4441⟩ (.node 26505622781 ⟨3,4,false,p4343,b4343⟩ (.node 24704534240 ⟨3,4,false,p4342,b4342⟩ .empty .empty) (.node 28306711322 ⟨3,4,false,p4440,b4440⟩ .empty .empty)) (.node 35511065486 ⟨3,4,false,p4683,b4683⟩ (.node 33709976945 ⟨3,4,false,p4554,b4554⟩ .empty .empty) (.node 37312154027 ⟨3,4,false,p4764,b4764⟩ .empty .empty))))
theorem b4092 : SubtreeBound4 4 4 false p4092 :=
  checkPartition4_sound d4092 _ _ _ _ (by decide +kernel)
noncomputable def p4766 : PartialMachine 4 := unpackPartial4 1547681570
noncomputable def d4766 : SubtreeDB4 := (.node 1596690782 ⟨3,4,false,p4967,b4967⟩ (.node 1576270277 ⟨3,4,false,p4963,b4963⟩ (.node 1564017974 ⟨3,4,false,p4897,b4897⟩ (.node 1559933873 ⟨3,4,false,p4848,b4848⟩ (.node 1555849772 ⟨3,4,false,p4767,b4767⟩ .empty .empty) .empty) (.node 1568102075 ⟨3,4,false,p4898,b4898⟩ .empty .empty)) (.node 1584438479 ⟨3,4,false,p4965,b4965⟩ (.node 1580354378 ⟨3,4,false,p4964,b4964⟩ .empty .empty) (.node 1588522580 ⟨3,4,false,p4966,b4966⟩ .empty .empty))) (.node 1617111287 ⟨3,4,false,p5707,b5707⟩ (.node 1604858984 ⟨3,4,false,p5321,b5321⟩ (.node 1600774883 ⟨3,4,false,p5176,b5176⟩ .empty .empty) (.node 1608943085 ⟨3,4,false,p5482,b5482⟩ .empty .empty)) (.node 1625279489 ⟨3,4,false,p5709,b5709⟩ (.node 1621195388 ⟨3,4,false,p5708,b5708⟩ .empty .empty) (.node 1629363590 ⟨3,4,false,p5710,b5710⟩ .empty .empty))))
theorem b4766 : SubtreeBound4 4 4 false p4766 :=
  checkPartition4_sound d4766 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part018
