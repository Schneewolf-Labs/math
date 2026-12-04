import SchneewolfMath.BusyBeaver.BB4.Part177Join000
import SchneewolfMath.BusyBeaver.BB4.Part177Join001
import SchneewolfMath.BusyBeaver.BB4.Part177Join002
import SchneewolfMath.BusyBeaver.BB4.Part177Join003
import SchneewolfMath.BusyBeaver.BB4.Part177Tree000
import SchneewolfMath.BusyBeaver.BB4.Part177Tree001
import SchneewolfMath.BusyBeaver.BB4.Part177Tree002
import SchneewolfMath.BusyBeaver.BB4.Part177Tree003
import SchneewolfMath.BusyBeaver.BB4.Part177Tree004
import SchneewolfMath.BusyBeaver.BB4.Part177Tree005
import SchneewolfMath.BusyBeaver.BB4.Part177Tree006
import SchneewolfMath.BusyBeaver.BB4.Part177Tree007
import SchneewolfMath.BusyBeaver.BB4.Part177Tree008
import SchneewolfMath.BusyBeaver.BB4.Part177Tree009
import SchneewolfMath.BusyBeaver.BB4.Part177Tree010
import SchneewolfMath.BusyBeaver.BB4.Part177Tree013
import SchneewolfMath.BusyBeaver.BB4.Part177Tree014
import SchneewolfMath.BusyBeaver.BB4.Part177Tree015
import SchneewolfMath.BusyBeaver.BB4.Part177Tree016
import SchneewolfMath.BusyBeaver.BB4.Part177Tree017
import SchneewolfMath.BusyBeaver.BB4.Part177Tree018
import SchneewolfMath.BusyBeaver.BB4.Part177Tree019
import SchneewolfMath.BusyBeaver.BB4.Part177Tree020
import SchneewolfMath.BusyBeaver.BB4.Part177Tree021
import SchneewolfMath.BusyBeaver.BB4.Part177Tree022
import SchneewolfMath.BusyBeaver.BB4.Part177Tree023
import SchneewolfMath.BusyBeaver.BB4.Part177Tree024
import SchneewolfMath.BusyBeaver.BB4.Part177Tree025
import SchneewolfMath.BusyBeaver.BB4.Part177Tree026
import SchneewolfMath.BusyBeaver.BB4.Part177Tree028
import SchneewolfMath.BusyBeaver.BB4.Part177Tree029
import SchneewolfMath.BusyBeaver.BB4.Part177Tree030
import SchneewolfMath.BusyBeaver.BB4.Part177Tree032
import SchneewolfMath.BusyBeaver.BB4.Part177Tree035
import SchneewolfMath.BusyBeaver.BB4.Part177Tree036
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part177
noncomputable def p4 : PartialMachine 4 := unpackPartial4 58156011
noncomputable def d4 : SubtreeDB4 := (.node 1087349463 ⟨3,4,false,p285,b285⟩ (.node 658518858 ⟨3,4,false,p9,b9⟩ (.node 401220495 ⟨3,4,false,p7,b7⟩ (.node 315454374 ⟨3,4,false,p6,b6⟩ (.node 229688253 ⟨3,4,false,p5,b5⟩ .empty .empty) .empty) (.node 486986616 ⟨3,4,false,p8,b8⟩ .empty .empty)) (.node 830051100 ⟨3,4,false,p187,b187⟩ (.node 744284979 ⟨3,4,false,p186,b186⟩ .empty .empty) (.node 915817221 ⟨3,4,false,p188,b188⟩ .empty .empty))) (.node 1516180068 ⟨3,4,false,p481,b481⟩ (.node 1258881705 ⟨3,4,false,p479,b479⟩ (.node 1173115584 ⟨3,4,false,p478,b478⟩ .empty .empty) (.node 1344647826 ⟨3,4,false,p480,b480⟩ .empty .empty)) (.node 1687712310 ⟨3,4,false,p659,b659⟩ (.node 1601946189 ⟨3,4,false,p658,b658⟩ .empty .empty) (.node 1773478431 ⟨3,4,false,p724,b724⟩ .empty .empty))))
theorem b4 : SubtreeBound4 4 4 false p4 :=
  checkPartition4_sound d4 _ _ _ _ (by decide +kernel)
noncomputable def p869 : PartialMachine 4 := unpackPartial4 58544973
noncomputable def d869 : SubtreeDB4 := (.node 58545225 ⟨3,3,false,p1294,b1294⟩ (.node 58545120 ⟨3,3,false,p1050,b1050⟩ (.node 58545057 ⟨3,3,false,p872,b872⟩ (.node 58545036 ⟨3,3,false,p871,b871⟩ (.node 58545015 ⟨3,3,false,p870,b870⟩ .empty .empty) .empty) (.node 58545078 ⟨3,4,false,p953,b953⟩ .empty .empty)) (.node 58545162 ⟨3,3,false,p1132,b1132⟩ (.node 58545141 ⟨3,3,false,p1051,b1051⟩ .empty .empty) (.node 58545183 ⟨3,4,false,p1133,b1133⟩ .empty .empty))) (.node 58545330 ⟨3,3,false,p1506,b1506⟩ (.node 58545267 ⟨3,3,false,p1376,b1376⟩ (.node 58545246 ⟨3,3,false,p1375,b1375⟩ .empty .empty) (.node 58545288 ⟨3,4,false,p1377,b1377⟩ .empty .empty)) (.node 58545372 ⟨3,3,false,p1588,b1588⟩ (.node 58545351 ⟨3,3,false,p1507,b1507⟩ .empty .empty) (.node 58545393 ⟨3,4,false,p1589,b1589⟩ .empty .empty))))
theorem b869 : SubtreeBound4 4 3 false p869 :=
  checkPartition4_sound d869 _ _ _ _ (by decide +kernel)
noncomputable def p1766 : PartialMachine 4 := unpackPartial4 58739454
noncomputable def d1766 : SubtreeDB4 := (.node 58850586 ⟨3,3,false,p2159,b2159⟩ (.node 58804281 ⟨3,3,false,p1867,b1867⟩ (.node 58776498 ⟨3,3,false,p1769,b1769⟩ (.node 58767237 ⟨3,3,false,p1768,b1768⟩ (.node 58757976 ⟨3,3,false,p1767,b1767⟩ .empty .empty) .empty) (.node 58785759 ⟨3,4,false,p1770,b1770⟩ .empty .empty)) (.node 58822803 ⟨3,3,false,p1949,b1949⟩ (.node 58813542 ⟨3,3,false,p1948,b1948⟩ .empty .empty) (.node 58832064 ⟨3,4,false,p1950,b1950⟩ .empty .empty))) (.node 58896891 ⟨3,3,false,p2355,b2355⟩ (.node 58869108 ⟨3,3,false,p2241,b2241⟩ (.node 58859847 ⟨3,3,false,p2240,b2240⟩ .empty .empty) (.node 58878369 ⟨3,4,false,p2242,b2242⟩ .empty .empty)) (.node 58915413 ⟨3,3,false,p2437,b2437⟩ (.node 58906152 ⟨3,3,false,p2436,b2436⟩ .empty .empty) (.node 58924674 ⟨3,4,false,p2438,b2438⟩ .empty .empty))))
theorem b1766 : SubtreeBound4 4 3 false p1766 :=
  checkPartition4_sound d1766 _ _ _ _ (by decide +kernel)
noncomputable def p2664 : PartialMachine 4 := unpackPartial4 59128416
noncomputable def d2664 : SubtreeDB4 := (.node 21672190908 ⟨3,4,false,p3201,b3201⟩ (.node 12666748203 ⟨3,4,false,p2829,b2829⟩ (.node 7263482580 ⟨3,4,false,p2667,b2667⟩ (.node 5462394039 ⟨3,4,false,p2666,b2666⟩ (.node 3661305498 ⟨3,4,false,p2665,b2665⟩ .empty .empty) .empty) (.node 9064571121 ⟨3,4,false,p2764,b2764⟩ .empty .empty)) (.node 16268925285 ⟨3,4,false,p3135,b3135⟩ (.node 14467836744 ⟨3,4,false,p2974,b2974⟩ .empty .empty) (.node 18070013826 ⟨3,4,false,p3168,b3168⟩ .empty .empty))) (.node 30677633613 ⟨3,4,false,p3429,b3429⟩ (.node 25274367990 ⟨3,4,false,p3331,b3331⟩ (.node 23473279449 ⟨3,4,false,p3330,b3330⟩ .empty .empty) (.node 27075456531 ⟨3,4,false,p3332,b3332⟩ .empty .empty)) (.node 34279810695 ⟨3,4,false,p3751,b3751⟩ (.node 32478722154 ⟨3,4,false,p3622,b3622⟩ .empty .empty) (.node 36080899236 ⟨3,4,false,p3752,b3752⟩ .empty .empty))))
theorem b2664 : SubtreeBound4 4 4 false p2664 :=
  checkPartition4_sound d2664 _ _ _ _ (by decide +kernel)
noncomputable def p3833 : PartialMachine 4 := unpackPartial4 59517378
noncomputable def d3833 : SubtreeDB4 := (.node 59628510 ⟨3,3,false,p4402,b4402⟩ (.node 59582205 ⟨3,3,false,p4014,b4014⟩ (.node 59554422 ⟨3,3,false,p3916,b3916⟩ (.node 59545161 ⟨3,3,false,p3915,b3915⟩ (.node 59535900 ⟨3,3,false,p3834,b3834⟩ .empty .empty) .empty) (.node 59563683 ⟨3,4,false,p3917,b3917⟩ .empty .empty)) (.node 59600727 ⟨3,3,false,p4096,b4096⟩ (.node 59591466 ⟨3,3,false,p4095,b4095⟩ .empty .empty) (.node 59609988 ⟨3,4,false,p4177,b4177⟩ .empty .empty))) (.node 59674815 ⟨3,3,false,p4614,b4614⟩ (.node 59647032 ⟨3,3,false,p4484,b4484⟩ (.node 59637771 ⟨3,3,false,p4483,b4483⟩ .empty .empty) (.node 59656293 ⟨3,4,false,p4485,b4485⟩ .empty .empty)) (.node 59693337 ⟨3,3,false,p4696,b4696⟩ (.node 59684076 ⟨3,3,false,p4695,b4695⟩ .empty .empty) (.node 59702598 ⟨3,4,false,p4697,b4697⟩ .empty .empty))))
theorem b3833 : SubtreeBound4 4 3 false p3833 :=
  checkPartition4_sound d3833 _ _ _ _ (by decide +kernel)
noncomputable def p4908 : PartialMachine 4 := unpackPartial4 60100821
noncomputable def d4908 : SubtreeDB4 := (.node 1089294273 ⟨3,4,false,p5221,b5221⟩ (.node 660463668 ⟨3,4,false,p4913,b4913⟩ (.node 403165305 ⟨3,4,false,p4911,b4911⟩ (.node 317399184 ⟨3,4,false,p4910,b4910⟩ (.node 231633063 ⟨3,4,false,p4909,b4909⟩ .empty .empty) .empty) (.node 488931426 ⟨3,4,false,p4912,b4912⟩ .empty .empty)) (.node 831995910 ⟨3,4,false,p5123,b5123⟩ (.node 746229789 ⟨3,4,false,p5026,b5026⟩ .empty .empty) (.node 917762031 ⟨3,4,false,p5124,b5124⟩ .empty .empty))) (.node 1518124878 ⟨3,4,false,p5385,b5385⟩ (.node 1260826515 ⟨3,4,false,p5383,b5383⟩ (.node 1175060394 ⟨3,4,false,p5382,b5382⟩ .empty .empty) (.node 1346592636 ⟨3,4,false,p5384,b5384⟩ .empty .empty)) (.node 1689657120 ⟨3,4,false,p5723,b5723⟩ (.node 1603890999 ⟨3,4,false,p5562,b5562⟩ .empty .empty) (.node 1775423241 ⟨3,4,false,p5724,b5724⟩ .empty .empty))))
theorem b4908 : SubtreeBound4 4 4 false p4908 :=
  checkPartition4_sound d4908 _ _ _ _ (by decide +kernel)
noncomputable def p5869 : PartialMachine 4 := unpackPartial4 60489783
noncomputable def d5869 : SubtreeDB4 := (.node 60490035 ⟨3,3,false,p6342,b6342⟩ (.node 60489930 ⟨3,3,false,p6082,b6082⟩ (.node 60489867 ⟨3,3,false,p5952,b5952⟩ (.node 60489846 ⟨3,3,false,p5871,b5871⟩ (.node 60489825 ⟨3,3,false,p5870,b5870⟩ .empty .empty) .empty) (.node 60489888 ⟨3,4,false,p5953,b5953⟩ .empty .empty)) (.node 60489972 ⟨3,3,false,p6164,b6164⟩ (.node 60489951 ⟨3,3,false,p6083,b6083⟩ .empty .empty) (.node 60489993 ⟨3,4,false,p6165,b6165⟩ .empty .empty))) (.node 60490140 ⟨3,3,false,p6666,b6666⟩ (.node 60490077 ⟨3,3,false,p6504,b6504⟩ (.node 60490056 ⟨3,3,false,p6423,b6423⟩ .empty .empty) (.node 60490098 ⟨3,4,false,p6505,b6505⟩ .empty .empty)) (.node 60490182 ⟨3,3,false,p6748,b6748⟩ (.node 60490161 ⟨3,3,false,p6667,b6667⟩ .empty .empty) (.node 60490203 ⟨3,4,false,p6749,b6749⟩ .empty .empty))))
theorem b5869 : SubtreeBound4 4 3 false p5869 :=
  checkPartition4_sound d5869 _ _ _ _ (by decide +kernel)
noncomputable def p6942 : PartialMachine 4 := unpackPartial4 60684264
noncomputable def d6942 : SubtreeDB4 := (.node 60795396 ⟨3,3,false,p7335,b7335⟩ (.node 60749091 ⟨3,3,false,p7107,b7107⟩ (.node 60721308 ⟨3,3,false,p7025,b7025⟩ (.node 60712047 ⟨3,3,false,p7024,b7024⟩ (.node 60702786 ⟨3,3,false,p6943,b6943⟩ .empty .empty) .empty) (.node 60730569 ⟨3,4,false,p7026,b7026⟩ .empty .empty)) (.node 60767613 ⟨3,3,false,p7189,b7189⟩ (.node 60758352 ⟨3,3,false,p7188,b7188⟩ .empty .empty) (.node 60776874 ⟨3,4,false,p7190,b7190⟩ .empty .empty))) (.node 60841701 ⟨3,3,false,p7547,b7547⟩ (.node 60813918 ⟨3,3,false,p7417,b7417⟩ (.node 60804657 ⟨3,3,false,p7416,b7416⟩ .empty .empty) (.node 60823179 ⟨3,4,false,p7418,b7418⟩ .empty .empty)) (.node 60860223 ⟨3,3,false,p7629,b7629⟩ (.node 60850962 ⟨3,3,false,p7628,b7628⟩ .empty .empty) (.node 60869484 ⟨3,4,false,p7630,b7630⟩ .empty .empty))))
theorem b6942 : SubtreeBound4 4 3 false p6942 :=
  checkPartition4_sound d6942 _ _ _ _ (by decide +kernel)
noncomputable def p7792 : PartialMachine 4 := unpackPartial4 61073226
noncomputable def d7792 : SubtreeDB4 := (.node 21674135718 ⟨3,4,false,p8585,b8585⟩ (.node 12668693013 ⟨3,4,false,p8165,b8165⟩ (.node 7265427390 ⟨3,4,false,p8131,b8131⟩ (.node 5464338849 ⟨3,4,false,p7970,b7970⟩ (.node 3663250308 ⟨3,4,false,p7793,b7793⟩ .empty .empty) .empty) (.node 9066515931 ⟨3,4,false,p8132,b8132⟩ .empty .empty)) (.node 16270870095 ⟨3,4,false,p8471,b8471⟩ (.node 14469781554 ⟨3,4,false,p8310,b8310⟩ .empty .empty) (.node 18071958636 ⟨3,4,false,p8552,b8552⟩ .empty .empty))) (.node 30679578423 ⟨3,4,false,p8925,b8925⟩ (.node 25276312800 ⟨3,4,false,p8827,b8827⟩ (.node 23475224259 ⟨3,4,false,p8714,b8714⟩ .empty .empty) (.node 27077401341 ⟨3,4,false,p8828,b8828⟩ .empty .empty)) (.node 34281755505 ⟨3,4,false,p9231,b9231⟩ (.node 32480666964 ⟨3,4,false,p9102,b9102⟩ .empty .empty) (.node 36082844046 ⟨3,4,false,p9232,b9232⟩ .empty .empty))))
theorem b7792 : SubtreeBound4 4 4 false p7792 :=
  checkPartition4_sound d7792 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part177
