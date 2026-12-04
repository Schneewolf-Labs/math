import SchneewolfMath.BusyBeaver.BB4.Part036Join000
import SchneewolfMath.BusyBeaver.BB4.Part036Join001
import SchneewolfMath.BusyBeaver.BB4.Part036Join002
import SchneewolfMath.BusyBeaver.BB4.Part036Tree000
import SchneewolfMath.BusyBeaver.BB4.Part036Tree001
import SchneewolfMath.BusyBeaver.BB4.Part036Tree002
import SchneewolfMath.BusyBeaver.BB4.Part036Tree003
import SchneewolfMath.BusyBeaver.BB4.Part036Tree005
import SchneewolfMath.BusyBeaver.BB4.Part036Tree009
import SchneewolfMath.BusyBeaver.BB4.Part036Tree011
import SchneewolfMath.BusyBeaver.BB4.Part036Tree012
import SchneewolfMath.BusyBeaver.BB4.Part036Tree013
import SchneewolfMath.BusyBeaver.BB4.Part036Tree015
import SchneewolfMath.BusyBeaver.BB4.Part036Tree016
import SchneewolfMath.BusyBeaver.BB4.Part036Tree017
import SchneewolfMath.BusyBeaver.BB4.Part036Tree018
import SchneewolfMath.BusyBeaver.BB4.Part036Tree020
import SchneewolfMath.BusyBeaver.BB4.Part036Tree021
import SchneewolfMath.BusyBeaver.BB4.Part036Tree023
import SchneewolfMath.BusyBeaver.BB4.Part036Tree024
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part036
noncomputable def p1 : PartialMachine 4 := unpackPartial4 175425839
noncomputable def d1 : SubtreeDB4 := (.node 175426091 ⟨3,4,false,p10,b10⟩ (.node 175425986 ⟨3,4,false,p6,b6⟩ (.node 175425923 ⟨3,4,false,p4,b4⟩ (.node 175425902 ⟨3,4,false,p3,b3⟩ (.node 175425881 ⟨3,4,false,p2,b2⟩ .empty .empty) .empty) (.node 175425944 ⟨3,4,false,p5,b5⟩ .empty .empty)) (.node 175426028 ⟨3,4,false,p8,b8⟩ (.node 175426007 ⟨3,4,false,p7,b7⟩ .empty .empty) (.node 175426049 ⟨3,4,false,p9,b9⟩ .empty .empty))) (.node 175426196 ⟨3,4,false,p350,b350⟩ (.node 175426133 ⟨3,4,false,p156,b156⟩ (.node 175426112 ⟨3,4,false,p91,b91⟩ .empty .empty) (.node 175426154 ⟨3,4,false,p285,b285⟩ .empty .empty)) (.node 175426238 ⟨3,4,false,p352,b352⟩ (.node 175426217 ⟨3,4,false,p351,b351⟩ .empty .empty) (.node 175426259 ⟨3,4,false,p353,b353⟩ .empty .empty))))
theorem b1 : SubtreeBound4 4 4 false p1 :=
  checkPartition4_sound d1 _ _ _ _ (by decide +kernel)
noncomputable def p354 : PartialMachine 4 := unpackPartial4 261191960
noncomputable def d354 : SubtreeDB4 := (.node 261303092 ⟨3,4,false,p363,b363⟩ (.node 261256787 ⟨3,4,false,p359,b359⟩ (.node 261229004 ⟨3,4,false,p357,b357⟩ (.node 261219743 ⟨3,4,false,p356,b356⟩ (.node 261210482 ⟨3,4,false,p355,b355⟩ .empty .empty) .empty) (.node 261238265 ⟨3,4,false,p358,b358⟩ .empty .empty)) (.node 261275309 ⟨3,4,false,p361,b361⟩ (.node 261266048 ⟨3,4,false,p360,b360⟩ .empty .empty) (.node 261284570 ⟨3,4,false,p362,b362⟩ .empty .empty))) (.node 261349397 ⟨3,4,false,p623,b623⟩ (.node 261321614 ⟨3,4,false,p413,b413⟩ (.node 261312353 ⟨3,4,false,p364,b364⟩ .empty .empty) (.node 261330875 ⟨3,4,false,p526,b526⟩ .empty .empty)) (.node 261367919 ⟨3,4,false,p625,b625⟩ (.node 261358658 ⟨3,4,false,p624,b624⟩ .empty .empty) (.node 261377180 ⟨3,4,false,p626,b626⟩ .empty .empty))))
theorem b354 : SubtreeBound4 4 4 false p354 :=
  checkPartition4_sound d354 _ _ _ _ (by decide +kernel)
noncomputable def p627 : PartialMachine 4 := unpackPartial4 346958081
noncomputable def d627 : SubtreeDB4 := (.node 395967293 ⟨3,4,false,p636,b636⟩ (.node 375546788 ⟨3,4,false,p632,b632⟩ (.node 363294485 ⟨3,4,false,p630,b630⟩ (.node 359210384 ⟨3,4,false,p629,b629⟩ (.node 355126283 ⟨3,4,false,p628,b628⟩ .empty .empty) .empty) (.node 367378586 ⟨3,4,false,p631,b631⟩ .empty .empty)) (.node 383714990 ⟨3,4,false,p634,b634⟩ (.node 379630889 ⟨3,4,false,p633,b633⟩ .empty .empty) (.node 387799091 ⟨3,4,false,p635,b635⟩ .empty .empty))) (.node 416387798 ⟨3,4,false,p768,b768⟩ (.node 404135495 ⟨3,4,false,p686,b686⟩ (.node 400051394 ⟨3,4,false,p685,b685⟩ .empty .empty) (.node 408219596 ⟨3,4,false,p767,b767⟩ .empty .empty)) (.node 424556000 ⟨3,4,false,p770,b770⟩ (.node 420471899 ⟨3,4,false,p769,b769⟩ .empty .empty) (.node 428640101 ⟨3,4,false,p771,b771⟩ .empty .empty))))
theorem b627 : SubtreeBound4 4 4 false p627 :=
  checkPartition4_sound d627 _ _ _ _ (by decide +kernel)
noncomputable def p772 : PartialMachine 4 := unpackPartial4 432724202
noncomputable def d772 : SubtreeDB4 := (.node 22045786694 ⟨3,4,false,p781,b781⟩ (.node 13040343989 ⟨3,4,false,p777,b777⟩ (.node 7637078366 ⟨3,4,false,p775,b775⟩ (.node 5835989825 ⟨3,4,false,p774,b774⟩ (.node 4034901284 ⟨3,4,false,p773,b773⟩ .empty .empty) .empty) (.node 9438166907 ⟨3,4,false,p776,b776⟩ .empty .empty)) (.node 16642521071 ⟨3,4,false,p779,b779⟩ (.node 14841432530 ⟨3,4,false,p778,b778⟩ .empty .empty) (.node 18443609612 ⟨3,4,false,p780,b780⟩ .empty .empty))) (.node 31051229399 ⟨3,4,false,p1009,b1009⟩ (.node 25647963776 ⟨3,4,false,p911,b911⟩ (.node 23846875235 ⟨3,4,false,p846,b846⟩ .empty .empty) (.node 27449052317 ⟨3,4,false,p1008,b1008⟩ .empty .empty)) (.node 34653406481 ⟨3,4,false,p1011,b1011⟩ (.node 32852317940 ⟨3,4,false,p1010,b1010⟩ .empty .empty) (.node 36454495022 ⟨3,4,false,p1012,b1012⟩ .empty .empty))))
theorem b772 : SubtreeBound4 4 4 false p772 :=
  checkPartition4_sound d772 _ _ _ _ (by decide +kernel)
noncomputable def p1017 : PartialMachine 4 := unpackPartial4 1033087049
noncomputable def d1017 : SubtreeDB4 := (.node 1033087301 ⟨3,4,false,p1698,b1698⟩ (.node 1033087196 ⟨3,4,false,p1438,b1438⟩ (.node 1033087133 ⟨3,4,false,p1292,b1292⟩ (.node 1033087112 ⟨3,4,false,p1131,b1131⟩ (.node 1033087091 ⟨3,4,false,p1018,b1018⟩ .empty .empty) .empty) (.node 1033087154 ⟨3,4,false,p1293,b1293⟩ .empty .empty)) (.node 1033087238 ⟨3,4,false,p1488,b1488⟩ (.node 1033087217 ⟨3,4,false,p1439,b1439⟩ .empty .empty) (.node 1033087259 ⟨3,4,false,p1585,b1585⟩ .empty .empty))) (.node 1033087406 ⟨3,4,false,p2438,b2438⟩ (.node 1033087343 ⟨3,4,false,p2036,b2036⟩ (.node 1033087322 ⟨3,4,false,p1843,b1843⟩ .empty .empty) (.node 1033087364 ⟨3,4,false,p2261,b2261⟩ .empty .empty)) (.node 1033087448 ⟨3,4,false,p2536,b2536⟩ (.node 1033087427 ⟨3,4,false,p2439,b2439⟩ .empty .empty) (.node 1033087469 ⟨3,4,false,p2649,b2649⟩ .empty .empty))))
theorem b1017 : SubtreeBound4 4 4 false p1017 :=
  checkPartition4_sound d1017 _ _ _ _ (by decide +kernel)
noncomputable def p2778 : PartialMachine 4 := unpackPartial4 1118853170
noncomputable def d2778 : SubtreeDB4 := (.node 1118964302 ⟨3,4,false,p3299,b3299⟩ (.node 1118917997 ⟨3,4,false,p3055,b3055⟩ (.node 1118890214 ⟨3,4,false,p2957,b2957⟩ (.node 1118880953 ⟨3,4,false,p2828,b2828⟩ (.node 1118871692 ⟨3,4,false,p2779,b2779⟩ .empty .empty) .empty) (.node 1118899475 ⟨3,4,false,p2958,b2958⟩ .empty .empty)) (.node 1118936519 ⟨3,4,false,p3153,b3153⟩ (.node 1118927258 ⟨3,4,false,p3152,b3152⟩ .empty .empty) (.node 1118945780 ⟨3,4,false,p3186,b3186⟩ .empty .empty))) (.node 1119010607 ⟨3,4,false,p3783,b3783⟩ (.node 1118982824 ⟨3,4,false,p3413,b3413⟩ (.node 1118973563 ⟨3,4,false,p3300,b3300⟩ .empty .empty) (.node 1118992085 ⟨3,4,false,p3638,b3638⟩ .empty .empty)) (.node 1119029129 ⟨3,4,false,p3881,b3881⟩ (.node 1119019868 ⟨3,4,false,p3880,b3880⟩ .empty .empty) (.node 1119038390 ⟨3,4,false,p3978,b3978⟩ .empty .empty))))
theorem b2778 : SubtreeBound4 4 4 false p2778 :=
  checkPartition4_sound d2778 _ _ _ _ (by decide +kernel)
noncomputable def p4107 : PartialMachine 4 := unpackPartial4 1204619291
noncomputable def d4107 : SubtreeDB4 := (.node 1253628503 ⟨3,4,false,p4564,b4564⟩ (.node 1233207998 ⟨3,4,false,p4336,b4336⟩ (.node 1220955695 ⟨3,4,false,p4222,b4222⟩ (.node 1216871594 ⟨3,4,false,p4109,b4109⟩ (.node 1212787493 ⟨3,4,false,p4108,b4108⟩ .empty .empty) .empty) (.node 1225039796 ⟨3,4,false,p4223,b4223⟩ .empty .empty)) (.node 1241376200 ⟨3,4,false,p4514,b4514⟩ (.node 1237292099 ⟨3,4,false,p4433,b4433⟩ .empty .empty) (.node 1245460301 ⟨3,4,false,p4515,b4515⟩ .empty .empty))) (.node 1274049008 ⟨3,4,false,p5016,b5016⟩ (.node 1261796705 ⟨3,4,false,p4726,b4726⟩ (.node 1257712604 ⟨3,4,false,p4725,b4725⟩ .empty .empty) (.node 1265880806 ⟨3,4,false,p4871,b4871⟩ .empty .empty)) (.node 1282217210 ⟨3,4,false,p5226,b5226⟩ (.node 1278133109 ⟨3,4,false,p5129,b5129⟩ .empty .empty) (.node 1286301311 ⟨3,4,false,p5227,b5227⟩ .empty .empty))))
theorem b4107 : SubtreeBound4 4 4 false p4107 :=
  checkPartition4_sound d4107 _ _ _ _ (by decide +kernel)
noncomputable def p5308 : PartialMachine 4 := unpackPartial4 1290385412
noncomputable def d5308 : SubtreeDB4 := (.node 22903447904 ⟨3,4,false,p5525,b5525⟩ (.node 13898005199 ⟨3,4,false,p5409,b5409⟩ (.node 8494739576 ⟨3,4,false,p5407,b5407⟩ (.node 6693651035 ⟨3,4,false,p5374,b5374⟩ (.node 4892562494 ⟨3,4,false,p5309,b5309⟩ .empty .empty) .empty) (.node 10295828117 ⟨3,4,false,p5408,b5408⟩ .empty .empty)) (.node 17500182281 ⟨3,4,false,p5491,b5491⟩ (.node 15699093740 ⟨3,4,false,p5458,b5458⟩ .empty .empty) (.node 19301270822 ⟨3,4,false,p5524,b5524⟩ .empty .empty))) (.node 31908890609 ⟨3,4,false,p5945,b5945⟩ (.node 26505624986 ⟨3,4,false,p5847,b5847⟩ (.node 24704536445 ⟨3,4,false,p5686,b5686⟩ .empty .empty) (.node 28306713527 ⟨3,4,false,p5944,b5944⟩ .empty .empty)) (.node 35511067691 ⟨3,4,false,p6139,b6139⟩ (.node 33709979150 ⟨3,4,false,p6042,b6042⟩ .empty .empty) (.node 37312156232 ⟨3,4,false,p6220,b6220⟩ .empty .empty))))
theorem b5308 : SubtreeBound4 4 4 false p5308 :=
  checkPartition4_sound d5308 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part036
