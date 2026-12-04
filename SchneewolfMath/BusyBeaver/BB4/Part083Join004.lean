import SchneewolfMath.BusyBeaver.BB4.Part083Join000
import SchneewolfMath.BusyBeaver.BB4.Part083Join001
import SchneewolfMath.BusyBeaver.BB4.Part083Join002
import SchneewolfMath.BusyBeaver.BB4.Part083Join003
import SchneewolfMath.BusyBeaver.BB4.Part083Tree000
import SchneewolfMath.BusyBeaver.BB4.Part083Tree004
import SchneewolfMath.BusyBeaver.BB4.Part083Tree007
import SchneewolfMath.BusyBeaver.BB4.Part083Tree008
import SchneewolfMath.BusyBeaver.BB4.Part083Tree010
import SchneewolfMath.BusyBeaver.BB4.Part083Tree011
import SchneewolfMath.BusyBeaver.BB4.Part083Tree013
import SchneewolfMath.BusyBeaver.BB4.Part083Tree016
import SchneewolfMath.BusyBeaver.BB4.Part083Tree020
import SchneewolfMath.BusyBeaver.BB4.Part083Tree022
import SchneewolfMath.BusyBeaver.BB4.Part083Tree024
import SchneewolfMath.BusyBeaver.BB4.Part083Tree028
import SchneewolfMath.BusyBeaver.BB4.Part083Tree031
import SchneewolfMath.BusyBeaver.BB4.Part083Tree032
import SchneewolfMath.BusyBeaver.BB4.Part083Tree035
import SchneewolfMath.BusyBeaver.BB4.Part083Tree037
import SchneewolfMath.BusyBeaver.BB4.Part083Tree039
import SchneewolfMath.BusyBeaver.BB4.Part083Tree040
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part083
noncomputable def p1 : PartialMachine 4 := unpackPartial4 175430249
noncomputable def d1 : SubtreeDB4 := (.node 175430501 ⟨3,4,false,p234,b234⟩ (.node 175430396 ⟨3,4,false,p230,b230⟩ (.node 175430333 ⟨3,4,false,p68,b68⟩ (.node 175430312 ⟨3,4,false,p3,b3⟩ (.node 175430291 ⟨3,4,false,p2,b2⟩ .empty .empty) .empty) (.node 175430354 ⟨3,4,false,p149,b149⟩ .empty .empty)) (.node 175430438 ⟨3,4,false,p232,b232⟩ (.node 175430417 ⟨3,4,false,p231,b231⟩ .empty .empty) (.node 175430459 ⟨3,4,false,p233,b233⟩ .empty .empty))) (.node 175430606 ⟨3,4,false,p1070,b1070⟩ (.node 175430543 ⟨3,4,false,p620,b620⟩ (.node 175430522 ⟨3,4,false,p411,b411⟩ .empty .empty) (.node 175430564 ⟨3,4,false,p861,b861⟩ .empty .empty)) (.node 175430648 ⟨3,4,false,p1072,b1072⟩ (.node 175430627 ⟨3,4,false,p1071,b1071⟩ .empty .empty) (.node 175430669 ⟨3,4,false,p1073,b1073⟩ .empty .empty))))
theorem b1 : SubtreeBound4 4 4 false p1 :=
  checkPartition4_sound d1 _ _ _ _ (by decide +kernel)
noncomputable def p1074 : PartialMachine 4 := unpackPartial4 261196370
noncomputable def d1074 : SubtreeDB4 := (.node 261307502 ⟨3,4,false,p1243,b1243⟩ (.node 261261197 ⟨3,4,false,p1239,b1239⟩ (.node 261233414 ⟨3,4,false,p1141,b1141⟩ (.node 261224153 ⟨3,4,false,p1140,b1140⟩ (.node 261214892 ⟨3,4,false,p1075,b1075⟩ .empty .empty) .empty) (.node 261242675 ⟨3,4,false,p1190,b1190⟩ .empty .empty)) (.node 261279719 ⟨3,4,false,p1241,b1241⟩ (.node 261270458 ⟨3,4,false,p1240,b1240⟩ .empty .empty) (.node 261288980 ⟨3,4,false,p1242,b1242⟩ .empty .empty))) (.node 261353807 ⟨3,4,false,p1951,b1951⟩ (.node 261326024 ⟨3,4,false,p1565,b1565⟩ (.node 261316763 ⟨3,4,false,p1404,b1404⟩ .empty .empty) (.node 261335285 ⟨3,4,false,p1790,b1790⟩ .empty .empty)) (.node 261372329 ⟨3,4,false,p1953,b1953⟩ (.node 261363068 ⟨3,4,false,p1952,b1952⟩ .empty .empty) (.node 261381590 ⟨3,4,false,p1954,b1954⟩ .empty .empty))))
theorem b1074 : SubtreeBound4 4 4 false p1074 :=
  checkPartition4_sound d1074 _ _ _ _ (by decide +kernel)
noncomputable def p1955 : PartialMachine 4 := unpackPartial4 346962491
noncomputable def d1955 : SubtreeDB4 := (.node 395971703 ⟨3,4,false,p2092,b2092⟩ (.node 375551198 ⟨3,4,false,p2088,b2088⟩ (.node 363298895 ⟨3,4,false,p2054,b2054⟩ (.node 359214794 ⟨3,4,false,p2021,b2021⟩ (.node 355130693 ⟨3,4,false,p1956,b1956⟩ .empty .empty) .empty) (.node 367382996 ⟨3,4,false,p2055,b2055⟩ .empty .empty)) (.node 383719400 ⟨3,4,false,p2090,b2090⟩ (.node 379635299 ⟨3,4,false,p2089,b2089⟩ .empty .empty) (.node 387803501 ⟨3,4,false,p2091,b2091⟩ .empty .empty))) (.node 416392208 ⟨3,4,false,p2656,b2656⟩ (.node 404139905 ⟨3,4,false,p2398,b2398⟩ (.node 400055804 ⟨3,4,false,p2285,b2285⟩ .empty .empty) (.node 408224006 ⟨3,4,false,p2543,b2543⟩ .empty .empty)) (.node 424560410 ⟨3,4,false,p2658,b2658⟩ (.node 420476309 ⟨3,4,false,p2657,b2657⟩ .empty .empty) (.node 428644511 ⟨3,4,false,p2659,b2659⟩ .empty .empty))))
theorem b1955 : SubtreeBound4 4 4 false p1955 :=
  checkPartition4_sound d1955 _ _ _ _ (by decide +kernel)
noncomputable def p2660 : PartialMachine 4 := unpackPartial4 432728612
noncomputable def d2660 : SubtreeDB4 := (.node 22045791104 ⟨3,4,false,p2797,b2797⟩ (.node 13040348399 ⟨3,4,false,p2793,b2793⟩ (.node 7637082776 ⟨3,4,false,p2743,b2743⟩ (.node 5835994235 ⟨3,4,false,p2710,b2710⟩ (.node 4034905694 ⟨3,4,false,p2661,b2661⟩ .empty .empty) .empty) (.node 9438171317 ⟨3,4,false,p2792,b2792⟩ .empty .empty)) (.node 16642525481 ⟨3,4,false,p2795,b2795⟩ (.node 14841436940 ⟨3,4,false,p2794,b2794⟩ .empty .empty) (.node 18443614022 ⟨3,4,false,p2796,b2796⟩ .empty .empty))) (.node 31051233809 ⟨3,4,false,p3265,b3265⟩ (.node 25647968186 ⟨3,4,false,p3119,b3119⟩ (.node 23846879645 ⟨3,4,false,p2974,b2974⟩ .empty .empty) (.node 27449056727 ⟨3,4,false,p3264,b3264⟩ .empty .empty)) (.node 34653410891 ⟨3,4,false,p3267,b3267⟩ (.node 32852322350 ⟨3,4,false,p3266,b3266⟩ .empty .empty) (.node 36454499432 ⟨3,4,false,p3268,b3268⟩ .empty .empty))))
theorem b2660 : SubtreeBound4 4 4 false p2660 :=
  checkPartition4_sound d2660 _ _ _ _ (by decide +kernel)
noncomputable def p3273 : PartialMachine 4 := unpackPartial4 1033091459
noncomputable def d3273 : SubtreeDB4 := (.node 1033091711 ⟨3,4,false,p4290,b4290⟩ (.node 1033091606 ⟨3,4,false,p4014,b4014⟩ (.node 1033091543 ⟨3,4,false,p3596,b3596⟩ (.node 1033091522 ⟨3,4,false,p3419,b3419⟩ (.node 1033091501 ⟨3,4,false,p3274,b3274⟩ .empty .empty) .empty) (.node 1033091564 ⟨3,4,false,p3789,b3789⟩ .empty .empty)) (.node 1033091648 ⟨3,4,false,p4064,b4064⟩ (.node 1033091627 ⟨3,4,false,p4015,b4015⟩ .empty .empty) (.node 1033091669 ⟨3,4,false,p4177,b4177⟩ .empty .empty))) (.node 1033091816 ⟨3,4,false,p5094,b5094⟩ (.node 1033091753 ⟨3,4,false,p4612,b4612⟩ (.node 1033091732 ⟨3,4,false,p4435,b4435⟩ .empty .empty) (.node 1033091774 ⟨3,4,false,p4853,b4853⟩ .empty .empty)) (.node 1033091858 ⟨3,4,false,p5192,b5192⟩ (.node 1033091837 ⟨3,4,false,p5095,b5095⟩ .empty .empty) (.node 1033091879 ⟨3,4,false,p5305,b5305⟩ .empty .empty))))
theorem b3273 : SubtreeBound4 4 4 false p3273 :=
  checkPartition4_sound d3273 _ _ _ _ (by decide +kernel)
noncomputable def p5434 : PartialMachine 4 := unpackPartial4 1118857580
noncomputable def d5434 : SubtreeDB4 := (.node 1118968712 ⟨3,4,false,p6307,b6307⟩ (.node 1118922407 ⟨3,4,false,p6031,b6031⟩ (.node 1118894624 ⟨3,4,false,p5661,b5661⟩ (.node 1118885363 ⟨3,4,false,p5660,b5660⟩ (.node 1118876102 ⟨3,4,false,p5435,b5435⟩ .empty .empty) .empty) (.node 1118903885 ⟨3,4,false,p5790,b5790⟩ .empty .empty)) (.node 1118940929 ⟨3,4,false,p6129,b6129⟩ (.node 1118931668 ⟨3,4,false,p6128,b6128⟩ .empty .empty) (.node 1118950190 ⟨3,4,false,p6194,b6194⟩ .empty .empty))) (.node 1119015017 ⟨3,4,false,p7111,b7111⟩ (.node 1118987234 ⟨3,4,false,p6645,b6645⟩ (.node 1118977973 ⟨3,4,false,p6484,b6484⟩ .empty .empty) (.node 1118996495 ⟨3,4,false,p6886,b6886⟩ .empty .empty)) (.node 1119033539 ⟨3,4,false,p7209,b7209⟩ (.node 1119024278 ⟨3,4,false,p7208,b7208⟩ .empty .empty) (.node 1119042800 ⟨3,4,false,p7306,b7306⟩ .empty .empty))))
theorem b5434 : SubtreeBound4 4 4 false p5434 :=
  checkPartition4_sound d5434 _ _ _ _ (by decide +kernel)
noncomputable def p7435 : PartialMachine 4 := unpackPartial4 1204623701
noncomputable def d7435 : SubtreeDB4 := (.node 1253632913 ⟨3,4,false,p8084,b8084⟩ (.node 1233212408 ⟨3,4,false,p7856,b7856⟩ (.node 1220960105 ⟨3,4,false,p7774,b7774⟩ (.node 1216876004 ⟨3,4,false,p7613,b7613⟩ (.node 1212791903 ⟨3,4,false,p7436,b7436⟩ .empty .empty) .empty) (.node 1225044206 ⟨3,4,false,p7775,b7775⟩ .empty .empty)) (.node 1241380610 ⟨3,4,false,p8034,b8034⟩ (.node 1237296509 ⟨3,4,false,p7953,b7953⟩ .empty .empty) (.node 1245464711 ⟨3,4,false,p8035,b8035⟩ .empty .empty))) (.node 1274053418 ⟨3,4,false,p8680,b8680⟩ (.node 1261801115 ⟨3,4,false,p8422,b8422⟩ (.node 1257717014 ⟨3,4,false,p8277,b8277⟩ .empty .empty) (.node 1265885216 ⟨3,4,false,p8567,b8567⟩ .empty .empty)) (.node 1282221620 ⟨3,4,false,p8890,b8890⟩ (.node 1278137519 ⟨3,4,false,p8793,b8793⟩ .empty .empty) (.node 1286305721 ⟨3,4,false,p8891,b8891⟩ .empty .empty))))
theorem b7435 : SubtreeBound4 4 4 false p7435 :=
  checkPartition4_sound d7435 _ _ _ _ (by decide +kernel)
noncomputable def p8972 : PartialMachine 4 := unpackPartial4 1290389822
noncomputable def d8972 : SubtreeDB4 := (.node 22903452314 ⟨3,4,false,p9461,b9461⟩ (.node 13898009609 ⟨3,4,false,p9329,b9329⟩ (.node 8494743986 ⟨3,4,false,p9231,b9231⟩ (.node 6693655445 ⟨3,4,false,p9134,b9134⟩ (.node 4892566904 ⟨3,4,false,p8973,b8973⟩ .empty .empty) .empty) (.node 10295832527 ⟨3,4,false,p9328,b9328⟩ .empty .empty)) (.node 17500186691 ⟨3,4,false,p9411,b9411⟩ (.node 15699098150 ⟨3,4,false,p9378,b9378⟩ .empty .empty) (.node 19301275232 ⟨3,4,false,p9460,b9460⟩ .empty .empty))) (.node 31908895019 ⟨3,4,false,p9929,b9929⟩ (.node 26505629396 ⟨3,4,false,p9783,b9783⟩ (.node 24704540855 ⟨3,4,false,p9638,b9638⟩ .empty .empty) (.node 28306717937 ⟨3,4,false,p9928,b9928⟩ .empty .empty)) (.node 35511072101 ⟨3,4,false,p10123,b10123⟩ (.node 33709983560 ⟨3,4,false,p10026,b10026⟩ .empty .empty) (.node 37312160642 ⟨3,4,false,p10204,b10204⟩ .empty .empty))))
theorem b8972 : SubtreeBound4 4 4 false p8972 :=
  checkPartition4_sound d8972 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part083
