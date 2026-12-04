import SchneewolfMath.BusyBeaver.BB4.Part069MergedTree000
import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part069
noncomputable def p14 : PartialMachine 4 := unpackPartial4 1115597708
noncomputable def d14 : SubtreeDB4 := (.node 1164606920 ⟨2,4,false,p71,b71⟩ (.node 1144186415 ⟨2,4,false,p51,b51⟩ (.node 1131934112 ⟨2,4,false,p33,b33⟩ (.node 1127850011 ⟨2,4,false,p32,b32⟩ (.node 1123765910 ⟨2,4,false,p15,b15⟩ .empty .empty) .empty) (.node 1136018213 ⟨2,4,false,p34,b34⟩ .empty .empty)) (.node 1152354617 ⟨2,4,false,p53,b53⟩ (.node 1148270516 ⟨2,4,false,p52,b52⟩ .empty .empty) (.node 1156438718 ⟨2,4,false,p70,b70⟩ .empty .empty))) (.node 1185027425 ⟨2,4,false,p107,b107⟩ (.node 1172775122 ⟨2,4,false,p89,b89⟩ (.node 1168691021 ⟨2,4,false,p88,b88⟩ .empty .empty) (.node 1176859223 ⟨2,4,false,p90,b90⟩ .empty .empty)) (.node 1193195627 ⟨2,4,false,p141,b141⟩ (.node 1189111526 ⟨2,4,false,p124,b124⟩ .empty .empty) (.node 1197279728 ⟨2,4,false,p158,b158⟩ .empty .empty))))
theorem b14 : SubtreeBound4 3 4 false p14 :=
  checkPartition4_sound d14 _ _ _ _ (by decide +kernel)
noncomputable def p178 : PartialMachine 4 := unpackPartial4 1544428313
noncomputable def d178 : SubtreeDB4 := (.node 23157490805 ⟨2,4,false,p187,b187⟩ (.node 14152048100 ⟨2,4,false,p183,b183⟩ (.node 8748782477 ⟨2,4,false,p181,b181⟩ (.node 6947693936 ⟨2,4,false,p180,b180⟩ (.node 5146605395 ⟨2,4,false,p179,b179⟩ .empty .empty) .empty) (.node 10549871018 ⟨2,4,false,p182,b182⟩ .empty .empty)) (.node 17754225182 ⟨2,4,false,p185,b185⟩ (.node 15953136641 ⟨2,4,false,p184,b184⟩ .empty .empty) (.node 19555313723 ⟨2,4,false,p186,b186⟩ .empty .empty))) (.node 32162933510 ⟨2,4,false,p207,b207⟩ (.node 26759667887 ⟨2,4,false,p205,b205⟩ (.node 24958579346 ⟨2,4,false,p188,b188⟩ .empty .empty) (.node 28560756428 ⟨2,4,false,p206,b206⟩ .empty .empty)) (.node 35765110592 ⟨2,4,false,p209,b209⟩ (.node 33964022051 ⟨2,4,false,p208,b208⟩ .empty .empty) (.node 37566199133 ⟨2,4,false,p210,b210⟩ .empty .empty))))
theorem b178 : SubtreeBound4 3 4 false p178 :=
  checkPartition4_sound d178 _ _ _ _ (by decide +kernel)
noncomputable def p226 : PartialMachine 4 := unpackPartial4 1115644013
noncomputable def d226 : SubtreeDB4 := (.node 1164653225 ⟨2,4,false,p267,b267⟩ (.node 1144232720 ⟨2,4,false,p263,b263⟩ (.node 1131980417 ⟨2,4,false,p245,b245⟩ (.node 1127896316 ⟨2,4,false,p244,b244⟩ (.node 1123812215 ⟨2,4,false,p227,b227⟩ .empty .empty) .empty) (.node 1136064518 ⟨2,4,false,p246,b246⟩ .empty .empty)) (.node 1152400922 ⟨2,4,false,p265,b265⟩ (.node 1148316821 ⟨2,4,false,p264,b264⟩ .empty .empty) (.node 1156485023 ⟨2,4,false,p266,b266⟩ .empty .empty))) (.node 1185073730 ⟨2,4,false,p319,b319⟩ (.node 1172821427 ⟨2,4,false,p301,b301⟩ (.node 1168737326 ⟨2,4,false,p284,b284⟩ .empty .empty) (.node 1176905528 ⟨2,4,false,p302,b302⟩ .empty .empty)) (.node 1193241932 ⟨2,4,false,p321,b321⟩ (.node 1189157831 ⟨2,4,false,p320,b320⟩ .empty .empty) (.node 1197326033 ⟨2,4,false,p322,b322⟩ .empty .empty))))
theorem b226 : SubtreeBound4 3 4 false p226 :=
  checkPartition4_sound d226 _ _ _ _ (by decide +kernel)
noncomputable def p347 : PartialMachine 4 := unpackPartial4 8880425
noncomputable def d347 : SubtreeDB4 := (.node 8880677 ⟨2,3,false,p388,b388⟩ (.node 8880572 ⟨2,3,false,p368,b368⟩ (.node 8880509 ⟨2,3,false,p350,b350⟩ (.node 8880488 ⟨2,3,false,p349,b349⟩ (.node 8880467 ⟨2,3,false,p348,b348⟩ .empty .empty) .empty) (.node 8880530 ⟨2,4,false,p351,b351⟩ .empty .empty)) (.node 8880614 ⟨2,3,false,p370,b370⟩ (.node 8880593 ⟨2,3,false,p369,b369⟩ .empty .empty) (.node 8880635 ⟨2,4,false,p371,b371⟩ .empty .empty))) (.node 8880782 ⟨2,3,false,p408,b408⟩ (.node 8880719 ⟨2,3,false,p390,b390⟩ (.node 8880698 ⟨2,3,false,p389,b389⟩ .empty .empty) (.node 8880740 ⟨2,4,false,p391,b391⟩ .empty .empty)) (.node 8880824 ⟨2,3,false,p410,b410⟩ (.node 8880803 ⟨2,3,false,p409,b409⟩ .empty .empty) (.node 8880845 ⟨2,4,false,p411,b411⟩ .empty .empty))))
theorem b347 : SubtreeBound4 3 3 false p347 :=
  checkPartition4_sound d347 _ _ _ _ (by decide +kernel)
noncomputable def p430 : PartialMachine 4 := unpackPartial4 21132728
noncomputable def d430 : SubtreeDB4 := (.node 21634195220 ⟨2,4,false,p471,b471⟩ (.node 12628752515 ⟨2,4,false,p451,b451⟩ (.node 7225486892 ⟨2,4,false,p433,b433⟩ (.node 5424398351 ⟨2,4,false,p432,b432⟩ (.node 3623309810 ⟨2,4,false,p431,b431⟩ .empty .empty) .empty) (.node 9026575433 ⟨2,4,false,p434,b434⟩ .empty .empty)) (.node 16230929597 ⟨2,4,false,p453,b453⟩ (.node 14429841056 ⟨2,4,false,p452,b452⟩ .empty .empty) (.node 18032018138 ⟨2,4,false,p454,b454⟩ .empty .empty))) (.node 30639637925 ⟨2,4,false,p491,b491⟩ (.node 25236372302 ⟨2,4,false,p473,b473⟩ (.node 23435283761 ⟨2,4,false,p472,b472⟩ .empty .empty) (.node 27037460843 ⟨2,4,false,p474,b474⟩ .empty .empty)) (.node 34241815007 ⟨2,4,false,p493,b493⟩ (.node 32440726466 ⟨2,4,false,p492,b492⟩ .empty .empty) (.node 36042903548 ⟨2,4,false,p494,b494⟩ .empty .empty))))
theorem b430 : SubtreeBound4 3 4 false p430 :=
  checkPartition4_sound d430 _ _ _ _ (by decide +kernel)
noncomputable def p514 : PartialMachine 4 := unpackPartial4 41553233
noncomputable def d514 : SubtreeDB4 := (.node 1070746685 ⟨2,4,false,p555,b555⟩ (.node 641916080 ⟨2,4,false,p551,b551⟩ (.node 384617717 ⟨2,4,false,p533,b533⟩ (.node 298851596 ⟨2,4,false,p516,b516⟩ (.node 213085475 ⟨2,4,false,p515,b515⟩ .empty .empty) .empty) (.node 470383838 ⟨2,4,false,p534,b534⟩ .empty .empty)) (.node 813448322 ⟨2,4,false,p553,b553⟩ (.node 727682201 ⟨2,4,false,p552,b552⟩ .empty .empty) (.node 899214443 ⟨2,4,false,p554,b554⟩ .empty .empty))) (.node 1499577290 ⟨2,4,false,p575,b575⟩ (.node 1242278927 ⟨2,4,false,p557,b557⟩ (.node 1156512806 ⟨2,4,false,p556,b556⟩ .empty .empty) (.node 1328045048 ⟨2,4,false,p558,b558⟩ .empty .empty)) (.node 1671109532 ⟨2,4,false,p593,b593⟩ (.node 1585343411 ⟨2,4,false,p576,b576⟩ .empty .empty) (.node 1756875653 ⟨2,4,false,p594,b594⟩ .empty .empty))))
theorem b514 : SubtreeBound4 3 4 false p514 :=
  checkPartition4_sound d514 _ _ _ _ (by decide +kernel)
noncomputable def p595 : PartialMachine 4 := unpackPartial4 49721435
noncomputable def d595 : SubtreeDB4 := (.node 49721687 ⟨2,3,false,p636,b636⟩ (.node 49721582 ⟨2,3,false,p616,b616⟩ (.node 49721519 ⟨2,3,false,p598,b598⟩ (.node 49721498 ⟨2,3,false,p597,b597⟩ (.node 49721477 ⟨2,3,false,p596,b596⟩ .empty .empty) .empty) (.node 49721540 ⟨2,4,false,p599,b599⟩ .empty .empty)) (.node 49721624 ⟨2,3,false,p618,b618⟩ (.node 49721603 ⟨2,3,false,p617,b617⟩ .empty .empty) (.node 49721645 ⟨2,4,false,p619,b619⟩ .empty .empty))) (.node 49721792 ⟨2,3,false,p656,b656⟩ (.node 49721729 ⟨2,3,false,p638,b638⟩ (.node 49721708 ⟨2,3,false,p637,b637⟩ .empty .empty) (.node 49721750 ⟨2,4,false,p639,b639⟩ .empty .empty)) (.node 49721834 ⟨2,3,false,p658,b658⟩ (.node 49721813 ⟨2,3,false,p657,b657⟩ .empty .empty) (.node 49721855 ⟨2,4,false,p659,b659⟩ .empty .empty))))
theorem b595 : SubtreeBound4 3 3 false p595 :=
  checkPartition4_sound d595 _ _ _ _ (by decide +kernel)
noncomputable def p678 : PartialMachine 4 := unpackPartial4 61973738
noncomputable def d678 : SubtreeDB4 := (.node 21675036230 ⟨2,4,false,p751,b751⟩ (.node 12669593525 ⟨2,4,false,p699,b699⟩ (.node 7266327902 ⟨2,4,false,p681,b681⟩ (.node 5465239361 ⟨2,4,false,p680,b680⟩ (.node 3664150820 ⟨2,4,false,p679,b679⟩ .empty .empty) .empty) (.node 9067416443 ⟨2,4,false,p682,b682⟩ .empty .empty)) (.node 16271770607 ⟨2,4,false,p717,b717⟩ (.node 14470682066 ⟨2,4,false,p716,b716⟩ .empty .empty) (.node 18072859148 ⟨2,4,false,p734,b734⟩ .empty .empty))) (.node 30680478935 ⟨2,4,false,p771,b771⟩ (.node 25277213312 ⟨2,4,false,p753,b753⟩ (.node 23476124771 ⟨2,4,false,p752,b752⟩ .empty .empty) (.node 27078301853 ⟨2,4,false,p754,b754⟩ .empty .empty)) (.node 34282656017 ⟨2,4,false,p789,b789⟩ (.node 32481567476 ⟨2,4,false,p788,b788⟩ .empty .empty) (.node 36083744558 ⟨2,4,false,p790,b790⟩ .empty .empty))))
theorem b678 : SubtreeBound4 3 4 false p678 :=
  checkPartition4_sound d678 _ _ _ _ (by decide +kernel)
noncomputable def p810 : PartialMachine 4 := unpackPartial4 82394243
noncomputable def d810 : SubtreeDB4 := (.node 1111587695 ⟨2,4,false,p883,b883⟩ (.node 682757090 ⟨2,4,false,p863,b863⟩ (.node 425458727 ⟨2,4,false,p845,b845⟩ (.node 339692606 ⟨2,4,false,p828,b828⟩ (.node 253926485 ⟨2,4,false,p811,b811⟩ .empty .empty) .empty) (.node 511224848 ⟨2,4,false,p846,b846⟩ .empty .empty)) (.node 854289332 ⟨2,4,false,p865,b865⟩ (.node 768523211 ⟨2,4,false,p864,b864⟩ .empty .empty) (.node 940055453 ⟨2,4,false,p882,b882⟩ .empty .empty))) (.node 1540418300 ⟨2,4,false,p951,b951⟩ (.node 1283119937 ⟨2,4,false,p917,b917⟩ (.node 1197353816 ⟨2,4,false,p900,b900⟩ .empty .empty) (.node 1368886058 ⟨2,4,false,p934,b934⟩ .empty .empty)) (.node 1711950542 ⟨2,4,false,p969,b969⟩ (.node 1626184421 ⟨2,4,false,p952,b952⟩ .empty .empty) (.node 1797716663 ⟨2,4,false,p986,b986⟩ .empty .empty))))
theorem b810 : SubtreeBound4 3 4 false p810 :=
  checkPartition4_sound d810 _ _ _ _ (by decide +kernel)
noncomputable def p989 : PartialMachine 4 := unpackPartial4 172262987
noncomputable def d989 : SubtreeDB4 := (.node 221272199 ⟨2,4,false,p1078,b1078⟩ (.node 200851694 ⟨2,4,false,p1026,b1026⟩ (.node 188599391 ⟨2,4,false,p1008,b1008⟩ (.node 184515290 ⟨2,4,false,p1007,b1007⟩ (.node 180431189 ⟨2,4,false,p990,b990⟩ .empty .empty) .empty) (.node 192683492 ⟨2,4,false,p1009,b1009⟩ .empty .empty)) (.node 209019896 ⟨2,4,false,p1044,b1044⟩ (.node 204935795 ⟨2,4,false,p1027,b1027⟩ .empty .empty) (.node 213103997 ⟨2,4,false,p1061,b1061⟩ .empty .empty))) (.node 241692704 ⟨2,4,false,p1114,b1114⟩ (.node 229440401 ⟨2,4,false,p1096,b1096⟩ (.node 225356300 ⟨2,4,false,p1095,b1095⟩ .empty .empty) (.node 233524502 ⟨2,4,false,p1097,b1097⟩ .empty .empty)) (.node 249860906 ⟨2,4,false,p1148,b1148⟩ (.node 245776805 ⟨2,4,false,p1131,b1131⟩ .empty .empty) (.node 253945007 ⟨2,4,false,p1165,b1165⟩ .empty .empty))))
theorem b989 : SubtreeBound4 3 4 false p989 :=
  checkPartition4_sound d989 _ _ _ _ (by decide +kernel)
noncomputable def p1185 : PartialMachine 4 := unpackPartial4 601093592
noncomputable def d1185 : SubtreeDB4 := (.node 601093844 ⟨2,4,false,p1194,b1194⟩ (.node 601093739 ⟨2,4,false,p1190,b1190⟩ (.node 601093676 ⟨2,4,false,p1188,b1188⟩ (.node 601093655 ⟨2,4,false,p1187,b1187⟩ (.node 601093634 ⟨2,4,false,p1186,b1186⟩ .empty .empty) .empty) (.node 601093697 ⟨2,4,false,p1189,b1189⟩ .empty .empty)) (.node 601093781 ⟨2,4,false,p1192,b1192⟩ (.node 601093760 ⟨2,4,false,p1191,b1191⟩ .empty .empty) (.node 601093802 ⟨2,4,false,p1193,b1193⟩ .empty .empty))) (.node 601093949 ⟨2,4,false,p1214,b1214⟩ (.node 601093886 ⟨2,4,false,p1212,b1212⟩ (.node 601093865 ⟨2,4,false,p1195,b1195⟩ .empty .empty) (.node 601093907 ⟨2,4,false,p1213,b1213⟩ .empty .empty)) (.node 601093991 ⟨2,4,false,p1232,b1232⟩ (.node 601093970 ⟨2,4,false,p1215,b1215⟩ .empty .empty) (.node 601094012 ⟨2,4,false,p1233,b1233⟩ .empty .empty))))
theorem b1185 : SubtreeBound4 3 4 false p1185 :=
  checkPartition4_sound d1185 _ _ _ _ (by decide +kernel)
noncomputable def p1235 : PartialMachine 4 := unpackPartial4 772625834
noncomputable def d1235 : SubtreeDB4 := (.node 821635046 ⟨2,4,false,p1244,b1244⟩ (.node 801214541 ⟨2,4,false,p1240,b1240⟩ (.node 788962238 ⟨2,4,false,p1238,b1238⟩ (.node 784878137 ⟨2,4,false,p1237,b1237⟩ (.node 780794036 ⟨2,4,false,p1236,b1236⟩ .empty .empty) .empty) (.node 793046339 ⟨2,4,false,p1239,b1239⟩ .empty .empty)) (.node 809382743 ⟨2,4,false,p1242,b1242⟩ (.node 805298642 ⟨2,4,false,p1241,b1241⟩ .empty .empty) (.node 813466844 ⟨2,4,false,p1243,b1243⟩ .empty .empty))) (.node 842055551 ⟨2,4,false,p1248,b1248⟩ (.node 829803248 ⟨2,4,false,p1246,b1246⟩ (.node 825719147 ⟨2,4,false,p1245,b1245⟩ .empty .empty) (.node 833887349 ⟨2,4,false,p1247,b1247⟩ .empty .empty)) (.node 850223753 ⟨2,4,false,p1266,b1266⟩ (.node 846139652 ⟨2,4,false,p1249,b1249⟩ .empty .empty) (.node 854307854 ⟨2,4,false,p1267,b1267⟩ .empty .empty))))
theorem b1235 : SubtreeBound4 3 4 false p1235 :=
  checkPartition4_sound d1235 _ _ _ _ (by decide +kernel)
noncomputable def p1284 : PartialMachine 4 := unpackPartial4 858391955
noncomputable def d1284 : SubtreeDB4 := (.node 22471454447 ⟨2,4,false,p1293,b1293⟩ (.node 13466011742 ⟨2,4,false,p1289,b1289⟩ (.node 8062746119 ⟨2,4,false,p1287,b1287⟩ (.node 6261657578 ⟨2,4,false,p1286,b1286⟩ (.node 4460569037 ⟨2,4,false,p1285,b1285⟩ .empty .empty) .empty) (.node 9863834660 ⟨2,4,false,p1288,b1288⟩ .empty .empty)) (.node 17068188824 ⟨2,4,false,p1291,b1291⟩ (.node 15267100283 ⟨2,4,false,p1290,b1290⟩ .empty .empty) (.node 18869277365 ⟨2,4,false,p1292,b1292⟩ .empty .empty))) (.node 31476897152 ⟨2,4,false,p1313,b1313⟩ (.node 26073631529 ⟨2,4,false,p1311,b1311⟩ (.node 24272542988 ⟨2,4,false,p1294,b1294⟩ .empty .empty) (.node 27874720070 ⟨2,4,false,p1312,b1312⟩ .empty .empty)) (.node 35079074234 ⟨2,4,false,p1315,b1315⟩ (.node 33277985693 ⟨2,4,false,p1314,b1314⟩ .empty .empty) (.node 36880162775 ⟨2,4,false,p1316,b1316⟩ .empty .empty))))
theorem b1284 : SubtreeBound4 3 4 false p1284 :=
  checkPartition4_sound d1284 _ _ _ _ (by decide +kernel)
noncomputable def p1318 : PartialMachine 4 := unpackPartial4 1115690318
noncomputable def d1318 : SubtreeDB4 := (.node 1164699530 ⟨2,4,false,p1391,b1391⟩ (.node 1144279025 ⟨2,4,false,p1355,b1355⟩ (.node 1132026722 ⟨2,4,false,p1337,b1337⟩ (.node 1127942621 ⟨2,4,false,p1336,b1336⟩ (.node 1123858520 ⟨2,4,false,p1319,b1319⟩ .empty .empty) .empty) (.node 1136110823 ⟨2,4,false,p1338,b1338⟩ .empty .empty)) (.node 1152447227 ⟨2,4,false,p1373,b1373⟩ (.node 1148363126 ⟨2,4,false,p1372,b1372⟩ .empty .empty) (.node 1156531328 ⟨2,4,false,p1374,b1374⟩ .empty .empty))) (.node 1185120035 ⟨2,4,false,p1427,b1427⟩ (.node 1172867732 ⟨2,4,false,p1409,b1409⟩ (.node 1168783631 ⟨2,4,false,p1408,b1408⟩ .empty .empty) (.node 1176951833 ⟨2,4,false,p1410,b1410⟩ .empty .empty)) (.node 1193288237 ⟨2,4,false,p1461,b1461⟩ (.node 1189204136 ⟨2,4,false,p1444,b1444⟩ .empty .empty) (.node 1197372338 ⟨2,4,false,p1478,b1478⟩ .empty .empty))))
theorem b1318 : SubtreeBound4 3 4 false p1318 :=
  checkPartition4_sound d1318 _ _ _ _ (by decide +kernel)
noncomputable def p1497 : PartialMachine 4 := unpackPartial4 1458754802
noncomputable def d1497 : SubtreeDB4 := (.node 1458755054 ⟨2,4,false,p1554,b1554⟩ (.node 1458754949 ⟨2,4,false,p1534,b1534⟩ (.node 1458754886 ⟨2,4,false,p1500,b1500⟩ (.node 1458754865 ⟨2,4,false,p1499,b1499⟩ (.node 1458754844 ⟨2,4,false,p1498,b1498⟩ .empty .empty) .empty) (.node 1458754907 ⟨2,4,false,p1517,b1517⟩ .empty .empty)) (.node 1458754991 ⟨2,4,false,p1536,b1536⟩ (.node 1458754970 ⟨2,4,false,p1535,b1535⟩ .empty .empty) (.node 1458755012 ⟨2,4,false,p1553,b1553⟩ .empty .empty))) (.node 1458755159 ⟨2,4,false,p1590,b1590⟩ (.node 1458755096 ⟨2,4,false,p1556,b1556⟩ (.node 1458755075 ⟨2,4,false,p1555,b1555⟩ .empty .empty) (.node 1458755117 ⟨2,4,false,p1573,b1573⟩ .empty .empty)) (.node 1458755201 ⟨2,4,false,p1608,b1608⟩ (.node 1458755180 ⟨2,4,false,p1591,b1591⟩ .empty .empty) (.node 1458755222 ⟨2,4,false,p1625,b1625⟩ .empty .empty))))
theorem b1497 : SubtreeBound4 3 4 false p1497 :=
  checkPartition4_sound d1497 _ _ _ _ (by decide +kernel)
noncomputable def p1626 : PartialMachine 4 := unpackPartial4 1544520923
noncomputable def d1626 : SubtreeDB4 := (.node 23157583415 ⟨2,4,false,p1699,b1699⟩ (.node 14152140710 ⟨2,4,false,p1663,b1663⟩ (.node 8748875087 ⟨2,4,false,p1645,b1645⟩ (.node 6947786546 ⟨2,4,false,p1644,b1644⟩ (.node 5146698005 ⟨2,4,false,p1627,b1627⟩ .empty .empty) .empty) (.node 10549963628 ⟨2,4,false,p1646,b1646⟩ .empty .empty)) (.node 17754317792 ⟨2,4,false,p1681,b1681⟩ (.node 15953229251 ⟨2,4,false,p1680,b1680⟩ .empty .empty) (.node 19555406333 ⟨2,4,false,p1698,b1698⟩ .empty .empty))) (.node 32163026120 ⟨2,4,false,p1719,b1719⟩ (.node 26759760497 ⟨2,4,false,p1717,b1717⟩ (.node 24958671956 ⟨2,4,false,p1700,b1700⟩ .empty .empty) (.node 28560849038 ⟨2,4,false,p1718,b1718⟩ .empty .empty)) (.node 35765203202 ⟨2,4,false,p1737,b1737⟩ (.node 33964114661 ⟨2,4,false,p1736,b1736⟩ .empty .empty) (.node 37566291743 ⟨2,4,false,p1754,b1754⟩ .empty .empty))))
theorem b1626 : SubtreeBound4 3 4 false p1626 :=
  checkPartition4_sound d1626 _ _ _ _ (by decide +kernel)
noncomputable def p1755 : PartialMachine 4 := unpackPartial4 1630287044
noncomputable def d1755 : SubtreeDB4 := (.node 1679296256 ⟨2,4,false,p1812,b1812⟩ (.node 1658875751 ⟨2,4,false,p1792,b1792⟩ (.node 1646623448 ⟨2,4,false,p1774,b1774⟩ (.node 1642539347 ⟨2,4,false,p1773,b1773⟩ (.node 1638455246 ⟨2,4,false,p1756,b1756⟩ .empty .empty) .empty) (.node 1650707549 ⟨2,4,false,p1775,b1775⟩ .empty .empty)) (.node 1667043953 ⟨2,4,false,p1794,b1794⟩ (.node 1662959852 ⟨2,4,false,p1793,b1793⟩ .empty .empty) (.node 1671128054 ⟨2,4,false,p1811,b1811⟩ .empty .empty))) (.node 1699716761 ⟨2,4,false,p1848,b1848⟩ (.node 1687464458 ⟨2,4,false,p1830,b1830⟩ (.node 1683380357 ⟨2,4,false,p1829,b1829⟩ .empty .empty) (.node 1691548559 ⟨2,4,false,p1831,b1831⟩ .empty .empty)) (.node 1707884963 ⟨2,4,false,p1866,b1866⟩ (.node 1703800862 ⟨2,4,false,p1849,b1849⟩ .empty .empty) (.node 1711969064 ⟨2,4,false,p1883,b1883⟩ .empty .empty))))
theorem b1755 : SubtreeBound4 3 4 false p1755 :=
  checkPartition4_sound d1755 _ _ _ _ (by decide +kernel)
noncomputable def p1900 : PartialMachine 4 := unpackPartial4 1716053165
noncomputable def d1900 : SubtreeDB4 := (.node 23329115657 ⟨2,4,false,p1957,b1957⟩ (.node 14323672952 ⟨2,4,false,p1937,b1937⟩ (.node 8920407329 ⟨2,4,false,p1919,b1919⟩ (.node 7119318788 ⟨2,4,false,p1918,b1918⟩ (.node 5318230247 ⟨2,4,false,p1901,b1901⟩ .empty .empty) .empty) (.node 10721495870 ⟨2,4,false,p1936,b1936⟩ .empty .empty)) (.node 17925850034 ⟨2,4,false,p1939,b1939⟩ (.node 16124761493 ⟨2,4,false,p1938,b1938⟩ .empty .empty) (.node 19726938575 ⟨2,4,false,p1956,b1956⟩ .empty .empty))) (.node 32334558362 ⟨2,4,false,p1993,b1993⟩ (.node 26931292739 ⟨2,4,false,p1975,b1975⟩ (.node 25130204198 ⟨2,4,false,p1974,b1974⟩ .empty .empty) (.node 28732381280 ⟨2,4,false,p1992,b1992⟩ .empty .empty)) (.node 35936735444 ⟨2,4,false,p1995,b1995⟩ (.node 34135646903 ⟨2,4,false,p1994,b1994⟩ .empty .empty) (.node 37737823985 ⟨2,4,false,p2012,b2012⟩ .empty .empty))))
theorem b1900 : SubtreeBound4 3 4 false p1900 :=
  checkPartition4_sound d1900 _ _ _ _ (by decide +kernel)
noncomputable def p2017 : PartialMachine 4 := unpackPartial4 172309292
noncomputable def d2017 : SubtreeDB4 := (.node 172309544 ⟨2,4,false,p2026,b2026⟩ (.node 172309439 ⟨2,4,false,p2022,b2022⟩ (.node 172309376 ⟨2,4,false,p2020,b2020⟩ (.node 172309355 ⟨2,4,false,p2019,b2019⟩ (.node 172309334 ⟨2,4,false,p2018,b2018⟩ .empty .empty) .empty) (.node 172309397 ⟨2,4,false,p2021,b2021⟩ .empty .empty)) (.node 172309481 ⟨2,4,false,p2024,b2024⟩ (.node 172309460 ⟨2,4,false,p2023,b2023⟩ .empty .empty) (.node 172309502 ⟨2,4,false,p2025,b2025⟩ .empty .empty))) (.node 172309649 ⟨2,4,false,p2062,b2062⟩ (.node 172309586 ⟨2,4,false,p2044,b2044⟩ (.node 172309565 ⟨2,4,false,p2027,b2027⟩ .empty .empty) (.node 172309607 ⟨2,4,false,p2045,b2045⟩ .empty .empty)) (.node 172309691 ⟨2,4,false,p2064,b2064⟩ (.node 172309670 ⟨2,4,false,p2063,b2063⟩ .empty .empty) (.node 172309712 ⟨2,4,false,p2065,b2065⟩ .empty .empty))))
theorem b2017 : SubtreeBound4 3 4 false p2017 :=
  checkPartition4_sound d2017 _ _ _ _ (by decide +kernel)
noncomputable def p2067 : PartialMachine 4 := unpackPartial4 343841534
noncomputable def d2067 : SubtreeDB4 := (.node 392850746 ⟨2,4,false,p2076,b2076⟩ (.node 372430241 ⟨2,4,false,p2072,b2072⟩ (.node 360177938 ⟨2,4,false,p2070,b2070⟩ (.node 356093837 ⟨2,4,false,p2069,b2069⟩ (.node 352009736 ⟨2,4,false,p2068,b2068⟩ .empty .empty) .empty) (.node 364262039 ⟨2,4,false,p2071,b2071⟩ .empty .empty)) (.node 380598443 ⟨2,4,false,p2074,b2074⟩ (.node 376514342 ⟨2,4,false,p2073,b2073⟩ .empty .empty) (.node 384682544 ⟨2,4,false,p2075,b2075⟩ .empty .empty))) (.node 413271251 ⟨2,4,false,p2096,b2096⟩ (.node 401018948 ⟨2,4,false,p2094,b2094⟩ (.node 396934847 ⟨2,4,false,p2077,b2077⟩ .empty .empty) (.node 405103049 ⟨2,4,false,p2095,b2095⟩ .empty .empty)) (.node 421439453 ⟨2,4,false,p2098,b2098⟩ (.node 417355352 ⟨2,4,false,p2097,b2097⟩ .empty .empty) (.node 425523554 ⟨2,4,false,p2099,b2099⟩ .empty .empty))))
theorem b2067 : SubtreeBound4 3 4 false p2067 :=
  checkPartition4_sound d2067 _ _ _ _ (by decide +kernel)
noncomputable def p2100 : PartialMachine 4 := unpackPartial4 429607655
noncomputable def d2100 : SubtreeDB4 := (.node 22042670147 ⟨2,4,false,p2109,b2109⟩ (.node 13037227442 ⟨2,4,false,p2105,b2105⟩ (.node 7633961819 ⟨2,4,false,p2103,b2103⟩ (.node 5832873278 ⟨2,4,false,p2102,b2102⟩ (.node 4031784737 ⟨2,4,false,p2101,b2101⟩ .empty .empty) .empty) (.node 9435050360 ⟨2,4,false,p2104,b2104⟩ .empty .empty)) (.node 16639404524 ⟨2,4,false,p2107,b2107⟩ (.node 14838315983 ⟨2,4,false,p2106,b2106⟩ .empty .empty) (.node 18440493065 ⟨2,4,false,p2108,b2108⟩ .empty .empty))) (.node 31048112852 ⟨2,4,false,p2129,b2129⟩ (.node 25644847229 ⟨2,4,false,p2127,b2127⟩ (.node 23843758688 ⟨2,4,false,p2110,b2110⟩ .empty .empty) (.node 27445935770 ⟨2,4,false,p2128,b2128⟩ .empty .empty)) (.node 34650289934 ⟨2,4,false,p2131,b2131⟩ (.node 32849201393 ⟨2,4,false,p2130,b2130⟩ .empty .empty) (.node 36451378475 ⟨2,4,false,p2132,b2132⟩ .empty .empty))))
theorem b2100 : SubtreeBound4 3 4 false p2100 :=
  checkPartition4_sound d2100 _ _ _ _ (by decide +kernel)
noncomputable def p2137 : PartialMachine 4 := unpackPartial4 1029970502
noncomputable def d2137 : SubtreeDB4 := (.node 1029970754 ⟨2,4,false,p2194,b2194⟩ (.node 1029970649 ⟨2,4,false,p2158,b2158⟩ (.node 1029970586 ⟨2,4,false,p2156,b2156⟩ (.node 1029970565 ⟨2,4,false,p2155,b2155⟩ (.node 1029970544 ⟨2,4,false,p2138,b2138⟩ .empty .empty) .empty) (.node 1029970607 ⟨2,4,false,p2157,b2157⟩ .empty .empty)) (.node 1029970691 ⟨2,4,false,p2160,b2160⟩ (.node 1029970670 ⟨2,4,false,p2159,b2159⟩ .empty .empty) (.node 1029970712 ⟨2,4,false,p2177,b2177⟩ .empty .empty))) (.node 1029970859 ⟨2,4,false,p2246,b2246⟩ (.node 1029970796 ⟨2,4,false,p2228,b2228⟩ (.node 1029970775 ⟨2,4,false,p2211,b2211⟩ .empty .empty) (.node 1029970817 ⟨2,4,false,p2229,b2229⟩ .empty .empty)) (.node 1029970901 ⟨2,4,false,p2248,b2248⟩ (.node 1029970880 ⟨2,4,false,p2247,b2247⟩ .empty .empty) (.node 1029970922 ⟨2,4,false,p2265,b2265⟩ .empty .empty))))
theorem b2137 : SubtreeBound4 3 4 false p2137 :=
  checkPartition4_sound d2137 _ _ _ _ (by decide +kernel)
noncomputable def p2282 : PartialMachine 4 := unpackPartial4 1115736623
noncomputable def d2282 : SubtreeDB4 := (.node 22728799115 ⟨2,4,false,p2355,b2355⟩ (.node 13723356410 ⟨2,4,false,p2335,b2335⟩ (.node 8320090787 ⟨2,4,false,p2301,b2301⟩ (.node 6519002246 ⟨2,4,false,p2300,b2300⟩ (.node 4717913705 ⟨2,4,false,p2283,b2283⟩ .empty .empty) .empty) (.node 10121179328 ⟨2,4,false,p2318,b2318⟩ .empty .empty)) (.node 17325533492 ⟨2,4,false,p2337,b2337⟩ (.node 15524444951 ⟨2,4,false,p2336,b2336⟩ .empty .empty) (.node 19126622033 ⟨2,4,false,p2338,b2338⟩ .empty .empty))) (.node 31734241820 ⟨2,4,false,p2407,b2407⟩ (.node 26330976197 ⟨2,4,false,p2373,b2373⟩ (.node 24529887656 ⟨2,4,false,p2372,b2372⟩ .empty .empty) (.node 28132064738 ⟨2,4,false,p2390,b2390⟩ .empty .empty)) (.node 35336418902 ⟨2,4,false,p2409,b2409⟩ (.node 33535330361 ⟨2,4,false,p2408,b2408⟩ .empty .empty) (.node 37137507443 ⟨2,4,false,p2410,b2410⟩ .empty .empty))))
theorem b2282 : SubtreeBound4 3 4 false p2282 :=
  checkPartition4_sound d2282 _ _ _ _ (by decide +kernel)
noncomputable def p2411 : PartialMachine 4 := unpackPartial4 1201502744
noncomputable def d2411 : SubtreeDB4 := (.node 1250511956 ⟨2,4,false,p2468,b2468⟩ (.node 1230091451 ⟨2,4,false,p2432,b2432⟩ (.node 1217839148 ⟨2,4,false,p2430,b2430⟩ (.node 1213755047 ⟨2,4,false,p2429,b2429⟩ (.node 1209670946 ⟨2,4,false,p2412,b2412⟩ .empty .empty) .empty) (.node 1221923249 ⟨2,4,false,p2431,b2431⟩ .empty .empty)) (.node 1238259653 ⟨2,4,false,p2450,b2450⟩ (.node 1234175552 ⟨2,4,false,p2449,b2449⟩ .empty .empty) (.node 1242343754 ⟨2,4,false,p2451,b2451⟩ .empty .empty))) (.node 1270932461 ⟨2,4,false,p2504,b2504⟩ (.node 1258680158 ⟨2,4,false,p2502,b2502⟩ (.node 1254596057 ⟨2,4,false,p2485,b2485⟩ .empty .empty) (.node 1262764259 ⟨2,4,false,p2503,b2503⟩ .empty .empty)) (.node 1279100663 ⟨2,4,false,p2522,b2522⟩ (.node 1275016562 ⟨2,4,false,p2521,b2521⟩ .empty .empty) (.node 1283184764 ⟨2,4,false,p2523,b2523⟩ .empty .empty))))
theorem b2411 : SubtreeBound4 3 4 false p2411 :=
  checkPartition4_sound d2411 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part069

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part069
noncomputable def p2540 : PartialMachine 4 := unpackPartial4 1287268865
noncomputable def d2540 : SubtreeDB4 := (.node 22900331357 ⟨2,4,false,p2597,b2597⟩ (.node 13894888652 ⟨2,4,false,p2561,b2561⟩ (.node 8491623029 ⟨2,4,false,p2559,b2559⟩ (.node 6690534488 ⟨2,4,false,p2558,b2558⟩ (.node 4889445947 ⟨2,4,false,p2541,b2541⟩ .empty .empty) .empty) (.node 10292711570 ⟨2,4,false,p2560,b2560⟩ .empty .empty)) (.node 17497065734 ⟨2,4,false,p2579,b2579⟩ (.node 15695977193 ⟨2,4,false,p2578,b2578⟩ .empty .empty) (.node 19298154275 ⟨2,4,false,p2596,b2596⟩ .empty .empty))) (.node 31905774062 ⟨2,4,false,p2633,b2633⟩ (.node 26502508439 ⟨2,4,false,p2631,b2631⟩ (.node 24701419898 ⟨2,4,false,p2614,b2614⟩ .empty .empty) (.node 28303596980 ⟨2,4,false,p2632,b2632⟩ .empty .empty)) (.node 35507951144 ⟨2,4,false,p2651,b2651⟩ (.node 33706862603 ⟨2,4,false,p2650,b2650⟩ .empty .empty) (.node 37309039685 ⟨2,4,false,p2668,b2668⟩ .empty .empty))))
theorem b2540 : SubtreeBound4 3 4 false p2540 :=
  checkPartition4_sound d2540 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part069

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part069
noncomputable def p4 : PartialMachine 4 := unpackPartial4 638135
noncomputable def d4 : SubtreeDB4 := (.node 1029831587 ⟨3,4,false,p13,b13⟩ (.node 601000982 ⟨3,4,false,p9,b9⟩ (.node 343702619 ⟨3,4,false,p7,b7⟩ (.node 257936498 ⟨3,4,false,p6,b6⟩ (.node 172170377 ⟨3,4,false,p5,b5⟩ .empty .empty) .empty) (.node 429468740 ⟨3,4,false,p8,b8⟩ .empty .empty)) (.node 772533224 ⟨3,4,false,p11,b11⟩ (.node 686767103 ⟨3,4,false,p10,b10⟩ .empty .empty) (.node 858299345 ⟨3,4,false,p12,b12⟩ .empty .empty))) (.node 1458662192 ⟨3,4,false,p177,b177⟩ (.node 1201363829 ⟨3,4,false,p175,b175⟩ (.node 1115597708 ⟨3,4,false,p14,b14⟩ .empty .empty) (.node 1287129950 ⟨3,4,false,p176,b176⟩ .empty .empty)) (.node 1630194434 ⟨3,4,false,p211,b211⟩ (.node 1544428313 ⟨3,4,false,p178,b178⟩ .empty .empty) (.node 1715960555 ⟨3,4,false,p212,b212⟩ .empty .empty))))
theorem b4 : SubtreeBound4 4 4 false p4 :=
  checkPartition4_sound d4 _ _ _ _ (by decide +kernel)
noncomputable def p216 : PartialMachine 4 := unpackPartial4 684440
noncomputable def d216 : SubtreeDB4 := (.node 1029877892 ⟨3,4,false,p225,b225⟩ (.node 601047287 ⟨3,4,false,p221,b221⟩ (.node 343748924 ⟨3,4,false,p219,b219⟩ (.node 257982803 ⟨3,4,false,p218,b218⟩ (.node 172216682 ⟨3,4,false,p217,b217⟩ .empty .empty) .empty) (.node 429515045 ⟨3,4,false,p220,b220⟩ .empty .empty)) (.node 772579529 ⟨3,4,false,p223,b223⟩ (.node 686813408 ⟨3,4,false,p222,b222⟩ .empty .empty) (.node 858345650 ⟨3,4,false,p224,b224⟩ .empty .empty))) (.node 1458708497 ⟨3,4,false,p341,b341⟩ (.node 1201410134 ⟨3,4,false,p339,b339⟩ (.node 1115644013 ⟨3,4,false,p226,b226⟩ .empty .empty) (.node 1287176255 ⟨3,4,false,p340,b340⟩ .empty .empty)) (.node 1630240739 ⟨3,4,false,p343,b343⟩ (.node 1544474618 ⟨3,4,false,p342,b342⟩ .empty .empty) (.node 1716006860 ⟨3,4,false,p344,b344⟩ .empty .empty))))
theorem b216 : SubtreeBound4 4 4 false p216 :=
  checkPartition4_sound d216 _ _ _ _ (by decide +kernel)
noncomputable def p346 : PartialMachine 4 := unpackPartial4 712223
noncomputable def d346 : SubtreeDB4 := (.node 49721435 ⟨3,3,false,p595,b595⟩ (.node 29300930 ⟨3,3,false,p511,b511⟩ (.node 17048627 ⟨3,3,false,p429,b429⟩ (.node 12964526 ⟨3,3,false,p428,b428⟩ (.node 8880425 ⟨3,3,false,p347,b347⟩ .empty .empty) .empty) (.node 21132728 ⟨3,4,false,p430,b430⟩ .empty .empty)) (.node 37469132 ⟨3,3,false,p513,b513⟩ (.node 33385031 ⟨3,3,false,p512,b512⟩ .empty .empty) (.node 41553233 ⟨3,4,false,p514,b514⟩ .empty .empty))) (.node 70141940 ⟨3,3,false,p807,b807⟩ (.node 57889637 ⟨3,3,false,p677,b677⟩ (.node 53805536 ⟨3,3,false,p676,b676⟩ .empty .empty) (.node 61973738 ⟨3,4,false,p678,b678⟩ .empty .empty)) (.node 78310142 ⟨3,3,false,p809,b809⟩ (.node 74226041 ⟨3,3,false,p808,b808⟩ .empty .empty) (.node 82394243 ⟨3,4,false,p810,b810⟩ .empty .empty))))
theorem b346 : SubtreeBound4 4 3 false p346 :=
  checkPartition4_sound d346 _ _ _ _ (by decide +kernel)
noncomputable def p988 : PartialMachine 4 := unpackPartial4 730745
noncomputable def d988 : SubtreeDB4 := (.node 1029924197 ⟨3,4,false,p1317,b1317⟩ (.node 601093592 ⟨3,4,false,p1185,b1185⟩ (.node 343795229 ⟨3,4,false,p1183,b1183⟩ (.node 258029108 ⟨3,4,false,p1182,b1182⟩ (.node 172262987 ⟨3,4,false,p989,b989⟩ .empty .empty) .empty) (.node 429561350 ⟨3,4,false,p1184,b1184⟩ .empty .empty)) (.node 772625834 ⟨3,4,false,p1235,b1235⟩ (.node 686859713 ⟨3,4,false,p1234,b1234⟩ .empty .empty) (.node 858391955 ⟨3,4,false,p1284,b1284⟩ .empty .empty))) (.node 1458754802 ⟨3,4,false,p1497,b1497⟩ (.node 1201456439 ⟨3,4,false,p1495,b1495⟩ (.node 1115690318 ⟨3,4,false,p1318,b1318⟩ .empty .empty) (.node 1287222560 ⟨3,4,false,p1496,b1496⟩ .empty .empty)) (.node 1630287044 ⟨3,4,false,p1755,b1755⟩ (.node 1544520923 ⟨3,4,false,p1626,b1626⟩ .empty .empty) (.node 1716053165 ⟨3,4,false,p1900,b1900⟩ .empty .empty))))
theorem b988 : SubtreeBound4 4 4 false p988 :=
  checkPartition4_sound d988 _ _ _ _ (by decide +kernel)
noncomputable def p2016 : PartialMachine 4 := unpackPartial4 777050
noncomputable def d2016 : SubtreeDB4 := (.node 1029970502 ⟨3,4,false,p2137,b2137⟩ (.node 601139897 ⟨3,4,false,p2133,b2133⟩ (.node 343841534 ⟨3,4,false,p2067,b2067⟩ (.node 258075413 ⟨3,4,false,p2066,b2066⟩ (.node 172309292 ⟨3,4,false,p2017,b2017⟩ .empty .empty) .empty) (.node 429607655 ⟨3,4,false,p2100,b2100⟩ .empty .empty)) (.node 772672139 ⟨3,4,false,p2135,b2135⟩ (.node 686906018 ⟨3,4,false,p2134,b2134⟩ .empty .empty) (.node 858438260 ⟨3,4,false,p2136,b2136⟩ .empty .empty))) (.node 1458801107 ⟨3,4,false,p2669,b2669⟩ (.node 1201502744 ⟨3,4,false,p2411,b2411⟩ (.node 1115736623 ⟨3,4,false,p2282,b2282⟩ .empty .empty) (.node 1287268865 ⟨3,4,false,p2540,b2540⟩ .empty .empty)) (.node 1630333349 ⟨3,4,false,p2671,b2671⟩ (.node 1544567228 ⟨3,4,false,p2670,b2670⟩ .empty .empty) (.node 1716099470 ⟨3,4,false,p2672,b2672⟩ .empty .empty))))
theorem b2016 : SubtreeBound4 4 4 false p2016 :=
  checkPartition4_sound d2016 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part069

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part069
noncomputable def p0 : PartialMachine 4 := unpackPartial4 591830
noncomputable def d0 : SubtreeDB4 := (.node 702962 ⟨4,3,false,p345,b345⟩ (.node 656657 ⟨4,3,false,p213,b213⟩ (.node 628874 ⟨4,3,false,p3,b3⟩ (.node 619613 ⟨4,3,false,p2,b2⟩ (.node 610352 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 638135 ⟨4,4,false,p4,b4⟩ .empty .empty)) (.node 675179 ⟨4,3,false,p215,b215⟩ (.node 665918 ⟨4,3,false,p214,b214⟩ .empty .empty) (.node 684440 ⟨4,4,false,p216,b216⟩ .empty .empty))) (.node 749267 ⟨4,3,false,p2013,b2013⟩ (.node 721484 ⟨4,3,false,p987,b987⟩ (.node 712223 ⟨4,3,false,p346,b346⟩ .empty .empty) (.node 730745 ⟨4,4,false,p988,b988⟩ .empty .empty)) (.node 767789 ⟨4,3,false,p2015,b2015⟩ (.node 758528 ⟨4,3,false,p2014,b2014⟩ .empty .empty) (.node 777050 ⟨4,4,false,p2016,b2016⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part069

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part069
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 3 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part069
