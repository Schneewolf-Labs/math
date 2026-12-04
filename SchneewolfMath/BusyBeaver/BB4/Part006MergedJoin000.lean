import SchneewolfMath.BusyBeaver.BB4.Part006MergedTree000
import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part006
noncomputable def p22 : PartialMachine 4 := unpackPartial4 1030325066
noncomputable def d22 : SubtreeDB4 := (.node 22643387558 ⟨2,4,false,p31,b31⟩ (.node 13637944853 ⟨2,4,false,p27,b27⟩ (.node 8234679230 ⟨2,4,false,p25,b25⟩ (.node 6433590689 ⟨2,4,false,p24,b24⟩ (.node 4632502148 ⟨2,4,false,p23,b23⟩ .empty .empty) .empty) (.node 10035767771 ⟨2,4,false,p26,b26⟩ .empty .empty)) (.node 17240121935 ⟨2,4,false,p29,b29⟩ (.node 15439033394 ⟨2,4,false,p28,b28⟩ .empty .empty) (.node 19041210476 ⟨2,4,false,p30,b30⟩ .empty .empty))) (.node 31648830263 ⟨2,4,false,p51,b51⟩ (.node 26245564640 ⟨2,4,false,p33,b33⟩ (.node 24444476099 ⟨2,4,false,p32,b32⟩ .empty .empty) (.node 28046653181 ⟨2,4,false,p34,b34⟩ .empty .empty)) (.node 35251007345 ⟨2,4,false,p69,b69⟩ (.node 33449918804 ⟨2,4,false,p52,b52⟩ .empty .empty) (.node 37052095886 ⟨2,4,false,p70,b70⟩ .empty .empty))))
theorem b22 : SubtreeBound4 3 4 false p22 :=
  checkPartition4_sound d22 _ _ _ _ (by decide +kernel)
noncomputable def p87 : PartialMachine 4 := unpackPartial4 1030334327
noncomputable def d87 : SubtreeDB4 := (.node 1079343539 ⟨2,4,false,p96,b96⟩ (.node 1058923034 ⟨2,4,false,p92,b92⟩ (.node 1046670731 ⟨2,4,false,p90,b90⟩ (.node 1042586630 ⟨2,4,false,p89,b89⟩ (.node 1038502529 ⟨2,4,false,p88,b88⟩ .empty .empty) .empty) (.node 1050754832 ⟨2,4,false,p91,b91⟩ .empty .empty)) (.node 1067091236 ⟨2,4,false,p94,b94⟩ (.node 1063007135 ⟨2,4,false,p93,b93⟩ .empty .empty) (.node 1071175337 ⟨2,4,false,p95,b95⟩ .empty .empty))) (.node 1099764044 ⟨2,4,false,p116,b116⟩ (.node 1087511741 ⟨2,4,false,p98,b98⟩ (.node 1083427640 ⟨2,4,false,p97,b97⟩ .empty .empty) (.node 1091595842 ⟨2,4,false,p99,b99⟩ .empty .empty)) (.node 1107932246 ⟨2,4,false,p134,b134⟩ (.node 1103848145 ⟨2,4,false,p133,b133⟩ .empty .empty) (.node 1112016347 ⟨2,4,false,p151,b151⟩ .empty .empty))))
theorem b87 : SubtreeBound4 3 4 false p87 :=
  checkPartition4_sound d87 _ _ _ _ (by decide +kernel)
noncomputable def p168 : PartialMachine 4 := unpackPartial4 1030343588
noncomputable def d168 : SubtreeDB4 := (.node 22643406080 ⟨2,4,false,p177,b177⟩ (.node 13637963375 ⟨2,4,false,p173,b173⟩ (.node 8234697752 ⟨2,4,false,p171,b171⟩ (.node 6433609211 ⟨2,4,false,p170,b170⟩ (.node 4632520670 ⟨2,4,false,p169,b169⟩ .empty .empty) .empty) (.node 10035786293 ⟨2,4,false,p172,b172⟩ .empty .empty)) (.node 17240140457 ⟨2,4,false,p175,b175⟩ (.node 15439051916 ⟨2,4,false,p174,b174⟩ .empty .empty) (.node 19041228998 ⟨2,4,false,p176,b176⟩ .empty .empty))) (.node 31648848785 ⟨2,4,false,p197,b197⟩ (.node 26245583162 ⟨2,4,false,p179,b179⟩ (.node 24444494621 ⟨2,4,false,p178,b178⟩ .empty .empty) (.node 28046671703 ⟨2,4,false,p180,b180⟩ .empty .empty)) (.node 35251025867 ⟨2,4,false,p215,b215⟩ (.node 33449937326 ⟨2,4,false,p198,b198⟩ .empty .empty) (.node 37052114408 ⟨2,4,false,p216,b216⟩ .empty .empty))))
theorem b168 : SubtreeBound4 3 4 false p168 :=
  checkPartition4_sound d168 _ _ _ _ (by decide +kernel)
noncomputable def p233 : PartialMachine 4 := unpackPartial4 1030352849
noncomputable def d233 : SubtreeDB4 := (.node 1030353101 ⟨2,4,false,p274,b274⟩ (.node 1030352996 ⟨2,4,false,p238,b238⟩ (.node 1030352933 ⟨2,4,false,p236,b236⟩ (.node 1030352912 ⟨2,4,false,p235,b235⟩ (.node 1030352891 ⟨2,4,false,p234,b234⟩ .empty .empty) .empty) (.node 1030352954 ⟨2,4,false,p237,b237⟩ .empty .empty)) (.node 1030353038 ⟨2,4,false,p240,b240⟩ (.node 1030353017 ⟨2,4,false,p239,b239⟩ .empty .empty) (.node 1030353059 ⟨2,4,false,p257,b257⟩ .empty .empty))) (.node 1030353206 ⟨2,4,false,p310,b310⟩ (.node 1030353143 ⟨2,4,false,p292,b292⟩ (.node 1030353122 ⟨2,4,false,p291,b291⟩ .empty .empty) (.node 1030353164 ⟨2,4,false,p293,b293⟩ .empty .empty)) (.node 1030353248 ⟨2,4,false,p328,b328⟩ (.node 1030353227 ⟨2,4,false,p327,b327⟩ .empty .empty) (.node 1030353269 ⟨2,4,false,p345,b345⟩ .empty .empty))))
theorem b233 : SubtreeBound4 3 4 false p233 :=
  checkPartition4_sound d233 _ _ _ _ (by decide +kernel)
noncomputable def p374 : PartialMachine 4 := unpackPartial4 23072060726
noncomputable def d374 : SubtreeDB4 := (.node 23072171858 ⟨2,4,false,p383,b383⟩ (.node 23072125553 ⟨2,4,false,p379,b379⟩ (.node 23072097770 ⟨2,4,false,p377,b377⟩ (.node 23072088509 ⟨2,4,false,p376,b376⟩ (.node 23072079248 ⟨2,4,false,p375,b375⟩ .empty .empty) .empty) (.node 23072107031 ⟨2,4,false,p378,b378⟩ .empty .empty)) (.node 23072144075 ⟨2,4,false,p381,b381⟩ (.node 23072134814 ⟨2,4,false,p380,b380⟩ .empty .empty) (.node 23072153336 ⟨2,4,false,p382,b382⟩ .empty .empty))) (.node 23072218163 ⟨2,4,false,p403,b403⟩ (.node 23072190380 ⟨2,4,false,p385,b385⟩ (.node 23072181119 ⟨2,4,false,p384,b384⟩ .empty .empty) (.node 23072199641 ⟨2,4,false,p386,b386⟩ .empty .empty)) (.node 23072236685 ⟨2,4,false,p421,b421⟩ (.node 23072227424 ⟨2,4,false,p404,b404⟩ .empty .empty) (.node 23072245946 ⟨2,4,false,p422,b422⟩ .empty .empty))))
theorem b374 : SubtreeBound4 3 4 false p374 :=
  checkPartition4_sound d374 _ _ _ _ (by decide +kernel)
noncomputable def p440 : PartialMachine 4 := unpackPartial4 26674237808
noncomputable def d440 : SubtreeDB4 := (.node 26674348940 ⟨2,4,false,p497,b497⟩ (.node 26674302635 ⟨2,4,false,p477,b477⟩ (.node 26674274852 ⟨2,4,false,p459,b459⟩ (.node 26674265591 ⟨2,4,false,p442,b442⟩ (.node 26674256330 ⟨2,4,false,p441,b441⟩ .empty .empty) .empty) (.node 26674284113 ⟨2,4,false,p460,b460⟩ .empty .empty)) (.node 26674321157 ⟨2,4,false,p495,b495⟩ (.node 26674311896 ⟨2,4,false,p478,b478⟩ .empty .empty) (.node 26674330418 ⟨2,4,false,p496,b496⟩ .empty .empty))) (.node 26674395245 ⟨2,4,false,p533,b533⟩ (.node 26674367462 ⟨2,4,false,p515,b515⟩ (.node 26674358201 ⟨2,4,false,p498,b498⟩ .empty .empty) (.node 26674376723 ⟨2,4,false,p516,b516⟩ .empty .empty)) (.node 26674413767 ⟨2,4,false,p551,b551⟩ (.node 26674404506 ⟨2,4,false,p534,b534⟩ .empty .empty) (.node 26674423028 ⟨2,4,false,p552,b552⟩ .empty .empty))))
theorem b440 : SubtreeBound4 3 4 false p440 :=
  checkPartition4_sound d440 _ _ _ _ (by decide +kernel)
noncomputable def p569 : PartialMachine 4 := unpackPartial4 28475326349
noncomputable def d569 : SubtreeDB4 := (.node 28475326601 ⟨2,4,false,p626,b626⟩ (.node 28475326496 ⟨2,4,false,p606,b606⟩ (.node 28475326433 ⟨2,4,false,p588,b588⟩ (.node 28475326412 ⟨2,4,false,p571,b571⟩ (.node 28475326391 ⟨2,4,false,p570,b570⟩ .empty .empty) .empty) (.node 28475326454 ⟨2,4,false,p605,b605⟩ .empty .empty)) (.node 28475326538 ⟨2,4,false,p608,b608⟩ (.node 28475326517 ⟨2,4,false,p607,b607⟩ .empty .empty) (.node 28475326559 ⟨2,4,false,p625,b625⟩ .empty .empty))) (.node 28475326706 ⟨2,4,false,p678,b678⟩ (.node 28475326643 ⟨2,4,false,p660,b660⟩ (.node 28475326622 ⟨2,4,false,p643,b643⟩ .empty .empty) (.node 28475326664 ⟨2,4,false,p677,b677⟩ .empty .empty)) (.node 28475326748 ⟨2,4,false,p696,b696⟩ (.node 28475326727 ⟨2,4,false,p679,b679⟩ .empty .empty) (.node 28475326769 ⟨2,4,false,p713,b713⟩ .empty .empty))))
theorem b569 : SubtreeBound4 3 4 false p569 :=
  checkPartition4_sound d569 _ _ _ _ (by decide +kernel)
noncomputable def p715 : PartialMachine 4 := unpackPartial4 33878591972
noncomputable def d715 : SubtreeDB4 := (.node 33927601184 ⟨2,4,false,p724,b724⟩ (.node 33907180679 ⟨2,4,false,p720,b720⟩ (.node 33894928376 ⟨2,4,false,p718,b718⟩ (.node 33890844275 ⟨2,4,false,p717,b717⟩ (.node 33886760174 ⟨2,4,false,p716,b716⟩ .empty .empty) .empty) (.node 33899012477 ⟨2,4,false,p719,b719⟩ .empty .empty)) (.node 33915348881 ⟨2,4,false,p722,b722⟩ (.node 33911264780 ⟨2,4,false,p721,b721⟩ .empty .empty) (.node 33919432982 ⟨2,4,false,p723,b723⟩ .empty .empty))) (.node 33948021689 ⟨2,4,false,p776,b776⟩ (.node 33935769386 ⟨2,4,false,p742,b742⟩ (.node 33931685285 ⟨2,4,false,p741,b741⟩ .empty .empty) (.node 33939853487 ⟨2,4,false,p759,b759⟩ .empty .empty)) (.node 33956189891 ⟨2,4,false,p778,b778⟩ (.node 33952105790 ⟨2,4,false,p777,b777⟩ .empty .empty) (.node 33960273992 ⟨2,4,false,p779,b779⟩ .empty .empty))))
theorem b715 : SubtreeBound4 3 4 false p715 :=
  checkPartition4_sound d715 _ _ _ _ (by decide +kernel)
noncomputable def p791 : PartialMachine 4 := unpackPartial4 1593773567
noncomputable def d791 : SubtreeDB4 := (.node 1593884699 ⟨2,4,false,p800,b800⟩ (.node 1593838394 ⟨2,4,false,p796,b796⟩ (.node 1593810611 ⟨2,4,false,p794,b794⟩ (.node 1593801350 ⟨2,4,false,p793,b793⟩ (.node 1593792089 ⟨2,4,false,p792,b792⟩ .empty .empty) .empty) (.node 1593819872 ⟨2,4,false,p795,b795⟩ .empty .empty)) (.node 1593856916 ⟨2,4,false,p798,b798⟩ (.node 1593847655 ⟨2,4,false,p797,b797⟩ .empty .empty) (.node 1593866177 ⟨2,4,false,p799,b799⟩ .empty .empty))) (.node 1593931004 ⟨2,4,false,p820,b820⟩ (.node 1593903221 ⟨2,4,false,p802,b802⟩ (.node 1593893960 ⟨2,4,false,p801,b801⟩ .empty .empty) (.node 1593912482 ⟨2,4,false,p803,b803⟩ .empty .empty)) (.node 1593949526 ⟨2,4,false,p838,b838⟩ (.node 1593940265 ⟨2,4,false,p837,b837⟩ .empty .empty) (.node 1593958787 ⟨2,4,false,p855,b855⟩ .empty .empty))))
theorem b791 : SubtreeBound4 3 4 false p791 :=
  checkPartition4_sound d791 _ _ _ _ (by decide +kernel)
noncomputable def p874 : PartialMachine 4 := unpackPartial4 1606025870
noncomputable def d874 : SubtreeDB4 := (.node 1606137002 ⟨2,4,false,p963,b963⟩ (.node 1606090697 ⟨2,4,false,p911,b911⟩ (.node 1606062914 ⟨2,4,false,p893,b893⟩ (.node 1606053653 ⟨2,4,false,p892,b892⟩ (.node 1606044392 ⟨2,4,false,p875,b875⟩ .empty .empty) .empty) (.node 1606072175 ⟨2,4,false,p894,b894⟩ .empty .empty)) (.node 1606109219 ⟨2,4,false,p945,b945⟩ (.node 1606099958 ⟨2,4,false,p928,b928⟩ .empty .empty) (.node 1606118480 ⟨2,4,false,p962,b962⟩ .empty .empty))) (.node 1606183307 ⟨2,4,false,p999,b999⟩ (.node 1606155524 ⟨2,4,false,p981,b981⟩ (.node 1606146263 ⟨2,4,false,p980,b980⟩ .empty .empty) (.node 1606164785 ⟨2,4,false,p982,b982⟩ .empty .empty)) (.node 1606201829 ⟨2,4,false,p1033,b1033⟩ (.node 1606192568 ⟨2,4,false,p1016,b1016⟩ .empty .empty) (.node 1606211090 ⟨2,4,false,p1050,b1050⟩ .empty .empty))))
theorem b874 : SubtreeBound4 3 4 false p874 :=
  checkPartition4_sound d874 _ _ _ _ (by decide +kernel)
noncomputable def p1067 : PartialMachine 4 := unpackPartial4 1614194072
noncomputable def d1067 : SubtreeDB4 := (.node 23227256564 ⟨2,4,false,p1076,b1076⟩ (.node 14221813859 ⟨2,4,false,p1072,b1072⟩ (.node 8818548236 ⟨2,4,false,p1070,b1070⟩ (.node 7017459695 ⟨2,4,false,p1069,b1069⟩ (.node 5216371154 ⟨2,4,false,p1068,b1068⟩ .empty .empty) .empty) (.node 10619636777 ⟨2,4,false,p1071,b1071⟩ .empty .empty)) (.node 17823990941 ⟨2,4,false,p1074,b1074⟩ (.node 16022902400 ⟨2,4,false,p1073,b1073⟩ .empty .empty) (.node 19625079482 ⟨2,4,false,p1075,b1075⟩ .empty .empty))) (.node 32232699269 ⟨2,4,false,p1128,b1128⟩ (.node 26829433646 ⟨2,4,false,p1094,b1094⟩ (.node 25028345105 ⟨2,4,false,p1093,b1093⟩ .empty .empty) (.node 28630522187 ⟨2,4,false,p1111,b1111⟩ .empty .empty)) (.node 35834876351 ⟨2,4,false,p1130,b1130⟩ (.node 34033787810 ⟨2,4,false,p1129,b1129⟩ .empty .empty) (.node 37635964892 ⟨2,4,false,p1131,b1131⟩ .empty .empty))))
theorem b1067 : SubtreeBound4 3 4 false p1067 :=
  checkPartition4_sound d1067 _ _ _ _ (by decide +kernel)
noncomputable def p1133 : PartialMachine 4 := unpackPartial4 1622362274
noncomputable def d1133 : SubtreeDB4 := (.node 23235424766 ⟨2,4,false,p1142,b1142⟩ (.node 14229982061 ⟨2,4,false,p1138,b1138⟩ (.node 8826716438 ⟨2,4,false,p1136,b1136⟩ (.node 7025627897 ⟨2,4,false,p1135,b1135⟩ (.node 5224539356 ⟨2,4,false,p1134,b1134⟩ .empty .empty) .empty) (.node 10627804979 ⟨2,4,false,p1137,b1137⟩ .empty .empty)) (.node 17832159143 ⟨2,4,false,p1140,b1140⟩ (.node 16031070602 ⟨2,4,false,p1139,b1139⟩ .empty .empty) (.node 19633247684 ⟨2,4,false,p1141,b1141⟩ .empty .empty))) (.node 32240867471 ⟨2,4,false,p1178,b1178⟩ (.node 26837601848 ⟨2,4,false,p1160,b1160⟩ (.node 25036513307 ⟨2,4,false,p1159,b1159⟩ .empty .empty) (.node 28638690389 ⟨2,4,false,p1161,b1161⟩ .empty .empty)) (.node 35843044553 ⟨2,4,false,p1180,b1180⟩ (.node 34041956012 ⟨2,4,false,p1179,b1179⟩ .empty .empty) (.node 37644133094 ⟨2,4,false,p1181,b1181⟩ .empty .empty))))
theorem b1133 : SubtreeBound4 3 4 false p1133 :=
  checkPartition4_sound d1133 _ _ _ _ (by decide +kernel)
noncomputable def p1192 : PartialMachine 4 := unpackPartial4 23243592968
noncomputable def d1192 : SubtreeDB4 := (.node 23243704100 ⟨2,4,false,p1201,b1201⟩ (.node 23243657795 ⟨2,4,false,p1197,b1197⟩ (.node 23243630012 ⟨2,4,false,p1195,b1195⟩ (.node 23243620751 ⟨2,4,false,p1194,b1194⟩ (.node 23243611490 ⟨2,4,false,p1193,b1193⟩ .empty .empty) .empty) (.node 23243639273 ⟨2,4,false,p1196,b1196⟩ .empty .empty)) (.node 23243676317 ⟨2,4,false,p1199,b1199⟩ (.node 23243667056 ⟨2,4,false,p1198,b1198⟩ .empty .empty) (.node 23243685578 ⟨2,4,false,p1200,b1200⟩ .empty .empty))) (.node 23243750405 ⟨2,4,false,p1221,b1221⟩ (.node 23243722622 ⟨2,4,false,p1203,b1203⟩ (.node 23243713361 ⟨2,4,false,p1202,b1202⟩ .empty .empty) (.node 23243731883 ⟨2,4,false,p1204,b1204⟩ .empty .empty)) (.node 23243768927 ⟨2,4,false,p1239,b1239⟩ (.node 23243759666 ⟨2,4,false,p1222,b1222⟩ .empty .empty) (.node 23243778188 ⟨2,4,false,p1240,b1240⟩ .empty .empty))))
theorem b1192 : SubtreeBound4 3 4 false p1192 :=
  checkPartition4_sound d1192 _ _ _ _ (by decide +kernel)
noncomputable def p1259 : PartialMachine 4 := unpackPartial4 28646858591
noncomputable def d1259 : SubtreeDB4 := (.node 28695867803 ⟨2,4,false,p1316,b1316⟩ (.node 28675447298 ⟨2,4,false,p1296,b1296⟩ (.node 28663194995 ⟨2,4,false,p1294,b1294⟩ (.node 28659110894 ⟨2,4,false,p1277,b1277⟩ (.node 28655026793 ⟨2,4,false,p1260,b1260⟩ .empty .empty) .empty) (.node 28667279096 ⟨2,4,false,p1295,b1295⟩ .empty .empty)) (.node 28683615500 ⟨2,4,false,p1314,b1314⟩ (.node 28679531399 ⟨2,4,false,p1313,b1313⟩ .empty .empty) (.node 28687699601 ⟨2,4,false,p1315,b1315⟩ .empty .empty))) (.node 28716288308 ⟨2,4,false,p1352,b1352⟩ (.node 28704036005 ⟨2,4,false,p1350,b1350⟩ (.node 28699951904 ⟨2,4,false,p1333,b1333⟩ .empty .empty) (.node 28708120106 ⟨2,4,false,p1351,b1351⟩ .empty .empty)) (.node 28724456510 ⟨2,4,false,p1370,b1370⟩ (.node 28720372409 ⟨2,4,false,p1369,b1369⟩ .empty .empty) (.node 28728540611 ⟨2,4,false,p1371,b1371⟩ .empty .empty))))
theorem b1259 : SubtreeBound4 3 4 false p1259 :=
  checkPartition4_sound d1259 _ _ _ _ (by decide +kernel)
noncomputable def p1373 : PartialMachine 4 := unpackPartial4 34050124214
noncomputable def d1373 : SubtreeDB4 := (.node 34099133426 ⟨2,4,false,p1382,b1382⟩ (.node 34078712921 ⟨2,4,false,p1378,b1378⟩ (.node 34066460618 ⟨2,4,false,p1376,b1376⟩ (.node 34062376517 ⟨2,4,false,p1375,b1375⟩ (.node 34058292416 ⟨2,4,false,p1374,b1374⟩ .empty .empty) .empty) (.node 34070544719 ⟨2,4,false,p1377,b1377⟩ .empty .empty)) (.node 34086881123 ⟨2,4,false,p1380,b1380⟩ (.node 34082797022 ⟨2,4,false,p1379,b1379⟩ .empty .empty) (.node 34090965224 ⟨2,4,false,p1381,b1381⟩ .empty .empty))) (.node 34119553931 ⟨2,4,false,p1418,b1418⟩ (.node 34107301628 ⟨2,4,false,p1400,b1400⟩ (.node 34103217527 ⟨2,4,false,p1399,b1399⟩ .empty .empty) (.node 34111385729 ⟨2,4,false,p1401,b1401⟩ .empty .empty)) (.node 34127722133 ⟨2,4,false,p1420,b1420⟩ (.node 34123638032 ⟨2,4,false,p1419,b1419⟩ .empty .empty) (.node 34131806234 ⟨2,4,false,p1421,b1421⟩ .empty .empty))))
theorem b1373 : SubtreeBound4 3 4 false p1373 :=
  checkPartition4_sound d1373 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part006

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part006
noncomputable def p9 : PartialMachine 4 := unpackPartial4 1030167629
noncomputable def d9 : SubtreeDB4 := (.node 1030278761 ⟨3,4,false,p18,b18⟩ (.node 1030232456 ⟨3,4,false,p14,b14⟩ (.node 1030204673 ⟨3,4,false,p12,b12⟩ (.node 1030195412 ⟨3,4,false,p11,b11⟩ (.node 1030186151 ⟨3,4,false,p10,b10⟩ .empty .empty) .empty) (.node 1030213934 ⟨3,4,false,p13,b13⟩ .empty .empty)) (.node 1030250978 ⟨3,4,false,p16,b16⟩ (.node 1030241717 ⟨3,4,false,p15,b15⟩ .empty .empty) (.node 1030260239 ⟨3,4,false,p17,b17⟩ .empty .empty))) (.node 1030325066 ⟨3,4,false,p22,b22⟩ (.node 1030297283 ⟨3,4,false,p20,b20⟩ (.node 1030288022 ⟨3,4,false,p19,b19⟩ .empty .empty) (.node 1030306544 ⟨3,4,false,p21,b21⟩ .empty .empty)) (.node 1030343588 ⟨3,4,false,p168,b168⟩ (.node 1030334327 ⟨3,4,false,p87,b87⟩ .empty .empty) (.node 1030352849 ⟨3,4,false,p233,b233⟩ .empty .empty))))
theorem b9 : SubtreeBound4 4 4 false p9 :=
  checkPartition4_sound d9 _ _ _ _ (by decide +kernel)
noncomputable def p365 : PartialMachine 4 := unpackPartial4 1458998234
noncomputable def d365 : SubtreeDB4 := (.node 23072060726 ⟨3,4,false,p374,b374⟩ (.node 14066618021 ⟨3,4,false,p370,b370⟩ (.node 8663352398 ⟨3,4,false,p368,b368⟩ (.node 6862263857 ⟨3,4,false,p367,b367⟩ (.node 5061175316 ⟨3,4,false,p366,b366⟩ .empty .empty) .empty) (.node 10464440939 ⟨3,4,false,p369,b369⟩ .empty .empty)) (.node 17668795103 ⟨3,4,false,p372,b372⟩ (.node 15867706562 ⟨3,4,false,p371,b371⟩ .empty .empty) (.node 19469883644 ⟨3,4,false,p373,b373⟩ .empty .empty))) (.node 32077503431 ⟨3,4,false,p714,b714⟩ (.node 26674237808 ⟨3,4,false,p440,b440⟩ (.node 24873149267 ⟨3,4,false,p439,b439⟩ .empty .empty) (.node 28475326349 ⟨3,4,false,p569,b569⟩ .empty .empty)) (.node 35679680513 ⟨3,4,false,p780,b780⟩ (.node 33878591972 ⟨3,4,false,p715,b715⟩ .empty .empty) (.node 37480769054 ⟨3,4,false,p781,b781⟩ .empty .empty))))
theorem b365 : SubtreeBound4 4 4 false p365 :=
  checkPartition4_sound d365 _ _ _ _ (by decide +kernel)
noncomputable def p782 : PartialMachine 4 := unpackPartial4 1544764355
noncomputable def d782 : SubtreeDB4 := (.node 1593773567 ⟨3,4,false,p791,b791⟩ (.node 1573353062 ⟨3,4,false,p787,b787⟩ (.node 1561100759 ⟨3,4,false,p785,b785⟩ (.node 1557016658 ⟨3,4,false,p784,b784⟩ (.node 1552932557 ⟨3,4,false,p783,b783⟩ .empty .empty) .empty) (.node 1565184860 ⟨3,4,false,p786,b786⟩ .empty .empty)) (.node 1581521264 ⟨3,4,false,p789,b789⟩ (.node 1577437163 ⟨3,4,false,p788,b788⟩ .empty .empty) (.node 1585605365 ⟨3,4,false,p790,b790⟩ .empty .empty))) (.node 1614194072 ⟨3,4,false,p1067,b1067⟩ (.node 1601941769 ⟨3,4,false,p873,b873⟩ (.node 1597857668 ⟨3,4,false,p872,b872⟩ .empty .empty) (.node 1606025870 ⟨3,4,false,p874,b874⟩ .empty .empty)) (.node 1622362274 ⟨3,4,false,p1133,b1133⟩ (.node 1618278173 ⟨3,4,false,p1132,b1132⟩ .empty .empty) (.node 1626446375 ⟨3,4,false,p1182,b1182⟩ .empty .empty))))
theorem b782 : SubtreeBound4 4 4 false p782 :=
  checkPartition4_sound d782 _ _ _ _ (by decide +kernel)
noncomputable def p1183 : PartialMachine 4 := unpackPartial4 1630530476
noncomputable def d1183 : SubtreeDB4 := (.node 23243592968 ⟨3,4,false,p1192,b1192⟩ (.node 14238150263 ⟨3,4,false,p1188,b1188⟩ (.node 8834884640 ⟨3,4,false,p1186,b1186⟩ (.node 7033796099 ⟨3,4,false,p1185,b1185⟩ (.node 5232707558 ⟨3,4,false,p1184,b1184⟩ .empty .empty) .empty) (.node 10635973181 ⟨3,4,false,p1187,b1187⟩ .empty .empty)) (.node 17840327345 ⟨3,4,false,p1190,b1190⟩ (.node 16039238804 ⟨3,4,false,p1189,b1189⟩ .empty .empty) (.node 19641415886 ⟨3,4,false,p1191,b1191⟩ .empty .empty))) (.node 32249035673 ⟨3,4,false,p1372,b1372⟩ (.node 26845770050 ⟨3,4,false,p1258,b1258⟩ (.node 25044681509 ⟨3,4,false,p1257,b1257⟩ .empty .empty) (.node 28646858591 ⟨3,4,false,p1259,b1259⟩ .empty .empty)) (.node 35851212755 ⟨3,4,false,p1422,b1422⟩ (.node 34050124214 ⟨3,4,false,p1373,b1373⟩ .empty .empty) (.node 37652301296 ⟨3,4,false,p1423,b1423⟩ .empty .empty))))
theorem b1183 : SubtreeBound4 4 4 false p1183 :=
  checkPartition4_sound d1183 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part006

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part006
noncomputable def p0 : PartialMachine 4 := unpackPartial4 974177
noncomputable def d0 : SubtreeDB4 := (.node 1030167629 ⟨4,4,false,p9,b9⟩ (.node 601337024 ⟨4,4,false,p5,b5⟩ (.node 344038661 ⟨4,4,false,p3,b3⟩ (.node 258272540 ⟨4,4,false,p2,b2⟩ (.node 172506419 ⟨4,4,false,p1,b1⟩ .empty .empty) .empty) (.node 429804782 ⟨4,4,false,p4,b4⟩ .empty .empty)) (.node 772869266 ⟨4,4,false,p7,b7⟩ (.node 687103145 ⟨4,4,false,p6,b6⟩ .empty .empty) (.node 858635387 ⟨4,4,false,p8,b8⟩ .empty .empty))) (.node 1458998234 ⟨4,4,false,p365,b365⟩ (.node 1201699871 ⟨4,4,false,p363,b363⟩ (.node 1115933750 ⟨4,4,false,p362,b362⟩ .empty .empty) (.node 1287465992 ⟨4,4,false,p364,b364⟩ .empty .empty)) (.node 1630530476 ⟨4,4,false,p1183,b1183⟩ (.node 1544764355 ⟨4,4,false,p782,b782⟩ .empty .empty) (.node 1716296597 ⟨4,4,false,p1424,b1424⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 4 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part006

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part006
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 4 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part006
