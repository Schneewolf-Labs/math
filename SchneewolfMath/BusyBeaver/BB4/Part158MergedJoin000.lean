import SchneewolfMath.BusyBeaver.BB4.Part158MergedTree000
import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part158
noncomputable def p7 : PartialMachine 4 := unpackPartial4 1043067
noncomputable def d7 : SubtreeDB4 := (.node 1030236519 ⟨2,4,false,p16,b16⟩ (.node 601405914 ⟨2,4,false,p12,b12⟩ (.node 344107551 ⟨2,4,false,p10,b10⟩ (.node 258341430 ⟨2,4,false,p9,b9⟩ (.node 172575309 ⟨2,4,false,p8,b8⟩ .empty .empty) .empty) (.node 429873672 ⟨2,4,false,p11,b11⟩ .empty .empty)) (.node 772938156 ⟨2,4,false,p14,b14⟩ (.node 687172035 ⟨2,4,false,p13,b13⟩ .empty .empty) (.node 858704277 ⟨2,4,false,p15,b15⟩ .empty .empty))) (.node 1459067124 ⟨2,4,false,p20,b20⟩ (.node 1201768761 ⟨2,4,false,p18,b18⟩ (.node 1116002640 ⟨2,4,false,p17,b17⟩ .empty .empty) (.node 1287534882 ⟨2,4,false,p19,b19⟩ .empty .empty)) (.node 1630599366 ⟨2,4,false,p38,b38⟩ (.node 1544833245 ⟨2,4,false,p37,b37⟩ .empty .empty) (.node 1716365487 ⟨2,4,false,p55,b55⟩ .empty .empty))))
theorem b7 : SubtreeBound4 3 4 false p7 :=
  checkPartition4_sound d7 _ _ _ _ (by decide +kernel)
noncomputable def p59 : PartialMachine 4 := unpackPartial4 2015472
noncomputable def d59 : SubtreeDB4 := (.node 1031208924 ⟨2,4,false,p68,b68⟩ (.node 602378319 ⟨2,4,false,p64,b64⟩ (.node 345079956 ⟨2,4,false,p62,b62⟩ (.node 259313835 ⟨2,4,false,p61,b61⟩ (.node 173547714 ⟨2,4,false,p60,b60⟩ .empty .empty) .empty) (.node 430846077 ⟨2,4,false,p63,b63⟩ .empty .empty)) (.node 773910561 ⟨2,4,false,p66,b66⟩ (.node 688144440 ⟨2,4,false,p65,b65⟩ .empty .empty) (.node 859676682 ⟨2,4,false,p67,b67⟩ .empty .empty))) (.node 1460039529 ⟨2,4,false,p88,b88⟩ (.node 1202741166 ⟨2,4,false,p70,b70⟩ (.node 1116975045 ⟨2,4,false,p69,b69⟩ .empty .empty) (.node 1288507287 ⟨2,4,false,p87,b87⟩ .empty .empty)) (.node 1631571771 ⟨2,4,false,p90,b90⟩ (.node 1545805650 ⟨2,4,false,p89,b89⟩ .empty .empty) (.node 1717337892 ⟨2,4,false,p91,b91⟩ .empty .empty))))
theorem b59 : SubtreeBound4 3 4 false p59 :=
  checkPartition4_sound d59 _ _ _ _ (by decide +kernel)
noncomputable def p95 : PartialMachine 4 := unpackPartial4 2987877
noncomputable def d95 : SubtreeDB4 := (.node 1032181329 ⟨2,4,false,p136,b136⟩ (.node 603350724 ⟨2,4,false,p100,b100⟩ (.node 346052361 ⟨2,4,false,p98,b98⟩ (.node 260286240 ⟨2,4,false,p97,b97⟩ (.node 174520119 ⟨2,4,false,p96,b96⟩ .empty .empty) .empty) (.node 431818482 ⟨2,4,false,p99,b99⟩ .empty .empty)) (.node 774882966 ⟨2,4,false,p102,b102⟩ (.node 689116845 ⟨2,4,false,p101,b101⟩ .empty .empty) (.node 860649087 ⟨2,4,false,p119,b119⟩ .empty .empty))) (.node 1461011934 ⟨2,4,false,p156,b156⟩ (.node 1203713571 ⟨2,4,false,p154,b154⟩ (.node 1117947450 ⟨2,4,false,p153,b153⟩ .empty .empty) (.node 1289479692 ⟨2,4,false,p155,b155⟩ .empty .empty)) (.node 1632544176 ⟨2,4,false,p174,b174⟩ (.node 1546778055 ⟨2,4,false,p173,b173⟩ .empty .empty) (.node 1718310297 ⟨2,4,false,p191,b191⟩ .empty .empty))))
theorem b95 : SubtreeBound4 3 4 false p95 :=
  checkPartition4_sound d95 _ _ _ _ (by decide +kernel)
noncomputable def p211 : PartialMachine 4 := unpackPartial4 3960282
noncomputable def d211 : SubtreeDB4 := (.node 1033153734 ⟨2,4,false,p252,b252⟩ (.node 604323129 ⟨2,4,false,p248,b248⟩ (.node 347024766 ⟨2,4,false,p214,b214⟩ (.node 261258645 ⟨2,4,false,p213,b213⟩ (.node 175492524 ⟨2,4,false,p212,b212⟩ .empty .empty) .empty) (.node 432790887 ⟨2,4,false,p231,b231⟩ .empty .empty)) (.node 775855371 ⟨2,4,false,p250,b250⟩ (.node 690089250 ⟨2,4,false,p249,b249⟩ .empty .empty) (.node 861621492 ⟨2,4,false,p251,b251⟩ .empty .empty))) (.node 1461984339 ⟨2,4,false,p288,b288⟩ (.node 1204685976 ⟨2,4,false,p254,b254⟩ (.node 1118919855 ⟨2,4,false,p253,b253⟩ .empty .empty) (.node 1290452097 ⟨2,4,false,p271,b271⟩ .empty .empty)) (.node 1633516581 ⟨2,4,false,p290,b290⟩ (.node 1547750460 ⟨2,4,false,p289,b289⟩ .empty .empty) (.node 1719282702 ⟨2,4,false,p291,b291⟩ .empty .empty))))
theorem b211 : SubtreeBound4 3 4 false p211 :=
  checkPartition4_sound d211 _ _ _ _ (by decide +kernel)
noncomputable def p298 : PartialMachine 4 := unpackPartial4 1043172
noncomputable def d298 : SubtreeDB4 := (.node 1030236624 ⟨2,4,false,p307,b307⟩ (.node 601406019 ⟨2,4,false,p303,b303⟩ (.node 344107656 ⟨2,4,false,p301,b301⟩ (.node 258341535 ⟨2,4,false,p300,b300⟩ (.node 172575414 ⟨2,4,false,p299,b299⟩ .empty .empty) .empty) (.node 429873777 ⟨2,4,false,p302,b302⟩ .empty .empty)) (.node 772938261 ⟨2,4,false,p305,b305⟩ (.node 687172140 ⟨2,4,false,p304,b304⟩ .empty .empty) (.node 858704382 ⟨2,4,false,p306,b306⟩ .empty .empty))) (.node 1459067229 ⟨2,4,false,p311,b311⟩ (.node 1201768866 ⟨2,4,false,p309,b309⟩ (.node 1116002745 ⟨2,4,false,p308,b308⟩ .empty .empty) (.node 1287534987 ⟨2,4,false,p310,b310⟩ .empty .empty)) (.node 1630599471 ⟨2,4,false,p313,b313⟩ (.node 1544833350 ⟨2,4,false,p312,b312⟩ .empty .empty) (.node 1716365592 ⟨2,4,false,p330,b330⟩ .empty .empty))))
theorem b298 : SubtreeBound4 3 4 false p298 :=
  checkPartition4_sound d298 _ _ _ _ (by decide +kernel)
noncomputable def p334 : PartialMachine 4 := unpackPartial4 2015577
noncomputable def d334 : SubtreeDB4 := (.node 1031209029 ⟨2,4,false,p343,b343⟩ (.node 602378424 ⟨2,4,false,p339,b339⟩ (.node 345080061 ⟨2,4,false,p337,b337⟩ (.node 259313940 ⟨2,4,false,p336,b336⟩ (.node 173547819 ⟨2,4,false,p335,b335⟩ .empty .empty) .empty) (.node 430846182 ⟨2,4,false,p338,b338⟩ .empty .empty)) (.node 773910666 ⟨2,4,false,p341,b341⟩ (.node 688144545 ⟨2,4,false,p340,b340⟩ .empty .empty) (.node 859676787 ⟨2,4,false,p342,b342⟩ .empty .empty))) (.node 1460039634 ⟨2,4,false,p363,b363⟩ (.node 1202741271 ⟨2,4,false,p345,b345⟩ (.node 1116975150 ⟨2,4,false,p344,b344⟩ .empty .empty) (.node 1288507392 ⟨2,4,false,p362,b362⟩ .empty .empty)) (.node 1631571876 ⟨2,4,false,p365,b365⟩ (.node 1545805755 ⟨2,4,false,p364,b364⟩ .empty .empty) (.node 1717337997 ⟨2,4,false,p366,b366⟩ .empty .empty))))
theorem b334 : SubtreeBound4 3 4 false p334 :=
  checkPartition4_sound d334 _ _ _ _ (by decide +kernel)
noncomputable def p370 : PartialMachine 4 := unpackPartial4 2987982
noncomputable def d370 : SubtreeDB4 := (.node 1032181434 ⟨2,4,false,p427,b427⟩ (.node 603350829 ⟨2,4,false,p391,b391⟩ (.node 346052466 ⟨2,4,false,p389,b389⟩ (.node 260286345 ⟨2,4,false,p388,b388⟩ (.node 174520224 ⟨2,4,false,p371,b371⟩ .empty .empty) .empty) (.node 431818587 ⟨2,4,false,p390,b390⟩ .empty .empty)) (.node 774883071 ⟨2,4,false,p393,b393⟩ (.node 689116950 ⟨2,4,false,p392,b392⟩ .empty .empty) (.node 860649192 ⟨2,4,false,p410,b410⟩ .empty .empty))) (.node 1461012039 ⟨2,4,false,p431,b431⟩ (.node 1203713676 ⟨2,4,false,p429,b429⟩ (.node 1117947555 ⟨2,4,false,p428,b428⟩ .empty .empty) (.node 1289479797 ⟨2,4,false,p430,b430⟩ .empty .empty)) (.node 1632544281 ⟨2,4,false,p433,b433⟩ (.node 1546778160 ⟨2,4,false,p432,b432⟩ .empty .empty) (.node 1718310402 ⟨2,4,false,p450,b450⟩ .empty .empty))))
theorem b370 : SubtreeBound4 3 4 false p370 :=
  checkPartition4_sound d370 _ _ _ _ (by decide +kernel)
noncomputable def p470 : PartialMachine 4 := unpackPartial4 3960387
noncomputable def d470 : SubtreeDB4 := (.node 1033153839 ⟨2,4,false,p527,b527⟩ (.node 604323234 ⟨2,4,false,p507,b507⟩ (.node 347024871 ⟨2,4,false,p473,b473⟩ (.node 261258750 ⟨2,4,false,p472,b472⟩ (.node 175492629 ⟨2,4,false,p471,b471⟩ .empty .empty) .empty) (.node 432790992 ⟨2,4,false,p490,b490⟩ .empty .empty)) (.node 775855476 ⟨2,4,false,p525,b525⟩ (.node 690089355 ⟨2,4,false,p508,b508⟩ .empty .empty) (.node 861621597 ⟨2,4,false,p526,b526⟩ .empty .empty))) (.node 1461984444 ⟨2,4,false,p579,b579⟩ (.node 1204686081 ⟨2,4,false,p545,b545⟩ (.node 1118919960 ⟨2,4,false,p544,b544⟩ .empty .empty) (.node 1290452202 ⟨2,4,false,p562,b562⟩ .empty .empty)) (.node 1633516686 ⟨2,4,false,p581,b581⟩ (.node 1547750565 ⟨2,4,false,p580,b580⟩ .empty .empty) (.node 1719282807 ⟨2,4,false,p582,b582⟩ .empty .empty))))
theorem b470 : SubtreeBound4 3 4 false p470 :=
  checkPartition4_sound d470 _ _ _ _ (by decide +kernel)
noncomputable def p589 : PartialMachine 4 := unpackPartial4 1043277
noncomputable def d589 : SubtreeDB4 := (.node 1030236729 ⟨2,4,false,p614,b614⟩ (.node 601406124 ⟨2,4,false,p594,b594⟩ (.node 344107761 ⟨2,4,false,p592,b592⟩ (.node 258341640 ⟨2,4,false,p591,b591⟩ (.node 172575519 ⟨2,4,false,p590,b590⟩ .empty .empty) .empty) (.node 429873882 ⟨2,4,false,p593,b593⟩ .empty .empty)) (.node 772938366 ⟨2,4,false,p596,b596⟩ (.node 687172245 ⟨2,4,false,p595,b595⟩ .empty .empty) (.node 858704487 ⟨2,4,false,p597,b597⟩ .empty .empty))) (.node 1459067334 ⟨2,4,false,p634,b634⟩ (.node 1201768971 ⟨2,4,false,p632,b632⟩ (.node 1116002850 ⟨2,4,false,p631,b631⟩ .empty .empty) (.node 1287535092 ⟨2,4,false,p633,b633⟩ .empty .empty)) (.node 1630599576 ⟨2,4,false,p636,b636⟩ (.node 1544833455 ⟨2,4,false,p635,b635⟩ .empty .empty) (.node 1716365697 ⟨2,4,false,p653,b653⟩ .empty .empty))))
theorem b589 : SubtreeBound4 3 4 false p589 :=
  checkPartition4_sound d589 _ _ _ _ (by decide +kernel)
noncomputable def p672 : PartialMachine 4 := unpackPartial4 1821201
noncomputable def d672 : SubtreeDB4 := (.node 50830413 ⟨2,3,false,p713,b713⟩ (.node 30409908 ⟨2,3,false,p693,b693⟩ (.node 18157605 ⟨2,3,false,p675,b675⟩ (.node 14073504 ⟨2,3,false,p674,b674⟩ (.node 9989403 ⟨2,3,false,p673,b673⟩ .empty .empty) .empty) (.node 22241706 ⟨2,4,false,p676,b676⟩ .empty .empty)) (.node 38578110 ⟨2,3,false,p695,b695⟩ (.node 34494009 ⟨2,3,false,p694,b694⟩ .empty .empty) (.node 42662211 ⟨2,4,false,p696,b696⟩ .empty .empty))) (.node 71250918 ⟨2,3,false,p733,b733⟩ (.node 58998615 ⟨2,3,false,p715,b715⟩ (.node 54914514 ⟨2,3,false,p714,b714⟩ .empty .empty) (.node 63082716 ⟨2,4,false,p716,b716⟩ .empty .empty)) (.node 79419120 ⟨2,3,false,p735,b735⟩ (.node 75335019 ⟨2,3,false,p734,b734⟩ .empty .empty) (.node 83503221 ⟨2,4,false,p736,b736⟩ .empty .empty))))
theorem b672 : SubtreeBound4 3 3 false p672 :=
  checkPartition4_sound d672 _ _ _ _ (by decide +kernel)
noncomputable def p753 : PartialMachine 4 := unpackPartial4 2015682
noncomputable def d753 : SubtreeDB4 := (.node 21615078174 ⟨2,4,false,p826,b826⟩ (.node 12609635469 ⟨2,4,false,p790,b790⟩ (.node 7206369846 ⟨2,4,false,p756,b756⟩ (.node 5405281305 ⟨2,4,false,p755,b755⟩ (.node 3604192764 ⟨2,4,false,p754,b754⟩ .empty .empty) .empty) (.node 9007458387 ⟨2,4,false,p773,b773⟩ .empty .empty)) (.node 16211812551 ⟨2,4,false,p792,b792⟩ (.node 14410724010 ⟨2,4,false,p791,b791⟩ .empty .empty) (.node 18012901092 ⟨2,4,false,p809,b809⟩ .empty .empty))) (.node 30620520879 ⟨2,4,false,p846,b846⟩ (.node 25217255256 ⟨2,4,false,p828,b828⟩ (.node 23416166715 ⟨2,4,false,p827,b827⟩ .empty .empty) (.node 27018343797 ⟨2,4,false,p829,b829⟩ .empty .empty)) (.node 34222697961 ⟨2,4,false,p848,b848⟩ (.node 32421609420 ⟨2,4,false,p847,b847⟩ .empty .empty) (.node 36023786502 ⟨2,4,false,p865,b865⟩ .empty .empty))))
theorem b753 : SubtreeBound4 3 4 false p753 :=
  checkPartition4_sound d753 _ _ _ _ (by decide +kernel)
noncomputable def p885 : PartialMachine 4 := unpackPartial4 2988087
noncomputable def d885 : SubtreeDB4 := (.node 1032181539 ⟨2,4,false,p926,b926⟩ (.node 603350934 ⟨2,4,false,p890,b890⟩ (.node 346052571 ⟨2,4,false,p888,b888⟩ (.node 260286450 ⟨2,4,false,p887,b887⟩ (.node 174520329 ⟨2,4,false,p886,b886⟩ .empty .empty) .empty) (.node 431818692 ⟨2,4,false,p889,b889⟩ .empty .empty)) (.node 774883176 ⟨2,4,false,p892,b892⟩ (.node 689117055 ⟨2,4,false,p891,b891⟩ .empty .empty) (.node 860649297 ⟨2,4,false,p909,b909⟩ .empty .empty))) (.node 1461012144 ⟨2,4,false,p946,b946⟩ (.node 1203713781 ⟨2,4,false,p944,b944⟩ (.node 1117947660 ⟨2,4,false,p943,b943⟩ .empty .empty) (.node 1289479902 ⟨2,4,false,p945,b945⟩ .empty .empty)) (.node 1632544386 ⟨2,4,false,p980,b980⟩ (.node 1546778265 ⟨2,4,false,p963,b963⟩ .empty .empty) (.node 1718310507 ⟨2,4,false,p997,b997⟩ .empty .empty))))
theorem b885 : SubtreeBound4 3 4 false p885 :=
  checkPartition4_sound d885 _ _ _ _ (by decide +kernel)
noncomputable def p1014 : PartialMachine 4 := unpackPartial4 3377049
noncomputable def d1014 : SubtreeDB4 := (.node 52386261 ⟨2,3,false,p1055,b1055⟩ (.node 31965756 ⟨2,3,false,p1035,b1035⟩ (.node 19713453 ⟨2,3,false,p1017,b1017⟩ (.node 15629352 ⟨2,3,false,p1016,b1016⟩ (.node 11545251 ⟨2,3,false,p1015,b1015⟩ .empty .empty) .empty) (.node 23797554 ⟨2,4,false,p1018,b1018⟩ .empty .empty)) (.node 40133958 ⟨2,3,false,p1037,b1037⟩ (.node 36049857 ⟨2,3,false,p1036,b1036⟩ .empty .empty) (.node 44218059 ⟨2,4,false,p1038,b1038⟩ .empty .empty))) (.node 72806766 ⟨2,3,false,p1075,b1075⟩ (.node 60554463 ⟨2,3,false,p1057,b1057⟩ (.node 56470362 ⟨2,3,false,p1056,b1056⟩ .empty .empty) (.node 64638564 ⟨2,4,false,p1058,b1058⟩ .empty .empty)) (.node 80974968 ⟨2,3,false,p1077,b1077⟩ (.node 76890867 ⟨2,3,false,p1076,b1076⟩ .empty .empty) (.node 85059069 ⟨2,4,false,p1078,b1078⟩ .empty .empty))))
theorem b1014 : SubtreeBound4 3 3 false p1014 :=
  checkPartition4_sound d1014 _ _ _ _ (by decide +kernel)
noncomputable def p1096 : PartialMachine 4 := unpackPartial4 3766011
noncomputable def d1096 : SubtreeDB4 := (.node 52775223 ⟨2,3,false,p1137,b1137⟩ (.node 32354718 ⟨2,3,false,p1117,b1117⟩ (.node 20102415 ⟨2,3,false,p1099,b1099⟩ (.node 16018314 ⟨2,3,false,p1098,b1098⟩ (.node 11934213 ⟨2,3,false,p1097,b1097⟩ .empty .empty) .empty) (.node 24186516 ⟨2,4,false,p1100,b1100⟩ .empty .empty)) (.node 40522920 ⟨2,3,false,p1119,b1119⟩ (.node 36438819 ⟨2,3,false,p1118,b1118⟩ .empty .empty) (.node 44607021 ⟨2,4,false,p1120,b1120⟩ .empty .empty))) (.node 73195728 ⟨2,3,false,p1157,b1157⟩ (.node 60943425 ⟨2,3,false,p1139,b1139⟩ (.node 56859324 ⟨2,3,false,p1138,b1138⟩ .empty .empty) (.node 65027526 ⟨2,4,false,p1140,b1140⟩ .empty .empty)) (.node 81363930 ⟨2,3,false,p1159,b1159⟩ (.node 77279829 ⟨2,3,false,p1158,b1158⟩ .empty .empty) (.node 85448031 ⟨2,4,false,p1160,b1160⟩ .empty .empty))))
theorem b1096 : SubtreeBound4 3 3 false p1096 :=
  checkPartition4_sound d1096 _ _ _ _ (by decide +kernel)
noncomputable def p1177 : PartialMachine 4 := unpackPartial4 3960492
noncomputable def d1177 : SubtreeDB4 := (.node 21617022984 ⟨2,4,false,p1250,b1250⟩ (.node 12611580279 ⟨2,4,false,p1214,b1214⟩ (.node 7208314656 ⟨2,4,false,p1180,b1180⟩ (.node 5407226115 ⟨2,4,false,p1179,b1179⟩ (.node 3606137574 ⟨2,4,false,p1178,b1178⟩ .empty .empty) .empty) (.node 9009403197 ⟨2,4,false,p1197,b1197⟩ .empty .empty)) (.node 16213757361 ⟨2,4,false,p1216,b1216⟩ (.node 14412668820 ⟨2,4,false,p1215,b1215⟩ .empty .empty) (.node 18014845902 ⟨2,4,false,p1233,b1233⟩ .empty .empty))) (.node 30622465689 ⟨2,4,false,p1286,b1286⟩ (.node 25219200066 ⟨2,4,false,p1252,b1252⟩ (.node 23418111525 ⟨2,4,false,p1251,b1251⟩ .empty .empty) (.node 27020288607 ⟨2,4,false,p1269,b1269⟩ .empty .empty)) (.node 34224642771 ⟨2,4,false,p1288,b1288⟩ (.node 32423554230 ⟨2,4,false,p1287,b1287⟩ .empty .empty) (.node 36025731312 ⟨2,4,false,p1305,b1305⟩ .empty .empty))))
theorem b1177 : SubtreeBound4 3 4 false p1177 :=
  checkPartition4_sound d1177 _ _ _ _ (by decide +kernel)
noncomputable def p1327 : PartialMachine 4 := unpackPartial4 848901
noncomputable def d1327 : SubtreeDB4 := (.node 49858113 ⟨2,3,false,p1368,b1368⟩ (.node 29437608 ⟨2,3,false,p1348,b1348⟩ (.node 17185305 ⟨2,3,false,p1330,b1330⟩ (.node 13101204 ⟨2,3,false,p1329,b1329⟩ (.node 9017103 ⟨2,3,false,p1328,b1328⟩ .empty .empty) .empty) (.node 21269406 ⟨2,4,false,p1331,b1331⟩ .empty .empty)) (.node 37605810 ⟨2,3,false,p1350,b1350⟩ (.node 33521709 ⟨2,3,false,p1349,b1349⟩ .empty .empty) (.node 41689911 ⟨2,4,false,p1351,b1351⟩ .empty .empty))) (.node 70278618 ⟨2,3,false,p1388,b1388⟩ (.node 58026315 ⟨2,3,false,p1370,b1370⟩ (.node 53942214 ⟨2,3,false,p1369,b1369⟩ .empty .empty) (.node 62110416 ⟨2,4,false,p1371,b1371⟩ .empty .empty)) (.node 78446820 ⟨2,3,false,p1390,b1390⟩ (.node 74362719 ⟨2,3,false,p1389,b1389⟩ .empty .empty) (.node 82530921 ⟨2,4,false,p1391,b1391⟩ .empty .empty))))
theorem b1327 : SubtreeBound4 3 3 false p1327 :=
  checkPartition4_sound d1327 _ _ _ _ (by decide +kernel)
noncomputable def p1408 : PartialMachine 4 := unpackPartial4 1043382
noncomputable def d1408 : SubtreeDB4 := (.node 21614105874 ⟨2,4,false,p1481,b1481⟩ (.node 12608663169 ⟨2,4,false,p1445,b1445⟩ (.node 7205397546 ⟨2,4,false,p1411,b1411⟩ (.node 5404309005 ⟨2,4,false,p1410,b1410⟩ (.node 3603220464 ⟨2,4,false,p1409,b1409⟩ .empty .empty) .empty) (.node 9006486087 ⟨2,4,false,p1428,b1428⟩ .empty .empty)) (.node 16210840251 ⟨2,4,false,p1447,b1447⟩ (.node 14409751710 ⟨2,4,false,p1446,b1446⟩ .empty .empty) (.node 18011928792 ⟨2,4,false,p1464,b1464⟩ .empty .empty))) (.node 30619548579 ⟨2,4,false,p1517,b1517⟩ (.node 25216282956 ⟨2,4,false,p1483,b1483⟩ (.node 23415194415 ⟨2,4,false,p1482,b1482⟩ .empty .empty) (.node 27017371497 ⟨2,4,false,p1500,b1500⟩ .empty .empty)) (.node 34221725661 ⟨2,4,false,p1519,b1519⟩ (.node 32420637120 ⟨2,4,false,p1518,b1518⟩ .empty .empty) (.node 36022814202 ⟨2,4,false,p1520,b1520⟩ .empty .empty))))
theorem b1408 : SubtreeBound4 3 4 false p1408 :=
  checkPartition4_sound d1408 _ _ _ _ (by decide +kernel)
noncomputable def p1538 : PartialMachine 4 := unpackPartial4 1626825
noncomputable def d1538 : SubtreeDB4 := (.node 50636037 ⟨2,3,false,p1579,b1579⟩ (.node 30215532 ⟨2,3,false,p1559,b1559⟩ (.node 17963229 ⟨2,3,false,p1541,b1541⟩ (.node 13879128 ⟨2,3,false,p1540,b1540⟩ (.node 9795027 ⟨2,3,false,p1539,b1539⟩ .empty .empty) .empty) (.node 22047330 ⟨2,4,false,p1542,b1542⟩ .empty .empty)) (.node 38383734 ⟨2,3,false,p1561,b1561⟩ (.node 34299633 ⟨2,3,false,p1560,b1560⟩ .empty .empty) (.node 42467835 ⟨2,4,false,p1562,b1562⟩ .empty .empty))) (.node 71056542 ⟨2,3,false,p1599,b1599⟩ (.node 58804239 ⟨2,3,false,p1581,b1581⟩ (.node 54720138 ⟨2,3,false,p1580,b1580⟩ .empty .empty) (.node 62888340 ⟨2,4,false,p1582,b1582⟩ .empty .empty)) (.node 79224744 ⟨2,3,false,p1601,b1601⟩ (.node 75140643 ⟨2,3,false,p1600,b1600⟩ .empty .empty) (.node 83308845 ⟨2,4,false,p1602,b1602⟩ .empty .empty))))
theorem b1538 : SubtreeBound4 3 3 false p1538 :=
  checkPartition4_sound d1538 _ _ _ _ (by decide +kernel)
noncomputable def p1620 : PartialMachine 4 := unpackPartial4 2015787
noncomputable def d1620 : SubtreeDB4 := (.node 1031209239 ⟨2,4,false,p1661,b1661⟩ (.node 602378634 ⟨2,4,false,p1641,b1641⟩ (.node 345080271 ⟨2,4,false,p1623,b1623⟩ (.node 259314150 ⟨2,4,false,p1622,b1622⟩ (.node 173548029 ⟨2,4,false,p1621,b1621⟩ .empty .empty) .empty) (.node 430846392 ⟨2,4,false,p1624,b1624⟩ .empty .empty)) (.node 773910876 ⟨2,4,false,p1659,b1659⟩ (.node 688144755 ⟨2,4,false,p1642,b1642⟩ .empty .empty) (.node 859676997 ⟨2,4,false,p1660,b1660⟩ .empty .empty))) (.node 1460039844 ⟨2,4,false,p1713,b1713⟩ (.node 1202741481 ⟨2,4,false,p1679,b1679⟩ (.node 1116975360 ⟨2,4,false,p1662,b1662⟩ .empty .empty) (.node 1288507602 ⟨2,4,false,p1696,b1696⟩ .empty .empty)) (.node 1631572086 ⟨2,4,false,p1715,b1715⟩ (.node 1545805965 ⟨2,4,false,p1714,b1714⟩ .empty .empty) (.node 1717338207 ⟨2,4,false,p1716,b1716⟩ .empty .empty))))
theorem b1620 : SubtreeBound4 3 4 false p1620 :=
  checkPartition4_sound d1620 _ _ _ _ (by decide +kernel)
noncomputable def p1717 : PartialMachine 4 := unpackPartial4 2404749
noncomputable def d1717 : SubtreeDB4 := (.node 51413961 ⟨2,3,false,p1758,b1758⟩ (.node 30993456 ⟨2,3,false,p1738,b1738⟩ (.node 18741153 ⟨2,3,false,p1720,b1720⟩ (.node 14657052 ⟨2,3,false,p1719,b1719⟩ (.node 10572951 ⟨2,3,false,p1718,b1718⟩ .empty .empty) .empty) (.node 22825254 ⟨2,4,false,p1721,b1721⟩ .empty .empty)) (.node 39161658 ⟨2,3,false,p1740,b1740⟩ (.node 35077557 ⟨2,3,false,p1739,b1739⟩ .empty .empty) (.node 43245759 ⟨2,4,false,p1741,b1741⟩ .empty .empty))) (.node 71834466 ⟨2,3,false,p1778,b1778⟩ (.node 59582163 ⟨2,3,false,p1760,b1760⟩ (.node 55498062 ⟨2,3,false,p1759,b1759⟩ .empty .empty) (.node 63666264 ⟨2,4,false,p1761,b1761⟩ .empty .empty)) (.node 80002668 ⟨2,3,false,p1780,b1780⟩ (.node 75918567 ⟨2,3,false,p1779,b1779⟩ .empty .empty) (.node 84086769 ⟨2,4,false,p1781,b1781⟩ .empty .empty))))
theorem b1717 : SubtreeBound4 3 3 false p1717 :=
  checkPartition4_sound d1717 _ _ _ _ (by decide +kernel)
noncomputable def p1799 : PartialMachine 4 := unpackPartial4 2793711
noncomputable def d1799 : SubtreeDB4 := (.node 51802923 ⟨2,3,false,p1840,b1840⟩ (.node 31382418 ⟨2,3,false,p1820,b1820⟩ (.node 19130115 ⟨2,3,false,p1802,b1802⟩ (.node 15046014 ⟨2,3,false,p1801,b1801⟩ (.node 10961913 ⟨2,3,false,p1800,b1800⟩ .empty .empty) .empty) (.node 23214216 ⟨2,4,false,p1803,b1803⟩ .empty .empty)) (.node 39550620 ⟨2,3,false,p1822,b1822⟩ (.node 35466519 ⟨2,3,false,p1821,b1821⟩ .empty .empty) (.node 43634721 ⟨2,4,false,p1823,b1823⟩ .empty .empty))) (.node 72223428 ⟨2,3,false,p1860,b1860⟩ (.node 59971125 ⟨2,3,false,p1842,b1842⟩ (.node 55887024 ⟨2,3,false,p1841,b1841⟩ .empty .empty) (.node 64055226 ⟨2,4,false,p1843,b1843⟩ .empty .empty)) (.node 80391630 ⟨2,3,false,p1862,b1862⟩ (.node 76307529 ⟨2,3,false,p1861,b1861⟩ .empty .empty) (.node 84475731 ⟨2,4,false,p1863,b1863⟩ .empty .empty))))
theorem b1799 : SubtreeBound4 3 3 false p1799 :=
  checkPartition4_sound d1799 _ _ _ _ (by decide +kernel)
noncomputable def p1880 : PartialMachine 4 := unpackPartial4 2988192
noncomputable def d1880 : SubtreeDB4 := (.node 21616050684 ⟨2,4,false,p1969,b1969⟩ (.node 12610607979 ⟨2,4,false,p1933,b1933⟩ (.node 7207342356 ⟨2,4,false,p1899,b1899⟩ (.node 5406253815 ⟨2,4,false,p1898,b1898⟩ (.node 3605165274 ⟨2,4,false,p1881,b1881⟩ .empty .empty) .empty) (.node 9008430897 ⟨2,4,false,p1916,b1916⟩ .empty .empty)) (.node 16212785061 ⟨2,4,false,p1935,b1935⟩ (.node 14411696520 ⟨2,4,false,p1934,b1934⟩ .empty .empty) (.node 18013873602 ⟨2,4,false,p1952,b1952⟩ .empty .empty))) (.node 30621493389 ⟨2,4,false,p2005,b2005⟩ (.node 25218227766 ⟨2,4,false,p1971,b1971⟩ (.node 23417139225 ⟨2,4,false,p1970,b1970⟩ .empty .empty) (.node 27019316307 ⟨2,4,false,p1988,b1988⟩ .empty .empty)) (.node 34223670471 ⟨2,4,false,p2007,b2007⟩ (.node 32422581930 ⟨2,4,false,p2006,b2006⟩ .empty .empty) (.node 36024759012 ⟨2,4,false,p2024,b2024⟩ .empty .empty))))
theorem b1880 : SubtreeBound4 3 4 false p1880 :=
  checkPartition4_sound d1880 _ _ _ _ (by decide +kernel)
noncomputable def p2044 : PartialMachine 4 := unpackPartial4 3960597
noncomputable def d2044 : SubtreeDB4 := (.node 1033154049 ⟨2,4,false,p2101,b2101⟩ (.node 604323444 ⟨2,4,false,p2081,b2081⟩ (.node 347025081 ⟨2,4,false,p2047,b2047⟩ (.node 261258960 ⟨2,4,false,p2046,b2046⟩ (.node 175492839 ⟨2,4,false,p2045,b2045⟩ .empty .empty) .empty) (.node 432791202 ⟨2,4,false,p2064,b2064⟩ .empty .empty)) (.node 775855686 ⟨2,4,false,p2099,b2099⟩ (.node 690089565 ⟨2,4,false,p2082,b2082⟩ .empty .empty) (.node 861621807 ⟨2,4,false,p2100,b2100⟩ .empty .empty))) (.node 1461984654 ⟨2,4,false,p2153,b2153⟩ (.node 1204686291 ⟨2,4,false,p2119,b2119⟩ (.node 1118920170 ⟨2,4,false,p2118,b2118⟩ .empty .empty) (.node 1290452412 ⟨2,4,false,p2136,b2136⟩ .empty .empty)) (.node 1633516896 ⟨2,4,false,p2155,b2155⟩ (.node 1547750775 ⟨2,4,false,p2154,b2154⟩ .empty .empty) (.node 1719283017 ⟨2,4,false,p2156,b2156⟩ .empty .empty))))
theorem b2044 : SubtreeBound4 3 4 false p2044 :=
  checkPartition4_sound d2044 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part158

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part158
noncomputable def p3 : PartialMachine 4 := unpackPartial4 70662
noncomputable def d3 : SubtreeDB4 := (.node 2404434 ⟨3,3,false,p92,b92⟩ (.node 1432029 ⟨3,3,false,p56,b56⟩ (.node 848586 ⟨3,3,false,p6,b6⟩ (.node 654105 ⟨3,3,false,p5,b5⟩ (.node 459624 ⟨3,3,false,p4,b4⟩ .empty .empty) .empty) (.node 1043067 ⟨3,4,false,p7,b7⟩ .empty .empty)) (.node 1820991 ⟨3,3,false,p58,b58⟩ (.node 1626510 ⟨3,3,false,p57,b57⟩ .empty .empty) (.node 2015472 ⟨3,4,false,p59,b59⟩ .empty .empty))) (.node 3376839 ⟨3,3,false,p208,b208⟩ (.node 2793396 ⟨3,3,false,p94,b94⟩ (.node 2598915 ⟨3,3,false,p93,b93⟩ .empty .empty) (.node 2987877 ⟨3,4,false,p95,b95⟩ .empty .empty)) (.node 3765801 ⟨3,3,false,p210,b210⟩ (.node 3571320 ⟨3,3,false,p209,b209⟩ .empty .empty) (.node 3960282 ⟨3,4,false,p211,b211⟩ .empty .empty))))
theorem b3 : SubtreeBound4 4 3 false p3 :=
  checkPartition4_sound d3 _ _ _ _ (by decide +kernel)
noncomputable def p294 : PartialMachine 4 := unpackPartial4 70767
noncomputable def d294 : SubtreeDB4 := (.node 2404539 ⟨3,3,false,p367,b367⟩ (.node 1432134 ⟨3,3,false,p331,b331⟩ (.node 848691 ⟨3,3,false,p297,b297⟩ (.node 654210 ⟨3,3,false,p296,b296⟩ (.node 459729 ⟨3,3,false,p295,b295⟩ .empty .empty) .empty) (.node 1043172 ⟨3,4,false,p298,b298⟩ .empty .empty)) (.node 1821096 ⟨3,3,false,p333,b333⟩ (.node 1626615 ⟨3,3,false,p332,b332⟩ .empty .empty) (.node 2015577 ⟨3,4,false,p334,b334⟩ .empty .empty))) (.node 3376944 ⟨3,3,false,p467,b467⟩ (.node 2793501 ⟨3,3,false,p369,b369⟩ (.node 2599020 ⟨3,3,false,p368,b368⟩ .empty .empty) (.node 2987982 ⟨3,4,false,p370,b370⟩ .empty .empty)) (.node 3765906 ⟨3,3,false,p469,b469⟩ (.node 3571425 ⟨3,3,false,p468,b468⟩ .empty .empty) (.node 3960387 ⟨3,4,false,p470,b470⟩ .empty .empty))))
theorem b294 : SubtreeBound4 4 3 false p294 :=
  checkPartition4_sound d294 _ _ _ _ (by decide +kernel)
noncomputable def p585 : PartialMachine 4 := unpackPartial4 70872
noncomputable def d585 : SubtreeDB4 := (.node 2404644 ⟨3,3,false,p882,b882⟩ (.node 1432239 ⟨3,3,false,p670,b670⟩ (.node 848796 ⟨3,3,false,p588,b588⟩ (.node 654315 ⟨3,3,false,p587,b587⟩ (.node 459834 ⟨3,3,false,p586,b586⟩ .empty .empty) .empty) (.node 1043277 ⟨3,4,false,p589,b589⟩ .empty .empty)) (.node 1821201 ⟨3,3,false,p672,b672⟩ (.node 1626720 ⟨3,3,false,p671,b671⟩ .empty .empty) (.node 2015682 ⟨3,4,false,p753,b753⟩ .empty .empty))) (.node 3377049 ⟨3,3,false,p1014,b1014⟩ (.node 2793606 ⟨3,3,false,p884,b884⟩ (.node 2599125 ⟨3,3,false,p883,b883⟩ .empty .empty) (.node 2988087 ⟨3,4,false,p885,b885⟩ .empty .empty)) (.node 3766011 ⟨3,3,false,p1096,b1096⟩ (.node 3571530 ⟨3,3,false,p1095,b1095⟩ .empty .empty) (.node 3960492 ⟨3,4,false,p1177,b1177⟩ .empty .empty))))
theorem b585 : SubtreeBound4 4 3 false p585 :=
  checkPartition4_sound d585 _ _ _ _ (by decide +kernel)
noncomputable def p1324 : PartialMachine 4 := unpackPartial4 70977
noncomputable def d1324 : SubtreeDB4 := (.node 2404749 ⟨3,3,false,p1717,b1717⟩ (.node 1432344 ⟨3,3,false,p1537,b1537⟩ (.node 848901 ⟨3,3,false,p1327,b1327⟩ (.node 654420 ⟨3,3,false,p1326,b1326⟩ (.node 459939 ⟨3,3,false,p1325,b1325⟩ .empty .empty) .empty) (.node 1043382 ⟨3,4,false,p1408,b1408⟩ .empty .empty)) (.node 1821306 ⟨3,3,false,p1619,b1619⟩ (.node 1626825 ⟨3,3,false,p1538,b1538⟩ .empty .empty) (.node 2015787 ⟨3,4,false,p1620,b1620⟩ .empty .empty))) (.node 3377154 ⟨3,3,false,p2041,b2041⟩ (.node 2793711 ⟨3,3,false,p1799,b1799⟩ (.node 2599230 ⟨3,3,false,p1798,b1798⟩ .empty .empty) (.node 2988192 ⟨3,4,false,p1880,b1880⟩ .empty .empty)) (.node 3766116 ⟨3,3,false,p2043,b2043⟩ (.node 3571635 ⟨3,3,false,p2042,b2042⟩ .empty .empty) (.node 3960597 ⟨3,4,false,p2044,b2044⟩ .empty .empty))))
theorem b1324 : SubtreeBound4 4 3 false p1324 :=
  checkPartition4_sound d1324 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part158

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part158
noncomputable def p0 : PartialMachine 4 := unpackPartial4 70578
noncomputable def d0 : SubtreeDB4 := (.node 70830 ⟨4,2,false,p583,b583⟩ (.node 70725 ⟨4,2,false,p292,b292⟩ (.node 70641 ⟨4,2,false,p2,b2⟩ (.node 70620 ⟨4,2,false,p1,b1⟩ .empty .empty) (.node 70662 ⟨4,3,false,p3,b3⟩ .empty .empty)) (.node 70767 ⟨4,3,false,p294,b294⟩ (.node 70746 ⟨4,2,false,p293,b293⟩ .empty .empty) .empty)) (.node 70935 ⟨4,2,false,p1322,b1322⟩ (.node 70872 ⟨4,3,false,p585,b585⟩ (.node 70851 ⟨4,2,false,p584,b584⟩ .empty .empty) .empty) (.node 70977 ⟨4,3,false,p1324,b1324⟩ (.node 70956 ⟨4,2,false,p1323,b1323⟩ .empty .empty) .empty)))
theorem b0 : SubtreeBound4 5 2 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part158

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part158
noncomputable def seed : PartialMachine 4 := p0
theorem bound : SubtreeBound4 5 2 false seed := b0
end SchneewolfMath.BusyBeaver.BB4.Part158
