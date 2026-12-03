import SchneewolfMath.BusyBeaver.BB4.Part014Join000
import SchneewolfMath.BusyBeaver.BB4.Part014Join001
import SchneewolfMath.BusyBeaver.BB4.Part014Join002
import SchneewolfMath.BusyBeaver.BB4.Part014Tree000
import SchneewolfMath.BusyBeaver.BB4.Part014Tree001
import SchneewolfMath.BusyBeaver.BB4.Part014Tree003
import SchneewolfMath.BusyBeaver.BB4.Part014Tree004
import SchneewolfMath.BusyBeaver.BB4.Part014Tree005
import SchneewolfMath.BusyBeaver.BB4.Part014Tree006
import SchneewolfMath.BusyBeaver.BB4.Part014Tree007
import SchneewolfMath.BusyBeaver.BB4.Part014Tree010
import SchneewolfMath.BusyBeaver.BB4.Part014Tree012
import SchneewolfMath.BusyBeaver.BB4.Part014Tree018
import SchneewolfMath.BusyBeaver.BB4.Part014Tree019
import SchneewolfMath.BusyBeaver.BB4.Part014Tree020
import SchneewolfMath.BusyBeaver.BB4.Part014Tree025
import SchneewolfMath.BusyBeaver.BB4.Part014Tree026
import SchneewolfMath.BusyBeaver.BB4.Part014Tree027
import SchneewolfMath.BusyBeaver.BB4.Part014Tree028
import SchneewolfMath.BusyBeaver.BB4.Part014Tree030
import SchneewolfMath.BusyBeaver.BB4.Part014Tree031
import SchneewolfMath.BusyBeaver.BB4.Part014Tree033
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part014
noncomputable def p5 : PartialMachine 4 := unpackPartial4 603281834
noncomputable def d5 : SubtreeDB4 := (.node 603282086 ⟨3,4,false,p14,b14⟩ (.node 603281981 ⟨3,4,false,p10,b10⟩ (.node 603281918 ⟨3,4,false,p8,b8⟩ (.node 603281897 ⟨3,4,false,p7,b7⟩ (.node 603281876 ⟨3,4,false,p6,b6⟩ .empty .empty) .empty) (.node 603281939 ⟨3,4,false,p9,b9⟩ .empty .empty)) (.node 603282023 ⟨3,4,false,p12,b12⟩ (.node 603282002 ⟨3,4,false,p11,b11⟩ .empty .empty) (.node 603282044 ⟨3,4,false,p13,b13⟩ .empty .empty))) (.node 603282191 ⟨3,4,false,p82,b82⟩ (.node 603282128 ⟨3,4,false,p80,b80⟩ (.node 603282107 ⟨3,4,false,p79,b79⟩ .empty .empty) (.node 603282149 ⟨3,4,false,p81,b81⟩ .empty .empty)) (.node 603282233 ⟨3,4,false,p340,b340⟩ (.node 603282212 ⟨3,4,false,p259,b259⟩ .empty .empty) (.node 603282254 ⟨3,4,false,p485,b485⟩ .empty .empty))))
theorem b5 : SubtreeBound4 4 4 false p5 :=
  checkPartition4_sound d5 _ _ _ _ (by decide +kernel)
noncomputable def p486 : PartialMachine 4 := unpackPartial4 689047955
noncomputable def d486 : SubtreeDB4 := (.node 689159087 ⟨3,4,false,p495,b495⟩ (.node 689112782 ⟨3,4,false,p491,b491⟩ (.node 689084999 ⟨3,4,false,p489,b489⟩ (.node 689075738 ⟨3,4,false,p488,b488⟩ (.node 689066477 ⟨3,4,false,p487,b487⟩ .empty .empty) .empty) (.node 689094260 ⟨3,4,false,p490,b490⟩ .empty .empty)) (.node 689131304 ⟨3,4,false,p493,b493⟩ (.node 689122043 ⟨3,4,false,p492,b492⟩ .empty .empty) (.node 689140565 ⟨3,4,false,p494,b494⟩ .empty .empty))) (.node 689205392 ⟨3,4,false,p499,b499⟩ (.node 689177609 ⟨3,4,false,p497,b497⟩ (.node 689168348 ⟨3,4,false,p496,b496⟩ .empty .empty) (.node 689186870 ⟨3,4,false,p498,b498⟩ .empty .empty)) (.node 689223914 ⟨3,4,false,p709,b709⟩ (.node 689214653 ⟨3,4,false,p644,b644⟩ .empty .empty) (.node 689233175 ⟨3,4,false,p838,b838⟩ .empty .empty))))
theorem b486 : SubtreeBound4 4 4 false p486 :=
  checkPartition4_sound d486 _ _ _ _ (by decide +kernel)
noncomputable def p951 : PartialMachine 4 := unpackPartial4 774814076
noncomputable def d951 : SubtreeDB4 := (.node 823823288 ⟨3,4,false,p960,b960⟩ (.node 803402783 ⟨3,4,false,p956,b956⟩ (.node 791150480 ⟨3,4,false,p954,b954⟩ (.node 787066379 ⟨3,4,false,p953,b953⟩ (.node 782982278 ⟨3,4,false,p952,b952⟩ .empty .empty) .empty) (.node 795234581 ⟨3,4,false,p955,b955⟩ .empty .empty)) (.node 811570985 ⟨3,4,false,p958,b958⟩ (.node 807486884 ⟨3,4,false,p957,b957⟩ .empty .empty) (.node 815655086 ⟨3,4,false,p959,b959⟩ .empty .empty))) (.node 844243793 ⟨3,4,false,p1012,b1012⟩ (.node 831991490 ⟨3,4,false,p1010,b1010⟩ (.node 827907389 ⟨3,4,false,p1009,b1009⟩ .empty .empty) (.node 836075591 ⟨3,4,false,p1011,b1011⟩ .empty .empty)) (.node 852411995 ⟨3,4,false,p1206,b1206⟩ (.node 848327894 ⟨3,4,false,p1205,b1205⟩ .empty .empty) (.node 856496096 ⟨3,4,false,p1303,b1303⟩ .empty .empty))))
theorem b951 : SubtreeBound4 4 4 false p951 :=
  checkPartition4_sound d951 _ _ _ _ (by decide +kernel)
noncomputable def p1304 : PartialMachine 4 := unpackPartial4 860580197
noncomputable def d1304 : SubtreeDB4 := (.node 22473642689 ⟨3,4,false,p1313,b1313⟩ (.node 13468199984 ⟨3,4,false,p1309,b1309⟩ (.node 8064934361 ⟨3,4,false,p1307,b1307⟩ (.node 6263845820 ⟨3,4,false,p1306,b1306⟩ (.node 4462757279 ⟨3,4,false,p1305,b1305⟩ .empty .empty) .empty) (.node 9866022902 ⟨3,4,false,p1308,b1308⟩ .empty .empty)) (.node 17070377066 ⟨3,4,false,p1311,b1311⟩ (.node 15269288525 ⟨3,4,false,p1310,b1310⟩ .empty .empty) (.node 18871465607 ⟨3,4,false,p1312,b1312⟩ .empty .empty))) (.node 31479085394 ⟨3,4,false,p1381,b1381⟩ (.node 26075819771 ⟨3,4,false,p1379,b1379⟩ (.node 24274731230 ⟨3,4,false,p1378,b1378⟩ .empty .empty) (.node 27876908312 ⟨3,4,false,p1380,b1380⟩ .empty .empty)) (.node 35081262476 ⟨3,4,false,p1575,b1575⟩ (.node 33280173935 ⟨3,4,false,p1494,b1494⟩ .empty .empty) (.node 36882351017 ⟨3,4,false,p1656,b1656⟩ .empty .empty))))
theorem b1304 : SubtreeBound4 4 4 false p1304 :=
  checkPartition4_sound d1304 _ _ _ _ (by decide +kernel)
noncomputable def p1657 : PartialMachine 4 := unpackPartial4 1032112439
noncomputable def d1657 : SubtreeDB4 := (.node 1032223571 ⟨3,4,false,p1890,b1890⟩ (.node 1032177266 ⟨3,4,false,p1662,b1662⟩ (.node 1032149483 ⟨3,4,false,p1660,b1660⟩ (.node 1032140222 ⟨3,4,false,p1659,b1659⟩ (.node 1032130961 ⟨3,4,false,p1658,b1658⟩ .empty .empty) .empty) (.node 1032158744 ⟨3,4,false,p1661,b1661⟩ .empty .empty)) (.node 1032195788 ⟨3,4,false,p1744,b1744⟩ (.node 1032186527 ⟨3,4,false,p1743,b1743⟩ .empty .empty) (.node 1032205049 ⟨3,4,false,p1809,b1809⟩ .empty .empty))) (.node 1032269876 ⟨3,4,false,p1894,b1894⟩ (.node 1032242093 ⟨3,4,false,p1892,b1892⟩ (.node 1032232832 ⟨3,4,false,p1891,b1891⟩ .empty .empty) (.node 1032251354 ⟨3,4,false,p1893,b1893⟩ .empty .empty)) (.node 1032288398 ⟨3,4,false,p2280,b2280⟩ (.node 1032279137 ⟨3,4,false,p2103,b2103⟩ .empty .empty) (.node 1032297659 ⟨3,4,false,p2489,b2489⟩ .empty .empty))))
theorem b1657 : SubtreeBound4 4 4 false p1657 :=
  checkPartition4_sound d1657 _ _ _ _ (by decide +kernel)
noncomputable def p2733 : PartialMachine 4 := unpackPartial4 1460943044
noncomputable def d2733 : SubtreeDB4 := (.node 1460943296 ⟨3,4,false,p3334,b3334⟩ (.node 1460943191 ⟨3,4,false,p3042,b3042⟩ (.node 1460943128 ⟨3,4,false,p2848,b2848⟩ (.node 1460943107 ⟨3,4,false,p2735,b2735⟩ (.node 1460943086 ⟨3,4,false,p2734,b2734⟩ .empty .empty) .empty) (.node 1460943149 ⟨3,4,false,p2961,b2961⟩ .empty .empty)) (.node 1460943233 ⟨3,4,false,p3188,b3188⟩ (.node 1460943212 ⟨3,4,false,p3043,b3043⟩ .empty .empty) (.node 1460943254 ⟨3,4,false,p3189,b3189⟩ .empty .empty))) (.node 1460943401 ⟨3,4,false,p3802,b3802⟩ (.node 1460943338 ⟨3,4,false,p3560,b3560⟩ (.node 1460943317 ⟨3,4,false,p3447,b3447⟩ .empty .empty) (.node 1460943359 ⟨3,4,false,p3689,b3689⟩ .empty .empty)) (.node 1460943443 ⟨3,4,false,p4172,b4172⟩ (.node 1460943422 ⟨3,4,false,p3979,b3979⟩ .empty .empty) (.node 1460943464 ⟨3,4,false,p4365,b4365⟩ .empty .empty))))
theorem b2733 : SubtreeBound4 4 4 false p2733 :=
  checkPartition4_sound d2733 _ _ _ _ (by decide +kernel)
noncomputable def p4526 : PartialMachine 4 := unpackPartial4 1546709165
noncomputable def d4526 : SubtreeDB4 := (.node 1546820297 ⟨3,4,false,p5063,b5063⟩ (.node 1546773992 ⟨3,4,false,p4819,b4819⟩ (.node 1546746209 ⟨3,4,false,p4641,b4641⟩ (.node 1546736948 ⟨3,4,false,p4640,b4640⟩ (.node 1546727687 ⟨3,4,false,p4527,b4527⟩ .empty .empty) .empty) (.node 1546755470 ⟨3,4,false,p4690,b4690⟩ .empty .empty)) (.node 1546792514 ⟨3,4,false,p4949,b4949⟩ (.node 1546783253 ⟨3,4,false,p4820,b4820⟩ .empty .empty) (.node 1546801775 ⟨3,4,false,p4950,b4950⟩ .empty .empty))) (.node 1546866602 ⟨3,4,false,p5403,b5403⟩ (.node 1546838819 ⟨3,4,false,p5177,b5177⟩ (.node 1546829558 ⟨3,4,false,p5176,b5176⟩ .empty .empty) (.node 1546848080 ⟨3,4,false,p5274,b5274⟩ .empty .empty)) (.node 1546885124 ⟨3,4,false,p5773,b5773⟩ (.node 1546875863 ⟨3,4,false,p5644,b5644⟩ .empty .empty) (.node 1546894385 ⟨3,4,false,p5998,b5998⟩ .empty .empty))))
theorem b4526 : SubtreeBound4 4 4 false p4526 :=
  checkPartition4_sound d4526 _ _ _ _ (by decide +kernel)
noncomputable def p6159 : PartialMachine 4 := unpackPartial4 1632475286
noncomputable def d6159 : SubtreeDB4 := (.node 1681484498 ⟨3,4,false,p6664,b6664⟩ (.node 1661063993 ⟨3,4,false,p6436,b6436⟩ (.node 1648811690 ⟨3,4,false,p6370,b6370⟩ (.node 1644727589 ⟨3,4,false,p6273,b6273⟩ (.node 1640643488 ⟨3,4,false,p6160,b6160⟩ .empty .empty) .empty) (.node 1652895791 ⟨3,4,false,p6371,b6371⟩ .empty .empty)) (.node 1669232195 ⟨3,4,false,p6566,b6566⟩ (.node 1665148094 ⟨3,4,false,p6437,b6437⟩ .empty .empty) (.node 1673316296 ⟨3,4,false,p6567,b6567⟩ .empty .empty))) (.node 1701905003 ⟨3,4,false,p7004,b7004⟩ (.node 1689652700 ⟨3,4,false,p6906,b6906⟩ (.node 1685568599 ⟨3,4,false,p6809,b6809⟩ .empty .empty) (.node 1693736801 ⟨3,4,false,p6907,b6907⟩ .empty .empty)) (.node 1710073205 ⟨3,4,false,p7198,b7198⟩ (.node 1705989104 ⟨3,4,false,p7197,b7197⟩ .empty .empty) (.node 1714157306 ⟨3,4,false,p7343,b7343⟩ .empty .empty))))
theorem b6159 : SubtreeBound4 4 4 false p6159 :=
  checkPartition4_sound d6159 _ _ _ _ (by decide +kernel)
noncomputable def p7488 : PartialMachine 4 := unpackPartial4 1718241407
noncomputable def d7488 : SubtreeDB4 := (.node 23331303899 ⟨3,4,false,p7641,b7641⟩ (.node 14325861194 ⟨3,4,false,p7605,b7605⟩ (.node 8922595571 ⟨3,4,false,p7571,b7571⟩ (.node 7121507030 ⟨3,4,false,p7538,b7538⟩ (.node 5320418489 ⟨3,4,false,p7489,b7489⟩ .empty .empty) .empty) (.node 10723684112 ⟨3,4,false,p7604,b7604⟩ .empty .empty)) (.node 17928038276 ⟨3,4,false,p7639,b7639⟩ (.node 16126949735 ⟨3,4,false,p7606,b7606⟩ .empty .empty) (.node 19729126817 ⟨3,4,false,p7640,b7640⟩ .empty .empty))) (.node 32336746604 ⟨3,4,false,p7965,b7965⟩ (.node 26933480981 ⟨3,4,false,p7867,b7867⟩ (.node 25132392440 ⟨3,4,false,p7770,b7770⟩ .empty .empty) (.node 28734569522 ⟨3,4,false,p7964,b7964⟩ .empty .empty)) (.node 35938923686 ⟨3,4,false,p8239,b8239⟩ (.node 34137835145 ⟨3,4,false,p8078,b8078⟩ .empty .empty) (.node 37740012227 ⟨3,4,false,p8320,b8320⟩ .empty .empty))))
theorem b7488 : SubtreeBound4 4 4 false p7488 :=
  checkPartition4_sound d7488 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part014
