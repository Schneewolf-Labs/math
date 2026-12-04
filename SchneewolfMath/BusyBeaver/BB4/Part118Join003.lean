import SchneewolfMath.BusyBeaver.BB4.Part118Join000
import SchneewolfMath.BusyBeaver.BB4.Part118Join001
import SchneewolfMath.BusyBeaver.BB4.Part118Join002
import SchneewolfMath.BusyBeaver.BB4.Part118Tree000
import SchneewolfMath.BusyBeaver.BB4.Part118Tree001
import SchneewolfMath.BusyBeaver.BB4.Part118Tree002
import SchneewolfMath.BusyBeaver.BB4.Part118Tree003
import SchneewolfMath.BusyBeaver.BB4.Part118Tree004
import SchneewolfMath.BusyBeaver.BB4.Part118Tree005
import SchneewolfMath.BusyBeaver.BB4.Part118Tree006
import SchneewolfMath.BusyBeaver.BB4.Part118Tree007
import SchneewolfMath.BusyBeaver.BB4.Part118Tree010
import SchneewolfMath.BusyBeaver.BB4.Part118Tree011
import SchneewolfMath.BusyBeaver.BB4.Part118Tree012
import SchneewolfMath.BusyBeaver.BB4.Part118Tree013
import SchneewolfMath.BusyBeaver.BB4.Part118Tree014
import SchneewolfMath.BusyBeaver.BB4.Part118Tree015
import SchneewolfMath.BusyBeaver.BB4.Part118Tree016
import SchneewolfMath.BusyBeaver.BB4.Part118Tree019
import SchneewolfMath.BusyBeaver.BB4.Part118Tree020
import SchneewolfMath.BusyBeaver.BB4.Part118Tree021
import SchneewolfMath.BusyBeaver.BB4.Part118Tree022
import SchneewolfMath.BusyBeaver.BB4.Part118Tree024
import SchneewolfMath.BusyBeaver.BB4.Part118Tree025
import SchneewolfMath.BusyBeaver.BB4.Part118Tree026
import SchneewolfMath.BusyBeaver.BB4.Part118Tree028
import SchneewolfMath.BusyBeaver.BB4.Part118Tree029
import SchneewolfMath.BusyBeaver.BB4.Part118Tree030
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part118
noncomputable def p4 : PartialMachine 4 := unpackPartial4 54067500
noncomputable def d4 : SubtreeDB4 := (.node 1083260952 ⟨3,4,false,p61,b61⟩ (.node 654430347 ⟨3,4,false,p9,b9⟩ (.node 397131984 ⟨3,4,false,p7,b7⟩ (.node 311365863 ⟨3,4,false,p6,b6⟩ (.node 225599742 ⟨3,4,false,p5,b5⟩ .empty .empty) .empty) (.node 482898105 ⟨3,4,false,p8,b8⟩ .empty .empty)) (.node 825962589 ⟨3,4,false,p11,b11⟩ (.node 740196468 ⟨3,4,false,p10,b10⟩ .empty .empty) (.node 911728710 ⟨3,4,false,p12,b12⟩ .empty .empty))) (.node 1512091557 ⟨3,4,false,p241,b241⟩ (.node 1254793194 ⟨3,4,false,p239,b239⟩ (.node 1169027073 ⟨3,4,false,p238,b238⟩ .empty .empty) (.node 1340559315 ⟨3,4,false,p240,b240⟩ .empty .empty)) (.node 1683623799 ⟨3,4,false,p371,b371⟩ (.node 1597857678 ⟨3,4,false,p370,b370⟩ .empty .empty) (.node 1769389920 ⟨3,4,false,p468,b468⟩ .empty .empty))))
theorem b4 : SubtreeBound4 4 4 false p4 :=
  checkPartition4_sound d4 _ _ _ _ (by decide +kernel)
noncomputable def p629 : PartialMachine 4 := unpackPartial4 54456462
noncomputable def d629 : SubtreeDB4 := (.node 54567594 ⟨3,3,false,p942,b942⟩ (.node 54521289 ⟨3,3,false,p826,b826⟩ (.node 54493506 ⟨3,3,false,p712,b712⟩ (.node 54484245 ⟨3,3,false,p711,b711⟩ (.node 54474984 ⟨3,3,false,p630,b630⟩ .empty .empty) .empty) (.node 54502767 ⟨3,4,false,p713,b713⟩ .empty .empty)) (.node 54539811 ⟨3,3,false,p828,b828⟩ (.node 54530550 ⟨3,3,false,p827,b827⟩ .empty .empty) (.node 54549072 ⟨3,4,false,p829,b829⟩ .empty .empty))) (.node 54613899 ⟨3,3,false,p1186,b1186⟩ (.node 54586116 ⟨3,3,false,p1024,b1024⟩ (.node 54576855 ⟨3,3,false,p1023,b1023⟩ .empty .empty) (.node 54595377 ⟨3,4,false,p1025,b1025⟩ .empty .empty)) (.node 54632421 ⟨3,3,false,p1268,b1268⟩ (.node 54623160 ⟨3,3,false,p1267,b1267⟩ .empty .empty) (.node 54641682 ⟨3,4,false,p1269,b1269⟩ .empty .empty))))
theorem b629 : SubtreeBound4 4 3 false p629 :=
  checkPartition4_sound d629 _ _ _ _ (by decide +kernel)
noncomputable def p1480 : PartialMachine 4 := unpackPartial4 55039905
noncomputable def d1480 : SubtreeDB4 := (.node 1084233357 ⟨3,4,false,p1665,b1665⟩ (.node 655402752 ⟨3,4,false,p1485,b1485⟩ (.node 398104389 ⟨3,4,false,p1483,b1483⟩ (.node 312338268 ⟨3,4,false,p1482,b1482⟩ (.node 226572147 ⟨3,4,false,p1481,b1481⟩ .empty .empty) .empty) (.node 483870510 ⟨3,4,false,p1484,b1484⟩ .empty .empty)) (.node 826934994 ⟨3,4,false,p1615,b1615⟩ (.node 741168873 ⟨3,4,false,p1550,b1550⟩ .empty .empty) (.node 912701115 ⟨3,4,false,p1616,b1616⟩ .empty .empty))) (.node 1513063962 ⟨3,4,false,p1941,b1941⟩ (.node 1255765599 ⟨3,4,false,p1811,b1811⟩ (.node 1169999478 ⟨3,4,false,p1810,b1810⟩ .empty .empty) (.node 1341531720 ⟨3,4,false,p1940,b1940⟩ .empty .empty)) (.node 1684596204 ⟨3,4,false,p2279,b2279⟩ (.node 1598830083 ⟨3,4,false,p2166,b2166⟩ .empty .empty) (.node 1770362325 ⟨3,4,false,p2424,b2424⟩ .empty .empty))))
theorem b1480 : SubtreeBound4 4 4 false p1480 :=
  checkPartition4_sound d1480 _ _ _ _ (by decide +kernel)
noncomputable def p2553 : PartialMachine 4 := unpackPartial4 55428867
noncomputable def d2553 : SubtreeDB4 := (.node 55539999 ⟨3,3,false,p3042,b3042⟩ (.node 55493694 ⟨3,3,false,p2750,b2750⟩ (.node 55465911 ⟨3,3,false,p2636,b2636⟩ (.node 55456650 ⟨3,3,false,p2635,b2635⟩ (.node 55447389 ⟨3,3,false,p2554,b2554⟩ .empty .empty) .empty) (.node 55475172 ⟨3,4,false,p2637,b2637⟩ .empty .empty)) (.node 55512216 ⟨3,3,false,p2832,b2832⟩ (.node 55502955 ⟨3,3,false,p2751,b2751⟩ .empty .empty) (.node 55521477 ⟨3,4,false,p2833,b2833⟩ .empty .empty))) (.node 55586304 ⟨3,3,false,p3270,b3270⟩ (.node 55558521 ⟨3,3,false,p3124,b3124⟩ (.node 55549260 ⟨3,3,false,p3123,b3123⟩ .empty .empty) (.node 55567782 ⟨3,4,false,p3125,b3125⟩ .empty .empty)) (.node 55604826 ⟨3,3,false,p3352,b3352⟩ (.node 55595565 ⟨3,3,false,p3351,b3351⟩ .empty .empty) (.node 55614087 ⟨3,4,false,p3433,b3433⟩ .empty .empty))))
theorem b2553 : SubtreeBound4 4 3 false p2553 :=
  checkPartition4_sound d2553 _ _ _ _ (by decide +kernel)
noncomputable def p3692 : PartialMachine 4 := unpackPartial4 56012310
noncomputable def d3692 : SubtreeDB4 := (.node 1085205762 ⟨3,4,false,p3941,b3941⟩ (.node 656375157 ⟨3,4,false,p3697,b3697⟩ (.node 399076794 ⟨3,4,false,p3695,b3695⟩ (.node 313310673 ⟨3,4,false,p3694,b3694⟩ (.node 227544552 ⟨3,4,false,p3693,b3693⟩ .empty .empty) .empty) (.node 484842915 ⟨3,4,false,p3696,b3696⟩ .empty .empty)) (.node 827907399 ⟨3,4,false,p3859,b3859⟩ (.node 742141278 ⟨3,4,false,p3778,b3778⟩ .empty .empty) (.node 913673520 ⟨3,4,false,p3860,b3860⟩ .empty .empty))) (.node 1514036367 ⟨3,4,false,p4105,b4105⟩ (.node 1256738004 ⟨3,4,false,p4103,b4103⟩ (.node 1170971883 ⟨3,4,false,p4102,b4102⟩ .empty .empty) (.node 1342504125 ⟨3,4,false,p4104,b4104⟩ .empty .empty)) (.node 1685568609 ⟨3,4,false,p4475,b4475⟩ (.node 1599802488 ⟨3,4,false,p4330,b4330⟩ .empty .empty) (.node 1771334730 ⟨3,4,false,p4588,b4588⟩ .empty .empty))))
theorem b3692 : SubtreeBound4 4 4 false p3692 :=
  checkPartition4_sound d3692 _ _ _ _ (by decide +kernel)
noncomputable def p4765 : PartialMachine 4 := unpackPartial4 56401272
noncomputable def d4765 : SubtreeDB4 := (.node 56512404 ⟨3,3,false,p5334,b5334⟩ (.node 56466099 ⟨3,3,false,p5042,b5042⟩ (.node 56438316 ⟨3,3,false,p4848,b4848⟩ (.node 56429055 ⟨3,3,false,p4847,b4847⟩ (.node 56419794 ⟨3,3,false,p4766,b4766⟩ .empty .empty) .empty) (.node 56447577 ⟨3,4,false,p4849,b4849⟩ .empty .empty)) (.node 56484621 ⟨3,3,false,p5124,b5124⟩ (.node 56475360 ⟨3,3,false,p5123,b5123⟩ .empty .empty) (.node 56493882 ⟨3,4,false,p5125,b5125⟩ .empty .empty))) (.node 56558709 ⟨3,3,false,p5706,b5706⟩ (.node 56530926 ⟨3,3,false,p5416,b5416⟩ (.node 56521665 ⟨3,3,false,p5415,b5415⟩ .empty .empty) (.node 56540187 ⟨3,4,false,p5497,b5497⟩ .empty .empty)) (.node 56577231 ⟨3,3,false,p5788,b5788⟩ (.node 56567970 ⟨3,3,false,p5787,b5787⟩ .empty .empty) (.node 56586492 ⟨3,4,false,p5789,b5789⟩ .empty .empty))))
theorem b4765 : SubtreeBound4 4 3 false p4765 :=
  checkPartition4_sound d4765 _ _ _ _ (by decide +kernel)
noncomputable def p6015 : PartialMachine 4 := unpackPartial4 56790234
noncomputable def d6015 : SubtreeDB4 := (.node 56901366 ⟨3,3,false,p6392,b6392⟩ (.node 56855061 ⟨3,3,false,p6212,b6212⟩ (.node 56827278 ⟨3,3,false,p6098,b6098⟩ (.node 56818017 ⟨3,3,false,p6097,b6097⟩ (.node 56808756 ⟨3,3,false,p6016,b6016⟩ .empty .empty) .empty) (.node 56836539 ⟨3,4,false,p6099,b6099⟩ .empty .empty)) (.node 56873583 ⟨3,3,false,p6294,b6294⟩ (.node 56864322 ⟨3,3,false,p6293,b6293⟩ .empty .empty) (.node 56882844 ⟨3,4,false,p6295,b6295⟩ .empty .empty))) (.node 56947671 ⟨3,3,false,p6652,b6652⟩ (.node 56919888 ⟨3,3,false,p6474,b6474⟩ (.node 56910627 ⟨3,3,false,p6473,b6473⟩ .empty .empty) (.node 56929149 ⟨3,4,false,p6475,b6475⟩ .empty .empty)) (.node 56966193 ⟨3,3,false,p6734,b6734⟩ (.node 56956932 ⟨3,3,false,p6733,b6733⟩ .empty .empty) (.node 56975454 ⟨3,4,false,p6735,b6735⟩ .empty .empty))))
theorem b6015 : SubtreeBound4 4 3 false p6015 :=
  checkPartition4_sound d6015 _ _ _ _ (by decide +kernel)
noncomputable def p6880 : PartialMachine 4 := unpackPartial4 56984715
noncomputable def d6880 : SubtreeDB4 := (.node 1086178167 ⟨3,4,false,p7433,b7433⟩ (.node 657347562 ⟨3,4,false,p7157,b7157⟩ (.node 400049199 ⟨3,4,false,p7091,b7091⟩ (.node 314283078 ⟨3,4,false,p6994,b6994⟩ (.node 228516957 ⟨3,4,false,p6881,b6881⟩ .empty .empty) .empty) (.node 485815320 ⟨3,4,false,p7092,b7092⟩ .empty .empty)) (.node 828879804 ⟨3,4,false,p7351,b7351⟩ (.node 743113683 ⟨3,4,false,p7286,b7286⟩ .empty .empty) (.node 914645925 ⟨3,4,false,p7352,b7352⟩ .empty .empty))) (.node 1515008772 ⟨3,4,false,p7837,b7837⟩ (.node 1257710409 ⟨3,4,false,p7723,b7723⟩ (.node 1171944288 ⟨3,4,false,p7610,b7610⟩ .empty .empty) (.node 1343476530 ⟨3,4,false,p7724,b7724⟩ .empty .empty)) (.node 1686541014 ⟨3,4,false,p8255,b8255⟩ (.node 1600774893 ⟨3,4,false,p8094,b8094⟩ .empty .empty) (.node 1772307135 ⟨3,4,false,p8400,b8400⟩ .empty .empty))))
theorem b6880 : SubtreeBound4 4 4 false p6880 :=
  checkPartition4_sound d6880 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part118
