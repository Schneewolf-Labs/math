import SchneewolfMath.BusyBeaver.BB4.Part135Join000
import SchneewolfMath.BusyBeaver.BB4.Part135Join001
import SchneewolfMath.BusyBeaver.BB4.Part135Join002
import SchneewolfMath.BusyBeaver.BB4.Part135Join003
import SchneewolfMath.BusyBeaver.BB4.Part135Tree000
import SchneewolfMath.BusyBeaver.BB4.Part135Tree001
import SchneewolfMath.BusyBeaver.BB4.Part135Tree003
import SchneewolfMath.BusyBeaver.BB4.Part135Tree004
import SchneewolfMath.BusyBeaver.BB4.Part135Tree005
import SchneewolfMath.BusyBeaver.BB4.Part135Tree006
import SchneewolfMath.BusyBeaver.BB4.Part135Tree008
import SchneewolfMath.BusyBeaver.BB4.Part135Tree011
import SchneewolfMath.BusyBeaver.BB4.Part135Tree012
import SchneewolfMath.BusyBeaver.BB4.Part135Tree014
import SchneewolfMath.BusyBeaver.BB4.Part135Tree016
import SchneewolfMath.BusyBeaver.BB4.Part135Tree017
import SchneewolfMath.BusyBeaver.BB4.Part135Tree018
import SchneewolfMath.BusyBeaver.BB4.Part135Tree019
import SchneewolfMath.BusyBeaver.BB4.Part135Tree020
import SchneewolfMath.BusyBeaver.BB4.Part135Tree021
import SchneewolfMath.BusyBeaver.BB4.Part135Tree022
import SchneewolfMath.BusyBeaver.BB4.Part135Tree023
import SchneewolfMath.BusyBeaver.BB4.Part135Tree025
import SchneewolfMath.BusyBeaver.BB4.Part135Tree026
import SchneewolfMath.BusyBeaver.BB4.Part135Tree027
import SchneewolfMath.BusyBeaver.BB4.Part135Tree029
import SchneewolfMath.BusyBeaver.BB4.Part135Tree037
import SchneewolfMath.BusyBeaver.BB4.Part135Tree038
import SchneewolfMath.BusyBeaver.BB4.Part135Tree039
import SchneewolfMath.BusyBeaver.BB4.Part135Tree042
import SchneewolfMath.BusyBeaver.BB4.Part135Tree043
import SchneewolfMath.BusyBeaver.BB4.Part135Tree044
import SchneewolfMath.BusyBeaver.BB4.Part135Tree047
import SchneewolfMath.BusyBeaver.BB4.Part135Tree048
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part135
noncomputable def p1 : PartialMachine 4 := unpackPartial4 2356281
noncomputable def d1 : SubtreeDB4 := (.node 2356533 ⟨3,3,false,p410,b410⟩ (.node 2356428 ⟨3,3,false,p294,b294⟩ (.node 2356365 ⟨3,3,false,p4,b4⟩ (.node 2356344 ⟨3,3,false,p3,b3⟩ (.node 2356323 ⟨3,3,false,p2,b2⟩ .empty .empty) .empty) (.node 2356386 ⟨3,4,false,p85,b85⟩ .empty .empty)) (.node 2356470 ⟨3,3,false,p296,b296⟩ (.node 2356449 ⟨3,3,false,p295,b295⟩ .empty .empty) (.node 2356491 ⟨3,4,false,p297,b297⟩ .empty .empty))) (.node 2356638 ⟨3,3,false,p814,b814⟩ (.node 2356575 ⟨3,3,false,p492,b492⟩ (.node 2356554 ⟨3,3,false,p411,b411⟩ .empty .empty) (.node 2356596 ⟨3,4,false,p573,b573⟩ .empty .empty)) (.node 2356680 ⟨3,3,false,p816,b816⟩ (.node 2356659 ⟨3,3,false,p815,b815⟩ .empty .empty) (.node 2356701 ⟨3,4,false,p897,b897⟩ .empty .empty))))
theorem b1 : SubtreeBound4 4 3 false p1 :=
  checkPartition4_sound d1 _ _ _ _ (by decide +kernel)
noncomputable def p1027 : PartialMachine 4 := unpackPartial4 2374803
noncomputable def d1027 : SubtreeDB4 := (.node 51384015 ⟨3,3,false,p1420,b1420⟩ (.node 30963510 ⟨3,3,false,p1320,b1320⟩ (.node 18711207 ⟨3,3,false,p1110,b1110⟩ (.node 14627106 ⟨3,3,false,p1109,b1109⟩ (.node 10543005 ⟨3,3,false,p1028,b1028⟩ .empty .empty) .empty) (.node 22795308 ⟨3,4,false,p1111,b1111⟩ .empty .empty)) (.node 39131712 ⟨3,3,false,p1322,b1322⟩ (.node 35047611 ⟨3,3,false,p1321,b1321⟩ .empty .empty) (.node 43215813 ⟨3,4,false,p1323,b1323⟩ .empty .empty))) (.node 71804520 ⟨3,3,false,p1760,b1760⟩ (.node 59552217 ⟨3,3,false,p1502,b1502⟩ (.node 55468116 ⟨3,3,false,p1501,b1501⟩ .empty .empty) (.node 63636318 ⟨3,4,false,p1503,b1503⟩ .empty .empty)) (.node 79972722 ⟨3,3,false,p1762,b1762⟩ (.node 75888621 ⟨3,3,false,p1761,b1761⟩ .empty .empty) (.node 84056823 ⟨3,4,false,p1843,b1843⟩ .empty .empty))))
theorem b1027 : SubtreeBound4 4 3 false p1027 :=
  checkPartition4_sound d1027 _ _ _ _ (by decide +kernel)
noncomputable def p1956 : PartialMachine 4 := unpackPartial4 2384064
noncomputable def d1956 : SubtreeDB4 := (.node 21615446556 ⟨3,4,false,p2349,b2349⟩ (.node 12610003851 ⟨3,4,false,p2265,b2265⟩ (.node 7206738228 ⟨3,4,false,p2119,b2119⟩ (.node 5405649687 ⟨3,4,false,p2070,b2070⟩ (.node 3604561146 ⟨3,4,false,p1957,b1957⟩ .empty .empty) .empty) (.node 9007826769 ⟨3,4,false,p2216,b2216⟩ .empty .empty)) (.node 16212180933 ⟨3,4,false,p2267,b2267⟩ (.node 14411092392 ⟨3,4,false,p2266,b2266⟩ .empty .empty) (.node 18013269474 ⟨3,4,false,p2268,b2268⟩ .empty .empty))) (.node 30620889261 ⟨3,4,false,p2945,b2945⟩ (.node 25217623638 ⟨3,4,false,p2687,b2687⟩ (.node 23416535097 ⟨3,4,false,p2478,b2478⟩ .empty .empty) (.node 27018712179 ⟨3,4,false,p2816,b2816⟩ .empty .empty)) (.node 34223066343 ⟨3,4,false,p2947,b2947⟩ (.node 32421977802 ⟨3,4,false,p2946,b2946⟩ .empty .empty) (.node 36024154884 ⟨3,4,false,p3108,b3108⟩ .empty .empty))))
theorem b1956 : SubtreeBound4 4 4 false p1956 :=
  checkPartition4_sound d1956 _ _ _ _ (by decide +kernel)
noncomputable def p3224 : PartialMachine 4 := unpackPartial4 2430369
noncomputable def d3224 : SubtreeDB4 := (.node 1031623821 ⟨3,4,false,p3553,b3553⟩ (.node 602793216 ⟨3,4,false,p3549,b3549⟩ (.node 345494853 ⟨3,4,false,p3227,b3227⟩ (.node 259728732 ⟨3,4,false,p3226,b3226⟩ (.node 173962611 ⟨3,4,false,p3225,b3225⟩ .empty .empty) .empty) (.node 431260974 ⟨3,4,false,p3436,b3436⟩ .empty .empty)) (.node 774325458 ⟨3,4,false,p3551,b3551⟩ (.node 688559337 ⟨3,4,false,p3550,b3550⟩ .empty .empty) (.node 860091579 ⟨3,4,false,p3552,b3552⟩ .empty .empty))) (.node 1460454426 ⟨3,4,false,p4069,b4069⟩ (.node 1203156063 ⟨3,4,false,p3667,b3667⟩ (.node 1117389942 ⟨3,4,false,p3554,b3554⟩ .empty .empty) (.node 1288922184 ⟨3,4,false,p3908,b3908⟩ .empty .empty)) (.node 1631986668 ⟨3,4,false,p4071,b4071⟩ (.node 1546220547 ⟨3,4,false,p4070,b4070⟩ .empty .empty) (.node 1717752789 ⟨3,4,false,p4280,b4280⟩ .empty .empty))))
theorem b3224 : SubtreeBound4 4 4 false p3224 :=
  checkPartition4_sound d3224 _ _ _ _ (by decide +kernel)
noncomputable def p4281 : PartialMachine 4 := unpackPartial4 2448891
noncomputable def d4281 : SubtreeDB4 := (.node 2449143 ⟨3,3,false,p4786,b4786⟩ (.node 2449038 ⟨3,3,false,p4606,b4606⟩ (.node 2448975 ⟨3,3,false,p4284,b4284⟩ (.node 2448954 ⟨3,3,false,p4283,b4283⟩ (.node 2448933 ⟨3,3,false,p4282,b4282⟩ .empty .empty) .empty) (.node 2448996 ⟨3,4,false,p4365,b4365⟩ .empty .empty)) (.node 2449080 ⟨3,3,false,p4608,b4608⟩ (.node 2449059 ⟨3,3,false,p4607,b4607⟩ .empty .empty) (.node 2449101 ⟨3,4,false,p4689,b4689⟩ .empty .empty))) (.node 2449248 ⟨3,3,false,p5206,b5206⟩ (.node 2449185 ⟨3,3,false,p4868,b4868⟩ (.node 2449164 ⟨3,3,false,p4787,b4787⟩ .empty .empty) (.node 2449206 ⟨3,4,false,p4949,b4949⟩ .empty .empty)) (.node 2449290 ⟨3,3,false,p5208,b5208⟩ (.node 2449269 ⟨3,3,false,p5207,b5207⟩ .empty .empty) (.node 2449311 ⟨3,4,false,p5289,b5289⟩ .empty .empty))))
theorem b4281 : SubtreeBound4 4 3 false p4281 :=
  checkPartition4_sound d4281 _ _ _ _ (by decide +kernel)
noncomputable def p5418 : PartialMachine 4 := unpackPartial4 2458152
noncomputable def d5418 : SubtreeDB4 := (.node 51467364 ⟨3,3,false,p5763,b5763⟩ (.node 31046859 ⟨3,3,false,p5487,b5487⟩ (.node 18794556 ⟨3,3,false,p5421,b5421⟩ (.node 14710455 ⟨3,3,false,p5420,b5420⟩ (.node 10626354 ⟨3,3,false,p5419,b5419⟩ .empty .empty) .empty) (.node 22878657 ⟨3,4,false,p5422,b5422⟩ .empty .empty)) (.node 39215061 ⟨3,3,false,p5569,b5569⟩ (.node 35130960 ⟨3,3,false,p5568,b5568⟩ .empty .empty) (.node 43299162 ⟨3,4,false,p5570,b5570⟩ .empty .empty))) (.node 71887869 ⟨3,3,false,p5879,b5879⟩ (.node 59635566 ⟨3,3,false,p5765,b5765⟩ (.node 55551465 ⟨3,3,false,p5764,b5764⟩ .empty .empty) (.node 63719667 ⟨3,4,false,p5766,b5766⟩ .empty .empty)) (.node 80056071 ⟨3,3,false,p5961,b5961⟩ (.node 75971970 ⟨3,3,false,p5960,b5960⟩ .empty .empty) (.node 84140172 ⟨3,4,false,p6042,b6042⟩ .empty .empty))))
theorem b5418 : SubtreeBound4 4 3 false p5418 :=
  checkPartition4_sound d5418 _ _ _ _ (by decide +kernel)
noncomputable def p6267 : PartialMachine 4 := unpackPartial4 2467413
noncomputable def d6267 : SubtreeDB4 := (.node 51476625 ⟨3,3,false,p6900,b6900⟩ (.node 31056120 ⟨3,3,false,p6592,b6592⟩ (.node 18803817 ⟨3,3,false,p6350,b6350⟩ (.node 14719716 ⟨3,3,false,p6349,b6349⟩ (.node 10635615 ⟨3,3,false,p6268,b6268⟩ .empty .empty) .empty) (.node 22887918 ⟨3,4,false,p6351,b6351⟩ .empty .empty)) (.node 39224322 ⟨3,3,false,p6754,b6754⟩ (.node 35140221 ⟨3,3,false,p6673,b6673⟩ .empty .empty) (.node 43308423 ⟨3,4,false,p6755,b6755⟩ .empty .empty))) (.node 71897130 ⟨3,3,false,p7240,b7240⟩ (.node 59644827 ⟨3,3,false,p6982,b6982⟩ (.node 55560726 ⟨3,3,false,p6981,b6981⟩ .empty .empty) (.node 63728928 ⟨3,4,false,p6983,b6983⟩ .empty .empty)) (.node 80065332 ⟨3,3,false,p7322,b7322⟩ (.node 75981231 ⟨3,3,false,p7321,b7321⟩ .empty .empty) (.node 84149433 ⟨3,4,false,p7403,b7403⟩ .empty .empty))))
theorem b6267 : SubtreeBound4 4 3 false p6267 :=
  checkPartition4_sound d6267 _ _ _ _ (by decide +kernel)
noncomputable def p7548 : PartialMachine 4 := unpackPartial4 2476674
noncomputable def d7548 : SubtreeDB4 := (.node 21615539166 ⟨3,4,false,p8565,b8565⟩ (.node 12610096461 ⟨3,4,false,p8097,b8097⟩ (.node 7206830838 ⟨3,4,false,p7903,b7903⟩ (.node 5405742297 ⟨3,4,false,p7790,b7790⟩ (.node 3604653756 ⟨3,4,false,p7549,b7549⟩ .empty .empty) .empty) (.node 9007919379 ⟨3,4,false,p8000,b8000⟩ .empty .empty)) (.node 16212273543 ⟨3,4,false,p8387,b8387⟩ (.node 14411185002 ⟨3,4,false,p8210,b8210⟩ .empty .empty) (.node 18013362084 ⟨3,4,false,p8516,b8516⟩ .empty .empty))) (.node 30620981871 ⟨3,4,false,p9145,b9145⟩ (.node 25217716248 ⟨3,4,false,p8903,b8903⟩ (.node 23416627707 ⟨3,4,false,p8694,b8694⟩ .empty .empty) (.node 27018804789 ⟨3,4,false,p9032,b9032⟩ .empty .empty)) (.node 34223158953 ⟨3,4,false,p9275,b9275⟩ (.node 32422070412 ⟨3,4,false,p9274,b9274⟩ .empty .empty) (.node 36024247494 ⟨3,4,false,p9420,b9420⟩ .empty .empty))))
theorem b7548 : SubtreeBound4 4 4 false p7548 :=
  checkPartition4_sound d7548 _ _ _ _ (by decide +kernel)
noncomputable def p9519 : PartialMachine 4 := unpackPartial4 2513718
noncomputable def d9519 : SubtreeDB4 := (.node 2513970 ⟨3,3,false,p10120,b10120⟩ (.node 2513865 ⟨3,3,false,p9924,b9924⟩ (.node 2513802 ⟨3,3,false,p9602,b9602⟩ (.node 2513781 ⟨3,3,false,p9521,b9521⟩ (.node 2513760 ⟨3,3,false,p9520,b9520⟩ .empty .empty) .empty) (.node 2513823 ⟨3,4,false,p9683,b9683⟩ .empty .empty)) (.node 2513907 ⟨3,3,false,p9926,b9926⟩ (.node 2513886 ⟨3,3,false,p9925,b9925⟩ .empty .empty) (.node 2513928 ⟨3,4,false,p10007,b10007⟩ .empty .empty))) (.node 2514075 ⟨3,3,false,p10620,b10620⟩ (.node 2514012 ⟨3,3,false,p10282,b10282⟩ (.node 2513991 ⟨3,3,false,p10201,b10201⟩ .empty .empty) (.node 2514033 ⟨3,4,false,p10363,b10363⟩ .empty .empty)) (.node 2514117 ⟨3,3,false,p10622,b10622⟩ (.node 2514096 ⟨3,3,false,p10621,b10621⟩ .empty .empty) (.node 2514138 ⟨3,4,false,p10703,b10703⟩ .empty .empty))))
theorem b9519 : SubtreeBound4 4 3 false p9519 :=
  checkPartition4_sound d9519 _ _ _ _ (by decide +kernel)
noncomputable def p10848 : PartialMachine 4 := unpackPartial4 2522979
noncomputable def d10848 : SubtreeDB4 := (.node 1031716431 ⟨3,4,false,p11225,b11225⟩ (.node 602885826 ⟨3,4,false,p11221,b11221⟩ (.node 345587463 ⟨3,4,false,p10979,b10979⟩ (.node 259821342 ⟨3,4,false,p10978,b10978⟩ (.node 174055221 ⟨3,4,false,p10849,b10849⟩ .empty .empty) .empty) (.node 431353584 ⟨3,4,false,p11124,b11124⟩ .empty .empty)) (.node 774418068 ⟨3,4,false,p11223,b11223⟩ (.node 688651947 ⟨3,4,false,p11222,b11222⟩ .empty .empty) (.node 860184189 ⟨3,4,false,p11224,b11224⟩ .empty .empty))) (.node 1460547036 ⟨3,4,false,p11917,b11917⟩ (.node 1203248673 ⟨3,4,false,p11563,b11563⟩ (.node 1117482552 ⟨3,4,false,p11418,b11418⟩ .empty .empty) (.node 1289014794 ⟨3,4,false,p11772,b11772⟩ .empty .empty)) (.node 1632079278 ⟨3,4,false,p11919,b11919⟩ (.node 1546313157 ⟨3,4,false,p11918,b11918⟩ .empty .empty) (.node 1717845399 ⟨3,4,false,p12112,b12112⟩ .empty .empty))))
theorem b10848 : SubtreeBound4 4 4 false p10848 :=
  checkPartition4_sound d10848 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part135
