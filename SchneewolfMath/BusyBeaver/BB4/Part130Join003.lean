import SchneewolfMath.BusyBeaver.BB4.Part130Join000
import SchneewolfMath.BusyBeaver.BB4.Part130Join001
import SchneewolfMath.BusyBeaver.BB4.Part130Join002
import SchneewolfMath.BusyBeaver.BB4.Part130Tree000
import SchneewolfMath.BusyBeaver.BB4.Part130Tree001
import SchneewolfMath.BusyBeaver.BB4.Part130Tree002
import SchneewolfMath.BusyBeaver.BB4.Part130Tree003
import SchneewolfMath.BusyBeaver.BB4.Part130Tree004
import SchneewolfMath.BusyBeaver.BB4.Part130Tree007
import SchneewolfMath.BusyBeaver.BB4.Part130Tree012
import SchneewolfMath.BusyBeaver.BB4.Part130Tree019
import SchneewolfMath.BusyBeaver.BB4.Part130Tree020
import SchneewolfMath.BusyBeaver.BB4.Part130Tree021
import SchneewolfMath.BusyBeaver.BB4.Part130Tree022
import SchneewolfMath.BusyBeaver.BB4.Part130Tree024
import SchneewolfMath.BusyBeaver.BB4.Part130Tree026
import SchneewolfMath.BusyBeaver.BB4.Part130Tree027
import SchneewolfMath.BusyBeaver.BB4.Part130Tree028
import SchneewolfMath.BusyBeaver.BB4.Part130Tree031
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part130
noncomputable def p1 : PartialMachine 4 := unpackPartial4 172508634
noncomputable def d1 : SubtreeDB4 := (.node 172508886 ⟨3,4,false,p10,b10⟩ (.node 172508781 ⟨3,4,false,p6,b6⟩ (.node 172508718 ⟨3,4,false,p4,b4⟩ (.node 172508697 ⟨3,4,false,p3,b3⟩ (.node 172508676 ⟨3,4,false,p2,b2⟩ .empty .empty) .empty) (.node 172508739 ⟨3,4,false,p5,b5⟩ .empty .empty)) (.node 172508823 ⟨3,4,false,p8,b8⟩ (.node 172508802 ⟨3,4,false,p7,b7⟩ .empty .empty) (.node 172508844 ⟨3,4,false,p9,b9⟩ .empty .empty))) (.node 172508991 ⟨3,4,false,p350,b350⟩ (.node 172508928 ⟨3,4,false,p220,b220⟩ (.node 172508907 ⟨3,4,false,p155,b155⟩ .empty .empty) (.node 172508949 ⟨3,4,false,p221,b221⟩ .empty .empty)) (.node 172509033 ⟨3,4,false,p352,b352⟩ (.node 172509012 ⟨3,4,false,p351,b351⟩ .empty .empty) (.node 172509054 ⟨3,4,false,p417,b417⟩ .empty .empty))))
theorem b1 : SubtreeBound4 4 4 false p1 :=
  checkPartition4_sound d1 _ _ _ _ (by decide +kernel)
noncomputable def p418 : PartialMachine 4 := unpackPartial4 258274755
noncomputable def d418 : SubtreeDB4 := (.node 258385887 ⟨3,4,false,p427,b427⟩ (.node 258339582 ⟨3,4,false,p423,b423⟩ (.node 258311799 ⟨3,4,false,p421,b421⟩ (.node 258302538 ⟨3,4,false,p420,b420⟩ (.node 258293277 ⟨3,4,false,p419,b419⟩ .empty .empty) .empty) (.node 258321060 ⟨3,4,false,p422,b422⟩ .empty .empty)) (.node 258358104 ⟨3,4,false,p425,b425⟩ (.node 258348843 ⟨3,4,false,p424,b424⟩ .empty .empty) (.node 258367365 ⟨3,4,false,p426,b426⟩ .empty .empty))) (.node 258432192 ⟨3,4,false,p591,b591⟩ (.node 258404409 ⟨3,4,false,p589,b589⟩ (.node 258395148 ⟨3,4,false,p540,b540⟩ .empty .empty) (.node 258413670 ⟨3,4,false,p590,b590⟩ .empty .empty)) (.node 258450714 ⟨3,4,false,p593,b593⟩ (.node 258441453 ⟨3,4,false,p592,b592⟩ .empty .empty) (.node 258459975 ⟨3,4,false,p642,b642⟩ .empty .empty))))
theorem b418 : SubtreeBound4 4 4 false p418 :=
  checkPartition4_sound d418 _ _ _ _ (by decide +kernel)
noncomputable def p643 : PartialMachine 4 := unpackPartial4 344040876
noncomputable def d643 : SubtreeDB4 := (.node 393050088 ⟨3,4,false,p652,b652⟩ (.node 372629583 ⟨3,4,false,p648,b648⟩ (.node 360377280 ⟨3,4,false,p646,b646⟩ (.node 356293179 ⟨3,4,false,p645,b645⟩ (.node 352209078 ⟨3,4,false,p644,b644⟩ .empty .empty) .empty) (.node 364461381 ⟨3,4,false,p647,b647⟩ .empty .empty)) (.node 380797785 ⟨3,4,false,p650,b650⟩ (.node 376713684 ⟨3,4,false,p649,b649⟩ .empty .empty) (.node 384881886 ⟨3,4,false,p651,b651⟩ .empty .empty))) (.node 413470593 ⟨3,4,false,p832,b832⟩ (.node 401218290 ⟨3,4,false,p830,b830⟩ (.node 397134189 ⟨3,4,false,p829,b829⟩ .empty .empty) (.node 405302391 ⟨3,4,false,p831,b831⟩ .empty .empty)) (.node 421638795 ⟨3,4,false,p834,b834⟩ (.node 417554694 ⟨3,4,false,p833,b833⟩ .empty .empty) (.node 425722896 ⟨3,4,false,p867,b867⟩ .empty .empty))))
theorem b643 : SubtreeBound4 4 4 false p643 :=
  checkPartition4_sound d643 _ _ _ _ (by decide +kernel)
noncomputable def p868 : PartialMachine 4 := unpackPartial4 429806997
noncomputable def d868 : SubtreeDB4 := (.node 22042869489 ⟨3,4,false,p877,b877⟩ (.node 13037426784 ⟨3,4,false,p873,b873⟩ (.node 7634161161 ⟨3,4,false,p871,b871⟩ (.node 5833072620 ⟨3,4,false,p870,b870⟩ (.node 4031984079 ⟨3,4,false,p869,b869⟩ .empty .empty) .empty) (.node 9435249702 ⟨3,4,false,p872,b872⟩ .empty .empty)) (.node 16639603866 ⟨3,4,false,p875,b875⟩ (.node 14838515325 ⟨3,4,false,p874,b874⟩ .empty .empty) (.node 18440692407 ⟨3,4,false,p876,b876⟩ .empty .empty))) (.node 31048312194 ⟨3,4,false,p1089,b1089⟩ (.node 25645046571 ⟨3,4,false,p1087,b1087⟩ (.node 23843958030 ⟨3,4,false,p1038,b1038⟩ .empty .empty) (.node 27446135112 ⟨3,4,false,p1088,b1088⟩ .empty .empty)) (.node 34650489276 ⟨3,4,false,p1091,b1091⟩ (.node 32849400735 ⟨3,4,false,p1090,b1090⟩ .empty .empty) (.node 36451577817 ⟨3,4,false,p1092,b1092⟩ .empty .empty))))
theorem b868 : SubtreeBound4 4 4 false p868 :=
  checkPartition4_sound d868 _ _ _ _ (by decide +kernel)
noncomputable def p1097 : PartialMachine 4 := unpackPartial4 1030169844
noncomputable def d1097 : SubtreeDB4 := (.node 1030170096 ⟨3,4,false,p2274,b2274⟩ (.node 1030169991 ⟨3,4,false,p1806,b1806⟩ (.node 1030169928 ⟨3,4,false,p1404,b1404⟩ (.node 1030169907 ⟨3,4,false,p1243,b1243⟩ (.node 1030169886 ⟨3,4,false,p1098,b1098⟩ .empty .empty) .empty) (.node 1030169949 ⟨3,4,false,p1613,b1613⟩ .empty .empty)) (.node 1030170033 ⟨3,4,false,p1920,b1920⟩ (.node 1030170012 ⟨3,4,false,p1807,b1807⟩ .empty .empty) (.node 1030170054 ⟨3,4,false,p2097,b2097⟩ .empty .empty))) (.node 1030170201 ⟨3,4,false,p3078,b3078⟩ (.node 1030170138 ⟨3,4,false,p2676,b2676⟩ (.node 1030170117 ⟨3,4,false,p2435,b2435⟩ .empty .empty) (.node 1030170159 ⟨3,4,false,p2885,b2885⟩ .empty .empty)) (.node 1030170243 ⟨3,4,false,p3192,b3192⟩ (.node 1030170222 ⟨3,4,false,p3079,b3079⟩ .empty .empty) (.node 1030170264 ⟨3,4,false,p3369,b3369⟩ .empty .empty))))
theorem b1097 : SubtreeBound4 4 4 false p1097 :=
  checkPartition4_sound d1097 _ _ _ _ (by decide +kernel)
noncomputable def p3514 : PartialMachine 4 := unpackPartial4 1115935965
noncomputable def d3514 : SubtreeDB4 := (.node 1116047097 ⟨3,4,false,p4243,b4243⟩ (.node 1116000792 ⟨3,4,false,p3823,b3823⟩ (.node 1115973009 ⟨3,4,false,p3677,b3677⟩ (.node 1115963748 ⟨3,4,false,p3628,b3628⟩ (.node 1115954487 ⟨3,4,false,p3515,b3515⟩ .empty .empty) .empty) (.node 1115982270 ⟨3,4,false,p3726,b3726⟩ .empty .empty)) (.node 1116019314 ⟨3,4,false,p4033,b4033⟩ (.node 1116010053 ⟨3,4,false,p4000,b4000⟩ .empty .empty) (.node 1116028575 ⟨3,4,false,p4066,b4066⟩ .empty .empty))) (.node 1116093402 ⟨3,4,false,p4759,b4759⟩ (.node 1116065619 ⟨3,4,false,p4533,b4533⟩ (.node 1116056358 ⟨3,4,false,p4436,b4436⟩ .empty .empty) (.node 1116074880 ⟨3,4,false,p4614,b4614⟩ .empty .empty)) (.node 1116111924 ⟨3,4,false,p4889,b4889⟩ (.node 1116102663 ⟨3,4,false,p4888,b4888⟩ .empty .empty) (.node 1116121185 ⟨3,4,false,p5002,b5002⟩ .empty .empty))))
theorem b3514 : SubtreeBound4 4 4 false p3514 :=
  checkPartition4_sound d3514 _ _ _ _ (by decide +kernel)
noncomputable def p5147 : PartialMachine 4 := unpackPartial4 1201702086
noncomputable def d5147 : SubtreeDB4 := (.node 1250711298 ⟨3,4,false,p5364,b5364⟩ (.node 1230290793 ⟨3,4,false,p5232,b5232⟩ (.node 1218038490 ⟨3,4,false,p5230,b5230⟩ (.node 1213954389 ⟨3,4,false,p5229,b5229⟩ (.node 1209870288 ⟨3,4,false,p5148,b5148⟩ .empty .empty) .empty) (.node 1222122591 ⟨3,4,false,p5231,b5231⟩ .empty .empty)) (.node 1238458995 ⟨3,4,false,p5330,b5330⟩ (.node 1234374894 ⟨3,4,false,p5281,b5281⟩ .empty .empty) (.node 1242543096 ⟨3,4,false,p5331,b5331⟩ .empty .empty))) (.node 1271131803 ⟨3,4,false,p5576,b5576⟩ (.node 1258879500 ⟨3,4,false,p5574,b5574⟩ (.node 1254795399 ⟨3,4,false,p5573,b5573⟩ .empty .empty) (.node 1262963601 ⟨3,4,false,p5575,b5575⟩ .empty .empty)) (.node 1279300005 ⟨3,4,false,p5850,b5850⟩ (.node 1275215904 ⟨3,4,false,p5721,b5721⟩ .empty .empty) (.node 1283384106 ⟨3,4,false,p5931,b5931⟩ .empty .empty))))
theorem b5147 : SubtreeBound4 4 4 false p5147 :=
  checkPartition4_sound d5147 _ _ _ _ (by decide +kernel)
noncomputable def p6012 : PartialMachine 4 := unpackPartial4 1287468207
noncomputable def d6012 : SubtreeDB4 := (.node 22900530699 ⟨3,4,false,p6245,b6245⟩ (.node 13895087994 ⟨3,4,false,p6113,b6113⟩ (.node 8491822371 ⟨3,4,false,p6111,b6111⟩ (.node 6690733830 ⟨3,4,false,p6110,b6110⟩ (.node 4889645289 ⟨3,4,false,p6013,b6013⟩ .empty .empty) .empty) (.node 10292910912 ⟨3,4,false,p6112,b6112⟩ .empty .empty)) (.node 17497265076 ⟨3,4,false,p6211,b6211⟩ (.node 15696176535 ⟨3,4,false,p6162,b6162⟩ .empty .empty) (.node 19298353617 ⟨3,4,false,p6244,b6244⟩ .empty .empty))) (.node 31905973404 ⟨3,4,false,p6601,b6601⟩ (.node 26502707781 ⟨3,4,false,p6599,b6599⟩ (.node 24701619240 ⟨3,4,false,p6454,b6454⟩ .empty .empty) (.node 28303796322 ⟨3,4,false,p6600,b6600⟩ .empty .empty)) (.node 35508150486 ⟨3,4,false,p6811,b6811⟩ (.node 33707061945 ⟨3,4,false,p6714,b6714⟩ .empty .empty) (.node 37309239027 ⟨3,4,false,p6908,b6908⟩ .empty .empty))))
theorem b6012 : SubtreeBound4 4 4 false p6012 :=
  checkPartition4_sound d6012 _ _ _ _ (by decide +kernel)
noncomputable def p6911 : PartialMachine 4 := unpackPartial4 1630532691
noncomputable def d6911 : SubtreeDB4 := (.node 23243595183 ⟨3,4,false,p7080,b7080⟩ (.node 14238152478 ⟨3,4,false,p7076,b7076⟩ (.node 8834886855 ⟨3,4,false,p7042,b7042⟩ (.node 7033798314 ⟨3,4,false,p6977,b6977⟩ (.node 5232709773 ⟨3,4,false,p6912,b6912⟩ .empty .empty) .empty) (.node 10635975396 ⟨3,4,false,p7075,b7075⟩ .empty .empty)) (.node 17840329560 ⟨3,4,false,p7078,b7078⟩ (.node 16039241019 ⟨3,4,false,p7077,b7077⟩ .empty .empty) (.node 19641418101 ⟨3,4,false,p7079,b7079⟩ .empty .empty))) (.node 32249037888 ⟨3,4,false,p7804,b7804⟩ (.node 26845772265 ⟨3,4,false,p7546,b7546⟩ (.node 25044683724 ⟨3,4,false,p7305,b7305⟩ .empty .empty) (.node 28646860806 ⟨3,4,false,p7659,b7659⟩ .empty .empty)) (.node 35851214970 ⟨3,4,false,p7806,b7806⟩ (.node 34050126429 ⟨3,4,false,p7805,b7805⟩ .empty .empty) (.node 37652303511 ⟨3,4,false,p7807,b7807⟩ .empty .empty))))
theorem b6911 : SubtreeBound4 4 4 false p6911 :=
  checkPartition4_sound d6911 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part130
