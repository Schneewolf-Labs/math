import SchneewolfMath.BusyBeaver.BB4.Part048Join000
import SchneewolfMath.BusyBeaver.BB4.Part048Join001
import SchneewolfMath.BusyBeaver.BB4.Part048Join002
import SchneewolfMath.BusyBeaver.BB4.Part048Join003
import SchneewolfMath.BusyBeaver.BB4.Part048Tree000
import SchneewolfMath.BusyBeaver.BB4.Part048Tree001
import SchneewolfMath.BusyBeaver.BB4.Part048Tree002
import SchneewolfMath.BusyBeaver.BB4.Part048Tree003
import SchneewolfMath.BusyBeaver.BB4.Part048Tree004
import SchneewolfMath.BusyBeaver.BB4.Part048Tree006
import SchneewolfMath.BusyBeaver.BB4.Part048Tree007
import SchneewolfMath.BusyBeaver.BB4.Part048Tree008
import SchneewolfMath.BusyBeaver.BB4.Part048Tree010
import SchneewolfMath.BusyBeaver.BB4.Part048Tree011
import SchneewolfMath.BusyBeaver.BB4.Part048Tree012
import SchneewolfMath.BusyBeaver.BB4.Part048Tree014
import SchneewolfMath.BusyBeaver.BB4.Part048Tree016
import SchneewolfMath.BusyBeaver.BB4.Part048Tree017
import SchneewolfMath.BusyBeaver.BB4.Part048Tree018
import SchneewolfMath.BusyBeaver.BB4.Part048Tree019
import SchneewolfMath.BusyBeaver.BB4.Part048Tree020
import SchneewolfMath.BusyBeaver.BB4.Part048Tree021
import SchneewolfMath.BusyBeaver.BB4.Part048Tree023
import SchneewolfMath.BusyBeaver.BB4.Part048Tree024
import SchneewolfMath.BusyBeaver.BB4.Part048Tree028
import SchneewolfMath.BusyBeaver.BB4.Part048Tree029
import SchneewolfMath.BusyBeaver.BB4.Part048Tree030
import SchneewolfMath.BusyBeaver.BB4.Part048Tree033
import SchneewolfMath.BusyBeaver.BB4.Part048Tree034
import SchneewolfMath.BusyBeaver.BB4.Part048Tree035
import SchneewolfMath.BusyBeaver.BB4.Part048Tree038
import SchneewolfMath.BusyBeaver.BB4.Part048Tree039
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part048
noncomputable def p1 : PartialMachine 4 := unpackPartial4 570221
noncomputable def d1 : SubtreeDB4 := (.node 570473 ⟨3,3,false,p122,b122⟩ (.node 570368 ⟨3,3,false,p54,b54⟩ (.node 570305 ⟨3,3,false,p4,b4⟩ (.node 570284 ⟨3,3,false,p3,b3⟩ (.node 570263 ⟨3,3,false,p2,b2⟩ .empty .empty) .empty) (.node 570326 ⟨3,4,false,p5,b5⟩ .empty .empty)) (.node 570410 ⟨3,3,false,p56,b56⟩ (.node 570389 ⟨3,3,false,p55,b55⟩ .empty .empty) (.node 570431 ⟨3,4,false,p57,b57⟩ .empty .empty))) (.node 570578 ⟨3,3,false,p462,b462⟩ (.node 570515 ⟨3,3,false,p204,b204⟩ (.node 570494 ⟨3,3,false,p123,b123⟩ .empty .empty) (.node 570536 ⟨3,4,false,p285,b285⟩ .empty .empty)) (.node 570620 ⟨3,3,false,p464,b464⟩ (.node 570599 ⟨3,3,false,p463,b463⟩ .empty .empty) (.node 570641 ⟨3,4,false,p465,b465⟩ .empty .empty))))
theorem b1 : SubtreeBound4 4 3 false p1 :=
  checkPartition4_sound d1 _ _ _ _ (by decide +kernel)
noncomputable def p595 : PartialMachine 4 := unpackPartial4 959183
noncomputable def d595 : SubtreeDB4 := (.node 49968395 ⟨3,3,false,p700,b700⟩ (.node 29547890 ⟨3,3,false,p648,b648⟩ (.node 17295587 ⟨3,3,false,p598,b598⟩ (.node 13211486 ⟨3,3,false,p597,b597⟩ (.node 9127385 ⟨3,3,false,p596,b596⟩ .empty .empty) .empty) (.node 21379688 ⟨3,4,false,p599,b599⟩ .empty .empty)) (.node 37716092 ⟨3,3,false,p650,b650⟩ (.node 33631991 ⟨3,3,false,p649,b649⟩ .empty .empty) (.node 41800193 ⟨3,4,false,p651,b651⟩ .empty .empty))) (.node 70388900 ⟨3,3,false,p864,b864⟩ (.node 58136597 ⟨3,3,false,p702,b702⟩ (.node 54052496 ⟨3,3,false,p701,b701⟩ .empty .empty) (.node 62220698 ⟨3,4,false,p703,b703⟩ .empty .empty)) (.node 78557102 ⟨3,3,false,p946,b946⟩ (.node 74473001 ⟨3,3,false,p865,b865⟩ .empty .empty) (.node 82641203 ⟨3,4,false,p947,b947⟩ .empty .empty))))
theorem b595 : SubtreeBound4 4 3 false p595 :=
  checkPartition4_sound d595 _ _ _ _ (by decide +kernel)
noncomputable def p1060 : PartialMachine 4 := unpackPartial4 1153664
noncomputable def d1060 : SubtreeDB4 := (.node 21614216156 ⟨3,4,false,p1261,b1261⟩ (.node 12608773451 ⟨3,4,false,p1161,b1161⟩ (.node 7205507828 ⟨3,4,false,p1063,b1063⟩ (.node 5404419287 ⟨3,4,false,p1062,b1062⟩ (.node 3603330746 ⟨3,4,false,p1061,b1061⟩ .empty .empty) .empty) (.node 9006596369 ⟨3,4,false,p1112,b1112⟩ .empty .empty)) (.node 16210950533 ⟨3,4,false,p1163,b1163⟩ (.node 14409861992 ⟨3,4,false,p1162,b1162⟩ .empty .empty) (.node 18012039074 ⟨3,4,false,p1212,b1212⟩ .empty .empty))) (.node 30619658861 ⟨3,4,false,p1665,b1665⟩ (.node 25216393238 ⟨3,4,false,p1439,b1439⟩ (.node 23415304697 ⟨3,4,false,p1262,b1262⟩ .empty .empty) (.node 27017481779 ⟨3,4,false,p1520,b1520⟩ .empty .empty)) (.node 34221835943 ⟨3,4,false,p1827,b1827⟩ (.node 32420747402 ⟨3,4,false,p1666,b1666⟩ .empty .empty) (.node 36022924484 ⟨3,4,false,p1828,b1828⟩ .empty .empty))))
theorem b1060 : SubtreeBound4 4 4 false p1060 :=
  checkPartition4_sound d1060 _ _ _ _ (by decide +kernel)
noncomputable def p1944 : PartialMachine 4 := unpackPartial4 2126069
noncomputable def d1944 : SubtreeDB4 := (.node 1031319521 ⟨3,4,false,p2193,b2193⟩ (.node 602488916 ⟨3,4,false,p2189,b2189⟩ (.node 345190553 ⟨3,4,false,p2139,b2139⟩ (.node 259424432 ⟨3,4,false,p1946,b1946⟩ (.node 173658311 ⟨3,4,false,p1945,b1945⟩ .empty .empty) .empty) (.node 430956674 ⟨3,4,false,p2140,b2140⟩ .empty .empty)) (.node 774021158 ⟨3,4,false,p2191,b2191⟩ (.node 688255037 ⟨3,4,false,p2190,b2190⟩ .empty .empty) (.node 859787279 ⟨3,4,false,p2192,b2192⟩ .empty .empty))) (.node 1460150126 ⟨3,4,false,p2725,b2725⟩ (.node 1202851763 ⟨3,4,false,p2435,b2435⟩ (.node 1117085642 ⟨3,4,false,p2194,b2194⟩ .empty .empty) (.node 1288617884 ⟨3,4,false,p2548,b2548⟩ .empty .empty)) (.node 1631682368 ⟨3,4,false,p2919,b2919⟩ (.node 1545916247 ⟨3,4,false,p2726,b2726⟩ .empty .empty) (.node 1717448489 ⟨3,4,false,p2920,b2920⟩ .empty .empty))))
theorem b1944 : SubtreeBound4 4 4 false p1944 :=
  checkPartition4_sound d1944 _ _ _ _ (by decide +kernel)
noncomputable def p2921 : PartialMachine 4 := unpackPartial4 2515031
noncomputable def d2921 : SubtreeDB4 := (.node 2515283 ⟨3,3,false,p3314,b3314⟩ (.node 2515178 ⟨3,3,false,p3118,b3118⟩ (.node 2515115 ⟨3,3,false,p3004,b3004⟩ (.node 2515094 ⟨3,3,false,p3003,b3003⟩ (.node 2515073 ⟨3,3,false,p2922,b2922⟩ .empty .empty) .empty) (.node 2515136 ⟨3,4,false,p3005,b3005⟩ .empty .empty)) (.node 2515220 ⟨3,3,false,p3120,b3120⟩ (.node 2515199 ⟨3,3,false,p3119,b3119⟩ .empty .empty) (.node 2515241 ⟨3,4,false,p3201,b3201⟩ .empty .empty))) (.node 2515388 ⟨3,3,false,p3750,b3750⟩ (.node 2515325 ⟨3,3,false,p3476,b3476⟩ (.node 2515304 ⟨3,3,false,p3395,b3395⟩ .empty .empty) (.node 2515346 ⟨3,4,false,p3557,b3557⟩ .empty .empty)) (.node 2515430 ⟨3,3,false,p3752,b3752⟩ (.node 2515409 ⟨3,3,false,p3751,b3751⟩ .empty .empty) (.node 2515451 ⟨3,4,false,p3833,b3833⟩ .empty .empty))))
theorem b2921 : SubtreeBound4 4 3 false p2921 :=
  checkPartition4_sound d2921 _ _ _ _ (by decide +kernel)
noncomputable def p3978 : PartialMachine 4 := unpackPartial4 2709512
noncomputable def d3978 : SubtreeDB4 := (.node 51718724 ⟨3,3,false,p4355,b4355⟩ (.node 31298219 ⟨3,3,false,p4159,b4159⟩ (.node 19045916 ⟨3,3,false,p4061,b4061⟩ (.node 14961815 ⟨3,3,false,p4060,b4060⟩ (.node 10877714 ⟨3,3,false,p3979,b3979⟩ .empty .empty) .empty) (.node 23130017 ⟨3,4,false,p4062,b4062⟩ .empty .empty)) (.node 39466421 ⟨3,3,false,p4161,b4161⟩ (.node 35382320 ⟨3,3,false,p4160,b4160⟩ .empty .empty) (.node 43550522 ⟨3,4,false,p4242,b4242⟩ .empty .empty))) (.node 72139229 ⟨3,3,false,p4567,b4567⟩ (.node 59886926 ⟨3,3,false,p4437,b4437⟩ (.node 55802825 ⟨3,3,false,p4436,b4436⟩ .empty .empty) (.node 63971027 ⟨3,4,false,p4438,b4438⟩ .empty .empty)) (.node 80307431 ⟨3,3,false,p4649,b4649⟩ (.node 76223330 ⟨3,3,false,p4568,b4568⟩ .empty .empty) (.node 84391532 ⟨3,4,false,p4650,b4650⟩ .empty .empty))))
theorem b3978 : SubtreeBound4 4 3 false p3978 :=
  checkPartition4_sound d3978 _ _ _ _ (by decide +kernel)
noncomputable def p4779 : PartialMachine 4 := unpackPartial4 2903993
noncomputable def d4779 : SubtreeDB4 := (.node 51913205 ⟨3,3,false,p5156,b5156⟩ (.node 31492700 ⟨3,3,false,p4960,b4960⟩ (.node 19240397 ⟨3,3,false,p4862,b4862⟩ (.node 15156296 ⟨3,3,false,p4861,b4861⟩ (.node 11072195 ⟨3,3,false,p4780,b4780⟩ .empty .empty) .empty) (.node 23324498 ⟨3,4,false,p4863,b4863⟩ .empty .empty)) (.node 39660902 ⟨3,3,false,p5042,b5042⟩ (.node 35576801 ⟨3,3,false,p5041,b5041⟩ .empty .empty) (.node 43745003 ⟨3,4,false,p5043,b5043⟩ .empty .empty))) (.node 72333710 ⟨3,3,false,p5416,b5416⟩ (.node 60081407 ⟨3,3,false,p5238,b5238⟩ (.node 55997306 ⟨3,3,false,p5237,b5237⟩ .empty .empty) (.node 64165508 ⟨3,4,false,p5239,b5239⟩ .empty .empty)) (.node 80501912 ⟨3,3,false,p5498,b5498⟩ (.node 76417811 ⟨3,3,false,p5497,b5497⟩ .empty .empty) (.node 84586013 ⟨3,4,false,p5499,b5499⟩ .empty .empty))))
theorem b4779 : SubtreeBound4 4 3 false p4779 :=
  checkPartition4_sound d4779 _ _ _ _ (by decide +kernel)
noncomputable def p5676 : PartialMachine 4 := unpackPartial4 3098474
noncomputable def d5676 : SubtreeDB4 := (.node 21616160966 ⟨3,4,false,p6437,b6437⟩ (.node 12610718261 ⟨3,4,false,p6081,b6081⟩ (.node 7207452638 ⟨3,4,false,p5839,b5839⟩ (.node 5406364097 ⟨3,4,false,p5838,b5838⟩ (.node 3605275556 ⟨3,4,false,p5677,b5677⟩ .empty .empty) .empty) (.node 9008541179 ⟨3,4,false,p6000,b6000⟩ .empty .empty)) (.node 16212895343 ⟨3,4,false,p6227,b6227⟩ (.node 14411806802 ⟨3,4,false,p6226,b6226⟩ .empty .empty) (.node 18013983884 ⟨3,4,false,p6372,b6372⟩ .empty .empty))) (.node 30621603671 ⟨3,4,false,p7113,b7113⟩ (.node 25218338048 ⟨3,4,false,p6775,b6775⟩ (.node 23417249507 ⟨3,4,false,p6598,b6598⟩ .empty .empty) (.node 27019426589 ⟨3,4,false,p6952,b6952⟩ .empty .empty)) (.node 34223780753 ⟨3,4,false,p7243,b7243⟩ (.node 32422692212 ⟨3,4,false,p7242,b7242⟩ .empty .empty) (.node 36024869294 ⟨3,4,false,p7388,b7388⟩ .empty .empty))))
theorem b5676 : SubtreeBound4 4 4 false p5676 :=
  checkPartition4_sound d5676 _ _ _ _ (by decide +kernel)
noncomputable def p7518 : PartialMachine 4 := unpackPartial4 3681917
noncomputable def d7518 : SubtreeDB4 := (.node 3682169 ⟨3,3,false,p7943,b7943⟩ (.node 3682064 ⟨3,3,false,p7763,b7763⟩ (.node 3682001 ⟨3,3,false,p7521,b7521⟩ (.node 3681980 ⟨3,3,false,p7520,b7520⟩ (.node 3681959 ⟨3,3,false,p7519,b7519⟩ .empty .empty) .empty) (.node 3682022 ⟨3,4,false,p7602,b7602⟩ .empty .empty)) (.node 3682106 ⟨3,3,false,p7765,b7765⟩ (.node 3682085 ⟨3,3,false,p7764,b7764⟩ .empty .empty) (.node 3682127 ⟨3,4,false,p7846,b7846⟩ .empty .empty))) (.node 3682274 ⟨3,3,false,p8443,b8443⟩ (.node 3682211 ⟨3,3,false,p8105,b8105⟩ (.node 3682190 ⟨3,3,false,p8024,b8024⟩ .empty .empty) (.node 3682232 ⟨3,4,false,p8186,b8186⟩ .empty .empty)) (.node 3682316 ⟨3,3,false,p8445,b8445⟩ (.node 3682295 ⟨3,3,false,p8444,b8444⟩ .empty .empty) (.node 3682337 ⟨3,4,false,p8526,b8526⟩ .empty .empty))))
theorem b7518 : SubtreeBound4 4 3 false p7518 :=
  checkPartition4_sound d7518 _ _ _ _ (by decide +kernel)
noncomputable def p8672 : PartialMachine 4 := unpackPartial4 4070879
noncomputable def d8672 : SubtreeDB4 := (.node 1033264331 ⟨3,4,false,p9017,b9017⟩ (.node 604433726 ⟨3,4,false,p9013,b9013⟩ (.node 347135363 ⟨3,4,false,p8787,b8787⟩ (.node 261369242 ⟨3,4,false,p8786,b8786⟩ (.node 175603121 ⟨3,4,false,p8673,b8673⟩ .empty .empty) .empty) (.node 432901484 ⟨3,4,false,p8900,b8900⟩ .empty .empty)) (.node 775965968 ⟨3,4,false,p9015,b9015⟩ (.node 690199847 ⟨3,4,false,p9014,b9014⟩ .empty .empty) (.node 861732089 ⟨3,4,false,p9016,b9016⟩ .empty .empty))) (.node 1462094936 ⟨3,4,false,p9693,b9693⟩ (.node 1204796573 ⟨3,4,false,p9355,b9355⟩ (.node 1119030452 ⟨3,4,false,p9226,b9226⟩ .empty .empty) (.node 1290562694 ⟨3,4,false,p9532,b9532⟩ .empty .empty)) (.node 1633627178 ⟨3,4,false,p9887,b9887⟩ (.node 1547861057 ⟨3,4,false,p9694,b9694⟩ .empty .empty) (.node 1719393299 ⟨3,4,false,p9888,b9888⟩ .empty .empty))))
theorem b8672 : SubtreeBound4 4 4 false p8672 :=
  checkPartition4_sound d8672 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part048
