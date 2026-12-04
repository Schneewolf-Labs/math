import SchneewolfMath.BusyBeaver.BB4.Part200Join000
import SchneewolfMath.BusyBeaver.BB4.Part200Join001
import SchneewolfMath.BusyBeaver.BB4.Part200Join002
import SchneewolfMath.BusyBeaver.BB4.Part200Join003
import SchneewolfMath.BusyBeaver.BB4.Part200Tree000
import SchneewolfMath.BusyBeaver.BB4.Part200Tree001
import SchneewolfMath.BusyBeaver.BB4.Part200Tree004
import SchneewolfMath.BusyBeaver.BB4.Part200Tree005
import SchneewolfMath.BusyBeaver.BB4.Part200Tree008
import SchneewolfMath.BusyBeaver.BB4.Part200Tree009
import SchneewolfMath.BusyBeaver.BB4.Part200Tree010
import SchneewolfMath.BusyBeaver.BB4.Part200Tree012
import SchneewolfMath.BusyBeaver.BB4.Part200Tree013
import SchneewolfMath.BusyBeaver.BB4.Part200Tree016
import SchneewolfMath.BusyBeaver.BB4.Part200Tree018
import SchneewolfMath.BusyBeaver.BB4.Part200Tree023
import SchneewolfMath.BusyBeaver.BB4.Part200Tree025
import SchneewolfMath.BusyBeaver.BB4.Part200Tree027
import SchneewolfMath.BusyBeaver.BB4.Part200Tree032
import SchneewolfMath.BusyBeaver.BB4.Part200Tree034
import SchneewolfMath.BusyBeaver.BB4.Part200Tree035
import SchneewolfMath.BusyBeaver.BB4.Part200Tree039
import SchneewolfMath.BusyBeaver.BB4.Part200Tree041
import SchneewolfMath.BusyBeaver.BB4.Part200Tree042
import SchneewolfMath.BusyBeaver.BB4.Part200Tree044
import SchneewolfMath.BusyBeaver.BB4.Part200Tree045
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part200
noncomputable def p1 : PartialMachine 4 := unpackPartial4 175430259
noncomputable def d1 : SubtreeDB4 := (.node 175430511 ⟨3,4,false,p314,b314⟩ (.node 175430406 ⟨3,4,false,p310,b310⟩ (.node 175430343 ⟨3,4,false,p116,b116⟩ (.node 175430322 ⟨3,4,false,p3,b3⟩ (.node 175430301 ⟨3,4,false,p2,b2⟩ .empty .empty) .empty) (.node 175430364 ⟨3,4,false,p213,b213⟩ .empty .empty)) (.node 175430448 ⟨3,4,false,p312,b312⟩ (.node 175430427 ⟨3,4,false,p311,b311⟩ .empty .empty) (.node 175430469 ⟨3,4,false,p313,b313⟩ .empty .empty))) (.node 175430616 ⟨3,4,false,p1150,b1150⟩ (.node 175430553 ⟨3,4,false,p700,b700⟩ (.node 175430532 ⟨3,4,false,p475,b475⟩ .empty .empty) (.node 175430574 ⟨3,4,false,p941,b941⟩ .empty .empty)) (.node 175430658 ⟨3,4,false,p1152,b1152⟩ (.node 175430637 ⟨3,4,false,p1151,b1151⟩ .empty .empty) (.node 175430679 ⟨3,4,false,p1153,b1153⟩ .empty .empty))))
theorem b1 : SubtreeBound4 4 4 false p1 :=
  checkPartition4_sound d1 _ _ _ _ (by decide +kernel)
noncomputable def p1154 : PartialMachine 4 := unpackPartial4 261196380
noncomputable def d1154 : SubtreeDB4 := (.node 261307512 ⟨3,4,false,p1451,b1451⟩ (.node 261261207 ⟨3,4,false,p1447,b1447⟩ (.node 261233424 ⟨3,4,false,p1253,b1253⟩ (.node 261224163 ⟨3,4,false,p1252,b1252⟩ (.node 261214902 ⟨3,4,false,p1155,b1155⟩ .empty .empty) .empty) (.node 261242685 ⟨3,4,false,p1350,b1350⟩ .empty .empty)) (.node 261279729 ⟨3,4,false,p1449,b1449⟩ (.node 261270468 ⟨3,4,false,p1448,b1448⟩ .empty .empty) (.node 261288990 ⟨3,4,false,p1450,b1450⟩ .empty .empty))) (.node 261353817 ⟨3,4,false,p2223,b2223⟩ (.node 261326034 ⟨3,4,false,p1805,b1805⟩ (.node 261316773 ⟨3,4,false,p1644,b1644⟩ .empty .empty) (.node 261335295 ⟨3,4,false,p2046,b2046⟩ .empty .empty)) (.node 261372339 ⟨3,4,false,p2225,b2225⟩ (.node 261363078 ⟨3,4,false,p2224,b2224⟩ .empty .empty) (.node 261381600 ⟨3,4,false,p2226,b2226⟩ .empty .empty))))
theorem b1154 : SubtreeBound4 4 4 false p1154 :=
  checkPartition4_sound d1154 _ _ _ _ (by decide +kernel)
noncomputable def p2227 : PartialMachine 4 := unpackPartial4 346962501
noncomputable def d2227 : SubtreeDB4 := (.node 395971713 ⟨3,4,false,p2508,b2508⟩ (.node 375551208 ⟨3,4,false,p2504,b2504⟩ (.node 363298905 ⟨3,4,false,p2422,b2422⟩ (.node 359214804 ⟨3,4,false,p2325,b2325⟩ (.node 355130703 ⟨3,4,false,p2228,b2228⟩ .empty .empty) .empty) (.node 367383006 ⟨3,4,false,p2423,b2423⟩ .empty .empty)) (.node 383719410 ⟨3,4,false,p2506,b2506⟩ (.node 379635309 ⟨3,4,false,p2505,b2505⟩ .empty .empty) (.node 387803511 ⟨3,4,false,p2507,b2507⟩ .empty .empty))) (.node 416392218 ⟨3,4,false,p3200,b3200⟩ (.node 404139915 ⟨3,4,false,p2910,b2910⟩ (.node 400055814 ⟨3,4,false,p2733,b2733⟩ .empty .empty) (.node 408224016 ⟨3,4,false,p3055,b3055⟩ .empty .empty)) (.node 424560420 ⟨3,4,false,p3202,b3202⟩ (.node 420476319 ⟨3,4,false,p3201,b3201⟩ .empty .empty) (.node 428644521 ⟨3,4,false,p3203,b3203⟩ .empty .empty))))
theorem b2227 : SubtreeBound4 4 4 false p2227 :=
  checkPartition4_sound d2227 _ _ _ _ (by decide +kernel)
noncomputable def p3204 : PartialMachine 4 := unpackPartial4 432728622
noncomputable def d3204 : SubtreeDB4 := (.node 22045791114 ⟨3,4,false,p3501,b3501⟩ (.node 13040348409 ⟨3,4,false,p3497,b3497⟩ (.node 7637082786 ⟨3,4,false,p3415,b3415⟩ (.node 5835994245 ⟨3,4,false,p3318,b3318⟩ (.node 4034905704 ⟨3,4,false,p3205,b3205⟩ .empty .empty) .empty) (.node 9438171327 ⟨3,4,false,p3496,b3496⟩ .empty .empty)) (.node 16642525491 ⟨3,4,false,p3499,b3499⟩ (.node 14841436950 ⟨3,4,false,p3498,b3498⟩ .empty .empty) (.node 18443614032 ⟨3,4,false,p3500,b3500⟩ .empty .empty))) (.node 31051233819 ⟨3,4,false,p4065,b4065⟩ (.node 25647968196 ⟨3,4,false,p3919,b3919⟩ (.node 23846879655 ⟨3,4,false,p3710,b3710⟩ .empty .empty) (.node 27449056737 ⟨3,4,false,p4064,b4064⟩ .empty .empty)) (.node 34653410901 ⟨3,4,false,p4067,b4067⟩ (.node 32852322360 ⟨3,4,false,p4066,b4066⟩ .empty .empty) (.node 36454499442 ⟨3,4,false,p4068,b4068⟩ .empty .empty))))
theorem b3204 : SubtreeBound4 4 4 false p3204 :=
  checkPartition4_sound d3204 _ _ _ _ (by decide +kernel)
noncomputable def p4073 : PartialMachine 4 := unpackPartial4 1033091469
noncomputable def d4073 : SubtreeDB4 := (.node 1033091721 ⟨3,4,false,p5042,b5042⟩ (.node 1033091616 ⟨3,4,false,p4734,b4734⟩ (.node 1033091553 ⟨3,4,false,p4300,b4300⟩ (.node 1033091532 ⟨3,4,false,p4075,b4075⟩ (.node 1033091511 ⟨3,4,false,p4074,b4074⟩ .empty .empty) .empty) (.node 1033091574 ⟨3,4,false,p4477,b4477⟩ .empty .empty)) (.node 1033091658 ⟨3,4,false,p4816,b4816⟩ (.node 1033091637 ⟨3,4,false,p4735,b4735⟩ .empty .empty) (.node 1033091679 ⟨3,4,false,p4929,b4929⟩ .empty .empty))) (.node 1033091826 ⟨3,4,false,p5910,b5910⟩ (.node 1033091763 ⟨3,4,false,p5428,b5428⟩ (.node 1033091742 ⟨3,4,false,p5203,b5203⟩ .empty .empty) (.node 1033091784 ⟨3,4,false,p5669,b5669⟩ .empty .empty)) (.node 1033091868 ⟨3,4,false,p6008,b6008⟩ (.node 1033091847 ⟨3,4,false,p5911,b5911⟩ .empty .empty) (.node 1033091889 ⟨3,4,false,p6121,b6121⟩ .empty .empty))))
theorem b4073 : SubtreeBound4 4 4 false p4073 :=
  checkPartition4_sound d4073 _ _ _ _ (by decide +kernel)
noncomputable def p6250 : PartialMachine 4 := unpackPartial4 1118857590
noncomputable def d6250 : SubtreeDB4 := (.node 1118968722 ⟨3,4,false,p7091,b7091⟩ (.node 1118922417 ⟨3,4,false,p6815,b6815⟩ (.node 1118894634 ⟨3,4,false,p6445,b6445⟩ (.node 1118885373 ⟨3,4,false,p6444,b6444⟩ (.node 1118876112 ⟨3,4,false,p6251,b6251⟩ .empty .empty) .empty) (.node 1118903895 ⟨3,4,false,p6590,b6590⟩ .empty .empty)) (.node 1118940939 ⟨3,4,false,p6913,b6913⟩ (.node 1118931678 ⟨3,4,false,p6912,b6912⟩ .empty .empty) (.node 1118950200 ⟨3,4,false,p6978,b6978⟩ .empty .empty))) (.node 1119015027 ⟨3,4,false,p7927,b7927⟩ (.node 1118987244 ⟨3,4,false,p7445,b7445⟩ (.node 1118977983 ⟨3,4,false,p7284,b7284⟩ .empty .empty) (.node 1118996505 ⟨3,4,false,p7686,b7686⟩ .empty .empty)) (.node 1119033549 ⟨3,4,false,p8025,b8025⟩ (.node 1119024288 ⟨3,4,false,p8024,b8024⟩ .empty .empty) (.node 1119042810 ⟨3,4,false,p8122,b8122⟩ .empty .empty))))
theorem b6250 : SubtreeBound4 4 4 false p6250 :=
  checkPartition4_sound d6250 _ _ _ _ (by decide +kernel)
noncomputable def p8251 : PartialMachine 4 := unpackPartial4 1204623711
noncomputable def d8251 : SubtreeDB4 := (.node 1253632923 ⟨3,4,false,p8964,b8964⟩ (.node 1233212418 ⟨3,4,false,p8720,b8720⟩ (.node 1220960115 ⟨3,4,false,p8606,b8606⟩ (.node 1216876014 ⟨3,4,false,p8429,b8429⟩ (.node 1212791913 ⟨3,4,false,p8252,b8252⟩ .empty .empty) .empty) (.node 1225044216 ⟨3,4,false,p8607,b8607⟩ .empty .empty)) (.node 1241380620 ⟨3,4,false,p8914,b8914⟩ (.node 1237296519 ⟨3,4,false,p8817,b8817⟩ .empty .empty) (.node 1245464721 ⟨3,4,false,p8915,b8915⟩ .empty .empty))) (.node 1274053428 ⟨3,4,false,p9656,b9656⟩ (.node 1261801125 ⟨3,4,false,p9366,b9366⟩ (.node 1257717024 ⟨3,4,false,p9189,b9189⟩ .empty .empty) (.node 1265885226 ⟨3,4,false,p9511,b9511⟩ .empty .empty)) (.node 1282221630 ⟨3,4,false,p9866,b9866⟩ (.node 1278137529 ⟨3,4,false,p9769,b9769⟩ .empty .empty) (.node 1286305731 ⟨3,4,false,p9867,b9867⟩ .empty .empty))))
theorem b8251 : SubtreeBound4 4 4 false p8251 :=
  checkPartition4_sound d8251 _ _ _ _ (by decide +kernel)
noncomputable def p9948 : PartialMachine 4 := unpackPartial4 1290389832
noncomputable def d9948 : SubtreeDB4 := (.node 22903452324 ⟨3,4,false,p10565,b10565⟩ (.node 13898009619 ⟨3,4,false,p10417,b10417⟩ (.node 8494743996 ⟨3,4,false,p10303,b10303⟩ (.node 6693655455 ⟨3,4,false,p10174,b10174⟩ (.node 4892566914 ⟨3,4,false,p9949,b9949⟩ .empty .empty) .empty) (.node 10295832537 ⟨3,4,false,p10416,b10416⟩ .empty .empty)) (.node 17500186701 ⟨3,4,false,p10515,b10515⟩ (.node 15699098160 ⟨3,4,false,p10466,b10466⟩ .empty .empty) (.node 19301275242 ⟨3,4,false,p10564,b10564⟩ .empty .empty))) (.node 31908895029 ⟨3,4,false,p11129,b11129⟩ (.node 26505629406 ⟨3,4,false,p10983,b10983⟩ (.node 24704540865 ⟨3,4,false,p10774,b10774⟩ .empty .empty) (.node 28306717947 ⟨3,4,false,p11128,b11128⟩ .empty .empty)) (.node 35511072111 ⟨3,4,false,p11323,b11323⟩ (.node 33709983570 ⟨3,4,false,p11226,b11226⟩ .empty .empty) (.node 37312160652 ⟨3,4,false,p11404,b11404⟩ .empty .empty))))
theorem b9948 : SubtreeBound4 4 4 false p9948 :=
  checkPartition4_sound d9948 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part200
