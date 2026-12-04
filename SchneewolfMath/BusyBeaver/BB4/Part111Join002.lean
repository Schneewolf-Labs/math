import SchneewolfMath.BusyBeaver.BB4.Part111Join000
import SchneewolfMath.BusyBeaver.BB4.Part111Join001
import SchneewolfMath.BusyBeaver.BB4.Part111Tree000
import SchneewolfMath.BusyBeaver.BB4.Part111Tree001
import SchneewolfMath.BusyBeaver.BB4.Part111Tree002
import SchneewolfMath.BusyBeaver.BB4.Part111Tree003
import SchneewolfMath.BusyBeaver.BB4.Part111Tree004
import SchneewolfMath.BusyBeaver.BB4.Part111Tree005
import SchneewolfMath.BusyBeaver.BB4.Part111Tree006
import SchneewolfMath.BusyBeaver.BB4.Part111Tree007
import SchneewolfMath.BusyBeaver.BB4.Part111Tree008
import SchneewolfMath.BusyBeaver.BB4.Part111Tree009
import SchneewolfMath.BusyBeaver.BB4.Part111Tree010
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part111
noncomputable def p4 : PartialMachine 4 := unpackPartial4 17310591
noncomputable def d4 : SubtreeDB4 := (.node 1046504043 ⟨3,4,false,p13,b13⟩ (.node 617673438 ⟨3,4,false,p9,b9⟩ (.node 360375075 ⟨3,4,false,p7,b7⟩ (.node 274608954 ⟨3,4,false,p6,b6⟩ (.node 188842833 ⟨3,4,false,p5,b5⟩ .empty .empty) .empty) (.node 446141196 ⟨3,4,false,p8,b8⟩ .empty .empty)) (.node 789205680 ⟨3,4,false,p11,b11⟩ (.node 703439559 ⟨3,4,false,p10,b10⟩ .empty .empty) (.node 874971801 ⟨3,4,false,p12,b12⟩ .empty .empty))) (.node 1475334648 ⟨3,4,false,p177,b177⟩ (.node 1218036285 ⟨3,4,false,p175,b175⟩ (.node 1132270164 ⟨3,4,false,p174,b174⟩ .empty .empty) (.node 1303802406 ⟨3,4,false,p176,b176⟩ .empty .empty)) (.node 1646866890 ⟨3,4,false,p179,b179⟩ (.node 1561100769 ⟨3,4,false,p178,b178⟩ .empty .empty) (.node 1732633011 ⟨3,4,false,p212,b212⟩ .empty .empty))))
theorem b4 : SubtreeBound4 4 4 false p4 :=
  checkPartition4_sound d4 _ _ _ _ (by decide +kernel)
noncomputable def p216 : PartialMachine 4 := unpackPartial4 18282996
noncomputable def d216 : SubtreeDB4 := (.node 1047476448 ⟨3,4,false,p225,b225⟩ (.node 618645843 ⟨3,4,false,p221,b221⟩ (.node 361347480 ⟨3,4,false,p219,b219⟩ (.node 275581359 ⟨3,4,false,p218,b218⟩ (.node 189815238 ⟨3,4,false,p217,b217⟩ .empty .empty) .empty) (.node 447113601 ⟨3,4,false,p220,b220⟩ .empty .empty)) (.node 790178085 ⟨3,4,false,p223,b223⟩ (.node 704411964 ⟨3,4,false,p222,b222⟩ .empty .empty) (.node 875944206 ⟨3,4,false,p224,b224⟩ .empty .empty))) (.node 1476307053 ⟨3,4,false,p357,b357⟩ (.node 1219008690 ⟨3,4,false,p323,b323⟩ (.node 1133242569 ⟨3,4,false,p322,b322⟩ .empty .empty) (.node 1304774811 ⟨3,4,false,p356,b356⟩ .empty .empty)) (.node 1647839295 ⟨3,4,false,p359,b359⟩ (.node 1562073174 ⟨3,4,false,p358,b358⟩ .empty .empty) (.node 1733605416 ⟨3,4,false,p360,b360⟩ .empty .empty))))
theorem b216 : SubtreeBound4 4 4 false p216 :=
  checkPartition4_sound d216 _ _ _ _ (by decide +kernel)
noncomputable def p361 : PartialMachine 4 := unpackPartial4 18671958
noncomputable def d361 : SubtreeDB4 := (.node 18783090 ⟨3,3,false,p834,b834⟩ (.node 18736785 ⟨3,3,false,p542,b542⟩ (.node 18709002 ⟨3,3,false,p444,b444⟩ (.node 18699741 ⟨3,3,false,p443,b443⟩ (.node 18690480 ⟨3,3,false,p362,b362⟩ .empty .empty) .empty) (.node 18718263 ⟨3,4,false,p445,b445⟩ .empty .empty)) (.node 18755307 ⟨3,3,false,p704,b704⟩ (.node 18746046 ⟨3,3,false,p623,b623⟩ .empty .empty) (.node 18764568 ⟨3,4,false,p705,b705⟩ .empty .empty))) (.node 18829395 ⟨3,3,false,p1046,b1046⟩ (.node 18801612 ⟨3,3,false,p916,b916⟩ (.node 18792351 ⟨3,3,false,p915,b915⟩ .empty .empty) (.node 18810873 ⟨3,4,false,p917,b917⟩ .empty .empty)) (.node 18847917 ⟨3,3,false,p1048,b1048⟩ (.node 18838656 ⟨3,3,false,p1047,b1047⟩ .empty .empty) (.node 18857178 ⟨3,4,false,p1129,b1129⟩ .empty .empty))))
theorem b361 : SubtreeBound4 4 3 false p361 :=
  checkPartition4_sound d361 _ _ _ _ (by decide +kernel)
noncomputable def p1276 : PartialMachine 4 := unpackPartial4 19255401
noncomputable def d1276 : SubtreeDB4 := (.node 1048448853 ⟨3,4,false,p1445,b1445⟩ (.node 619618248 ⟨3,4,false,p1281,b1281⟩ (.node 362319885 ⟨3,4,false,p1279,b1279⟩ (.node 276553764 ⟨3,4,false,p1278,b1278⟩ (.node 190787643 ⟨3,4,false,p1277,b1277⟩ .empty .empty) .empty) (.node 448086006 ⟨3,4,false,p1280,b1280⟩ .empty .empty)) (.node 791150490 ⟨3,4,false,p1411,b1411⟩ (.node 705384369 ⟨3,4,false,p1346,b1346⟩ .empty .empty) (.node 876916611 ⟨3,4,false,p1412,b1412⟩ .empty .empty))) (.node 1477279458 ⟨3,4,false,p1625,b1625⟩ (.node 1219981095 ⟨3,4,false,p1623,b1623⟩ (.node 1134214974 ⟨3,4,false,p1622,b1622⟩ .empty .empty) (.node 1305747216 ⟨3,4,false,p1624,b1624⟩ .empty .empty)) (.node 1648811700 ⟨3,4,false,p1931,b1931⟩ (.node 1563045579 ⟨3,4,false,p1786,b1786⟩ .empty .empty) (.node 1734577821 ⟨3,4,false,p1932,b1932⟩ .empty .empty))))
theorem b1276 : SubtreeBound4 4 4 false p1276 :=
  checkPartition4_sound d1276 _ _ _ _ (by decide +kernel)
noncomputable def p2048 : PartialMachine 4 := unpackPartial4 20227806
noncomputable def d2048 : SubtreeDB4 := (.node 1049421258 ⟨3,4,false,p2185,b2185⟩ (.node 620590653 ⟨3,4,false,p2181,b2181⟩ (.node 363292290 ⟨3,4,false,p2147,b2147⟩ (.node 277526169 ⟨3,4,false,p2098,b2098⟩ (.node 191760048 ⟨3,4,false,p2049,b2049⟩ .empty .empty) .empty) (.node 449058411 ⟨3,4,false,p2148,b2148⟩ .empty .empty)) (.node 792122895 ⟨3,4,false,p2183,b2183⟩ (.node 706356774 ⟨3,4,false,p2182,b2182⟩ .empty .empty) (.node 877889016 ⟨3,4,false,p2184,b2184⟩ .empty .empty))) (.node 1478251863 ⟨3,4,false,p2541,b2541⟩ (.node 1220953500 ⟨3,4,false,p2443,b2443⟩ (.node 1135187379 ⟨3,4,false,p2330,b2330⟩ .empty .empty) (.node 1306719621 ⟨3,4,false,p2444,b2444⟩ .empty .empty)) (.node 1649784105 ⟨3,4,false,p2543,b2543⟩ (.node 1564017984 ⟨3,4,false,p2542,b2542⟩ .empty .empty) (.node 1735550226 ⟨3,4,false,p2544,b2544⟩ .empty .empty))))
theorem b2048 : SubtreeBound4 4 4 false p2048 :=
  checkPartition4_sound d2048 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part111
