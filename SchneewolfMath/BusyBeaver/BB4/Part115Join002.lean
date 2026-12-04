import SchneewolfMath.BusyBeaver.BB4.Part115Join000
import SchneewolfMath.BusyBeaver.BB4.Part115Join001
import SchneewolfMath.BusyBeaver.BB4.Part115Tree000
import SchneewolfMath.BusyBeaver.BB4.Part115Tree001
import SchneewolfMath.BusyBeaver.BB4.Part115Tree002
import SchneewolfMath.BusyBeaver.BB4.Part115Tree003
import SchneewolfMath.BusyBeaver.BB4.Part115Tree004
import SchneewolfMath.BusyBeaver.BB4.Part115Tree005
import SchneewolfMath.BusyBeaver.BB4.Part115Tree006
import SchneewolfMath.BusyBeaver.BB4.Part115Tree007
import SchneewolfMath.BusyBeaver.BB4.Part115Tree008
import SchneewolfMath.BusyBeaver.BB4.Part115Tree009
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part115
noncomputable def p4 : PartialMachine 4 := unpackPartial4 37731096
noncomputable def d4 : SubtreeDB4 := (.node 1066924548 ⟨3,4,false,p13,b13⟩ (.node 638093943 ⟨3,4,false,p9,b9⟩ (.node 380795580 ⟨3,4,false,p7,b7⟩ (.node 295029459 ⟨3,4,false,p6,b6⟩ (.node 209263338 ⟨3,4,false,p5,b5⟩ .empty .empty) .empty) (.node 466561701 ⟨3,4,false,p8,b8⟩ .empty .empty)) (.node 809626185 ⟨3,4,false,p11,b11⟩ (.node 723860064 ⟨3,4,false,p10,b10⟩ .empty .empty) (.node 895392306 ⟨3,4,false,p12,b12⟩ .empty .empty))) (.node 1495755153 ⟨3,4,false,p193,b193⟩ (.node 1238456790 ⟨3,4,false,p191,b191⟩ (.node 1152690669 ⟨3,4,false,p190,b190⟩ .empty .empty) (.node 1324222911 ⟨3,4,false,p192,b192⟩ .empty .empty)) (.node 1667287395 ⟨3,4,false,p195,b195⟩ (.node 1581521274 ⟨3,4,false,p194,b194⟩ .empty .empty) (.node 1753053516 ⟨3,4,false,p228,b228⟩ .empty .empty))))
theorem b4 : SubtreeBound4 4 4 false p4 :=
  checkPartition4_sound d4 _ _ _ _ (by decide +kernel)
noncomputable def p232 : PartialMachine 4 := unpackPartial4 38703501
noncomputable def d232 : SubtreeDB4 := (.node 1067896953 ⟨3,4,false,p241,b241⟩ (.node 639066348 ⟨3,4,false,p237,b237⟩ (.node 381767985 ⟨3,4,false,p235,b235⟩ (.node 296001864 ⟨3,4,false,p234,b234⟩ (.node 210235743 ⟨3,4,false,p233,b233⟩ .empty .empty) .empty) (.node 467534106 ⟨3,4,false,p236,b236⟩ .empty .empty)) (.node 810598590 ⟨3,4,false,p239,b239⟩ (.node 724832469 ⟨3,4,false,p238,b238⟩ .empty .empty) (.node 896364711 ⟨3,4,false,p240,b240⟩ .empty .empty))) (.node 1496727558 ⟨3,4,false,p373,b373⟩ (.node 1239429195 ⟨3,4,false,p339,b339⟩ (.node 1153663074 ⟨3,4,false,p338,b338⟩ .empty .empty) (.node 1325195316 ⟨3,4,false,p372,b372⟩ .empty .empty)) (.node 1668259800 ⟨3,4,false,p375,b375⟩ (.node 1582493679 ⟨3,4,false,p374,b374⟩ .empty .empty) (.node 1754025921 ⟨3,4,false,p376,b376⟩ .empty .empty))))
theorem b232 : SubtreeBound4 4 4 false p232 :=
  checkPartition4_sound d232 _ _ _ _ (by decide +kernel)
noncomputable def p377 : PartialMachine 4 := unpackPartial4 39092463
noncomputable def d377 : SubtreeDB4 := (.node 39203595 ⟨3,3,false,p754,b754⟩ (.node 39157290 ⟨3,3,false,p558,b558⟩ (.node 39129507 ⟨3,3,false,p460,b460⟩ (.node 39120246 ⟨3,3,false,p459,b459⟩ (.node 39110985 ⟨3,3,false,p378,b378⟩ .empty .empty) .empty) (.node 39138768 ⟨3,4,false,p461,b461⟩ .empty .empty)) (.node 39175812 ⟨3,3,false,p640,b640⟩ (.node 39166551 ⟨3,3,false,p559,b559⟩ .empty .empty) (.node 39185073 ⟨3,4,false,p641,b641⟩ .empty .empty))) (.node 39249900 ⟨3,3,false,p966,b966⟩ (.node 39222117 ⟨3,3,false,p836,b836⟩ (.node 39212856 ⟨3,3,false,p835,b835⟩ .empty .empty) (.node 39231378 ⟨3,4,false,p837,b837⟩ .empty .empty)) (.node 39268422 ⟨3,3,false,p968,b968⟩ (.node 39259161 ⟨3,3,false,p967,b967⟩ .empty .empty) (.node 39277683 ⟨3,4,false,p1049,b1049⟩ .empty .empty))))
theorem b377 : SubtreeBound4 4 3 false p377 :=
  checkPartition4_sound d377 _ _ _ _ (by decide +kernel)
noncomputable def p1180 : PartialMachine 4 := unpackPartial4 39675906
noncomputable def d1180 : SubtreeDB4 := (.node 1068869358 ⟨3,4,false,p1333,b1333⟩ (.node 640038753 ⟨3,4,false,p1185,b1185⟩ (.node 382740390 ⟨3,4,false,p1183,b1183⟩ (.node 296974269 ⟨3,4,false,p1182,b1182⟩ (.node 211208148 ⟨3,4,false,p1181,b1181⟩ .empty .empty) .empty) (.node 468506511 ⟨3,4,false,p1184,b1184⟩ .empty .empty)) (.node 811570995 ⟨3,4,false,p1299,b1299⟩ (.node 725804874 ⟨3,4,false,p1234,b1234⟩ .empty .empty) (.node 897337116 ⟨3,4,false,p1300,b1300⟩ .empty .empty))) (.node 1497699963 ⟨3,4,false,p1529,b1529⟩ (.node 1240401600 ⟨3,4,false,p1527,b1527⟩ (.node 1154635479 ⟨3,4,false,p1526,b1526⟩ .empty .empty) (.node 1326167721 ⟨3,4,false,p1528,b1528⟩ .empty .empty)) (.node 1669232205 ⟨3,4,false,p1771,b1771⟩ (.node 1583466084 ⟨3,4,false,p1658,b1658⟩ .empty .empty) (.node 1754998326 ⟨3,4,false,p1772,b1772⟩ .empty .empty))))
theorem b1180 : SubtreeBound4 4 4 false p1180 :=
  checkPartition4_sound d1180 _ _ _ _ (by decide +kernel)
noncomputable def p1872 : PartialMachine 4 := unpackPartial4 40648311
noncomputable def d1872 : SubtreeDB4 := (.node 1069841763 ⟨3,4,false,p2025,b2025⟩ (.node 641011158 ⟨3,4,false,p2021,b2021⟩ (.node 383712795 ⟨3,4,false,p1987,b1987⟩ (.node 297946674 ⟨3,4,false,p1938,b1938⟩ (.node 212180553 ⟨3,4,false,p1873,b1873⟩ .empty .empty) .empty) (.node 469478916 ⟨3,4,false,p1988,b1988⟩ .empty .empty)) (.node 812543400 ⟨3,4,false,p2023,b2023⟩ (.node 726777279 ⟨3,4,false,p2022,b2022⟩ .empty .empty) (.node 898309521 ⟨3,4,false,p2024,b2024⟩ .empty .empty))) (.node 1498672368 ⟨3,4,false,p2429,b2429⟩ (.node 1241374005 ⟨3,4,false,p2315,b2315⟩ (.node 1155607884 ⟨3,4,false,p2186,b2186⟩ .empty .empty) (.node 1327140126 ⟨3,4,false,p2316,b2316⟩ .empty .empty)) (.node 1670204610 ⟨3,4,false,p2431,b2431⟩ (.node 1584438489 ⟨3,4,false,p2430,b2430⟩ .empty .empty) (.node 1755970731 ⟨3,4,false,p2432,b2432⟩ .empty .empty))))
theorem b1872 : SubtreeBound4 4 4 false p1872 :=
  checkPartition4_sound d1872 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part115
