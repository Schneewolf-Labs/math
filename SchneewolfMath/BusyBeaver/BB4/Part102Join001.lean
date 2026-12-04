import SchneewolfMath.BusyBeaver.BB4.Part102Join000
import SchneewolfMath.BusyBeaver.BB4.Part102Tree000
import SchneewolfMath.BusyBeaver.BB4.Part102Tree001
import SchneewolfMath.BusyBeaver.BB4.Part102Tree002
import SchneewolfMath.BusyBeaver.BB4.Part102Tree003
import SchneewolfMath.BusyBeaver.BB4.Part102Tree004
import SchneewolfMath.BusyBeaver.BB4.Part102Tree005
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part102
noncomputable def p4 : PartialMachine 4 := unpackPartial4 1057095
noncomputable def d4 : SubtreeDB4 := (.node 1030250547 ⟨3,4,false,p13,b13⟩ (.node 601419942 ⟨3,4,false,p9,b9⟩ (.node 344121579 ⟨3,4,false,p7,b7⟩ (.node 258355458 ⟨3,4,false,p6,b6⟩ (.node 172589337 ⟨3,4,false,p5,b5⟩ .empty .empty) .empty) (.node 429887700 ⟨3,4,false,p8,b8⟩ .empty .empty)) (.node 772952184 ⟨3,4,false,p11,b11⟩ (.node 687186063 ⟨3,4,false,p10,b10⟩ .empty .empty) (.node 858718305 ⟨3,4,false,p12,b12⟩ .empty .empty))) (.node 1459081152 ⟨3,4,false,p129,b129⟩ (.node 1201782789 ⟨3,4,false,p127,b127⟩ (.node 1116016668 ⟨3,4,false,p126,b126⟩ .empty .empty) (.node 1287548910 ⟨3,4,false,p128,b128⟩ .empty .empty)) (.node 1630613394 ⟨3,4,false,p131,b131⟩ (.node 1544847273 ⟨3,4,false,p130,b130⟩ .empty .empty) (.node 1716379515 ⟨3,4,false,p180,b180⟩ .empty .empty))))
theorem b4 : SubtreeBound4 4 4 false p4 :=
  checkPartition4_sound d4 _ _ _ _ (by decide +kernel)
noncomputable def p184 : PartialMachine 4 := unpackPartial4 2029500
noncomputable def d184 : SubtreeDB4 := (.node 1031222952 ⟨3,4,false,p193,b193⟩ (.node 602392347 ⟨3,4,false,p189,b189⟩ (.node 345093984 ⟨3,4,false,p187,b187⟩ (.node 259327863 ⟨3,4,false,p186,b186⟩ (.node 173561742 ⟨3,4,false,p185,b185⟩ .empty .empty) .empty) (.node 430860105 ⟨3,4,false,p188,b188⟩ .empty .empty)) (.node 773924589 ⟨3,4,false,p191,b191⟩ (.node 688158468 ⟨3,4,false,p190,b190⟩ .empty .empty) (.node 859690710 ⟨3,4,false,p192,b192⟩ .empty .empty))) (.node 1460053557 ⟨3,4,false,p229,b229⟩ (.node 1202755194 ⟨3,4,false,p195,b195⟩ (.node 1116989073 ⟨3,4,false,p194,b194⟩ .empty .empty) (.node 1288521315 ⟨3,4,false,p228,b228⟩ .empty .empty)) (.node 1631585799 ⟨3,4,false,p231,b231⟩ (.node 1545819678 ⟨3,4,false,p230,b230⟩ .empty .empty) (.node 1717351920 ⟨3,4,false,p232,b232⟩ .empty .empty))))
theorem b184 : SubtreeBound4 4 4 false p184 :=
  checkPartition4_sound d184 _ _ _ _ (by decide +kernel)
noncomputable def p236 : PartialMachine 4 := unpackPartial4 3001905
noncomputable def d236 : SubtreeDB4 := (.node 1032195357 ⟨3,4,false,p341,b341⟩ (.node 603364752 ⟨3,4,false,p241,b241⟩ (.node 346066389 ⟨3,4,false,p239,b239⟩ (.node 260300268 ⟨3,4,false,p238,b238⟩ (.node 174534147 ⟨3,4,false,p237,b237⟩ .empty .empty) .empty) (.node 431832510 ⟨3,4,false,p240,b240⟩ .empty .empty)) (.node 774896994 ⟨3,4,false,p275,b275⟩ (.node 689130873 ⟨3,4,false,p274,b274⟩ .empty .empty) (.node 860663115 ⟨3,4,false,p308,b308⟩ .empty .empty))) (.node 1461025962 ⟨3,4,false,p521,b521⟩ (.node 1203727599 ⟨3,4,false,p519,b519⟩ (.node 1117961478 ⟨3,4,false,p518,b518⟩ .empty .empty) (.node 1289493720 ⟨3,4,false,p520,b520⟩ .empty .empty)) (.node 1632558204 ⟨3,4,false,p651,b651⟩ (.node 1546792083 ⟨3,4,false,p650,b650⟩ .empty .empty) (.node 1718324325 ⟨3,4,false,p780,b780⟩ .empty .empty))))
theorem b236 : SubtreeBound4 4 4 false p236 :=
  checkPartition4_sound d236 _ _ _ _ (by decide +kernel)
noncomputable def p896 : PartialMachine 4 := unpackPartial4 3974310
noncomputable def d896 : SubtreeDB4 := (.node 1033167762 ⟨3,4,false,p1017,b1017⟩ (.node 604337157 ⟨3,4,false,p1013,b1013⟩ (.node 347038794 ⟨3,4,false,p947,b947⟩ (.node 261272673 ⟨3,4,false,p946,b946⟩ (.node 175506552 ⟨3,4,false,p897,b897⟩ .empty .empty) .empty) (.node 432804915 ⟨3,4,false,p980,b980⟩ .empty .empty)) (.node 775869399 ⟨3,4,false,p1015,b1015⟩ (.node 690103278 ⟨3,4,false,p1014,b1014⟩ .empty .empty) (.node 861635520 ⟨3,4,false,p1016,b1016⟩ .empty .empty))) (.node 1461998367 ⟨3,4,false,p1485,b1485⟩ (.node 1204700004 ⟨3,4,false,p1211,b1211⟩ (.node 1118933883 ⟨3,4,false,p1178,b1178⟩ .empty .empty) (.node 1290466125 ⟨3,4,false,p1356,b1356⟩ .empty .empty)) (.node 1633530609 ⟨3,4,false,p1487,b1487⟩ (.node 1547764488 ⟨3,4,false,p1486,b1486⟩ .empty .empty) (.node 1719296730 ⟨3,4,false,p1488,b1488⟩ .empty .empty))))
theorem b896 : SubtreeBound4 4 4 false p896 :=
  checkPartition4_sound d896 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part102
