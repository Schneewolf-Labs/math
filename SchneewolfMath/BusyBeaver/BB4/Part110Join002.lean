import SchneewolfMath.BusyBeaver.BB4.Part110Join000
import SchneewolfMath.BusyBeaver.BB4.Part110Join001
import SchneewolfMath.BusyBeaver.BB4.Part110Tree000
import SchneewolfMath.BusyBeaver.BB4.Part110Tree001
import SchneewolfMath.BusyBeaver.BB4.Part110Tree002
import SchneewolfMath.BusyBeaver.BB4.Part110Tree003
import SchneewolfMath.BusyBeaver.BB4.Part110Tree004
import SchneewolfMath.BusyBeaver.BB4.Part110Tree005
import SchneewolfMath.BusyBeaver.BB4.Part110Tree006
import SchneewolfMath.BusyBeaver.BB4.Part110Tree009
import SchneewolfMath.BusyBeaver.BB4.Part110Tree010
import SchneewolfMath.BusyBeaver.BB4.Part110Tree011
import SchneewolfMath.BusyBeaver.BB4.Part110Tree013
import SchneewolfMath.BusyBeaver.BB4.Part110Tree014
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part110
noncomputable def p4 : PartialMachine 4 := unpackPartial4 13226490
noncomputable def d4 : SubtreeDB4 := (.node 1042419942 ⟨3,4,false,p13,b13⟩ (.node 613589337 ⟨3,4,false,p9,b9⟩ (.node 356290974 ⟨3,4,false,p7,b7⟩ (.node 270524853 ⟨3,4,false,p6,b6⟩ (.node 184758732 ⟨3,4,false,p5,b5⟩ .empty .empty) .empty) (.node 442057095 ⟨3,4,false,p8,b8⟩ .empty .empty)) (.node 785121579 ⟨3,4,false,p11,b11⟩ (.node 699355458 ⟨3,4,false,p10,b10⟩ .empty .empty) (.node 870887700 ⟨3,4,false,p12,b12⟩ .empty .empty))) (.node 1471250547 ⟨3,4,false,p161,b161⟩ (.node 1213952184 ⟨3,4,false,p159,b159⟩ (.node 1128186063 ⟨3,4,false,p158,b158⟩ .empty .empty) (.node 1299718305 ⟨3,4,false,p160,b160⟩ .empty .empty)) (.node 1642782789 ⟨3,4,false,p227,b227⟩ (.node 1557016668 ⟨3,4,false,p226,b226⟩ .empty .empty) (.node 1728548910 ⟨3,4,false,p292,b292⟩ .empty .empty))))
theorem b4 : SubtreeBound4 4 4 false p4 :=
  checkPartition4_sound d4 _ _ _ _ (by decide +kernel)
noncomputable def p296 : PartialMachine 4 := unpackPartial4 14198895
noncomputable def d296 : SubtreeDB4 := (.node 1043392347 ⟨3,4,false,p305,b305⟩ (.node 614561742 ⟨3,4,false,p301,b301⟩ (.node 357263379 ⟨3,4,false,p299,b299⟩ (.node 271497258 ⟨3,4,false,p298,b298⟩ (.node 185731137 ⟨3,4,false,p297,b297⟩ .empty .empty) .empty) (.node 443029500 ⟨3,4,false,p300,b300⟩ .empty .empty)) (.node 786093984 ⟨3,4,false,p303,b303⟩ (.node 700327863 ⟨3,4,false,p302,b302⟩ .empty .empty) (.node 871860105 ⟨3,4,false,p304,b304⟩ .empty .empty))) (.node 1472222952 ⟨3,4,false,p453,b453⟩ (.node 1214924589 ⟨3,4,false,p403,b403⟩ (.node 1129158468 ⟨3,4,false,p402,b402⟩ .empty .empty) (.node 1300690710 ⟨3,4,false,p452,b452⟩ .empty .empty)) (.node 1643755194 ⟨3,4,false,p535,b535⟩ (.node 1557989073 ⟨3,4,false,p534,b534⟩ .empty .empty) (.node 1729521315 ⟨3,4,false,p536,b536⟩ .empty .empty))))
theorem b296 : SubtreeBound4 4 4 false p296 :=
  checkPartition4_sound d296 _ _ _ _ (by decide +kernel)
noncomputable def p537 : PartialMachine 4 := unpackPartial4 14587857
noncomputable def d537 : SubtreeDB4 := (.node 14698989 ⟨3,3,false,p930,b930⟩ (.node 14652684 ⟨3,3,false,p734,b734⟩ (.node 14624901 ⟨3,3,false,p620,b620⟩ (.node 14615640 ⟨3,3,false,p619,b619⟩ (.node 14606379 ⟨3,3,false,p538,b538⟩ .empty .empty) .empty) (.node 14634162 ⟨3,4,false,p621,b621⟩ .empty .empty)) (.node 14671206 ⟨3,3,false,p816,b816⟩ (.node 14661945 ⟨3,3,false,p735,b735⟩ .empty .empty) (.node 14680467 ⟨3,4,false,p817,b817⟩ .empty .empty))) (.node 14745294 ⟨3,3,false,p1158,b1158⟩ (.node 14717511 ⟨3,3,false,p1012,b1012⟩ (.node 14708250 ⟨3,3,false,p1011,b1011⟩ .empty .empty) (.node 14726772 ⟨3,4,false,p1013,b1013⟩ .empty .empty)) (.node 14763816 ⟨3,3,false,p1160,b1160⟩ (.node 14754555 ⟨3,3,false,p1159,b1159⟩ .empty .empty) (.node 14773077 ⟨3,4,false,p1241,b1241⟩ .empty .empty))))
theorem b537 : SubtreeBound4 4 3 false p537 :=
  checkPartition4_sound d537 _ _ _ _ (by decide +kernel)
noncomputable def p1372 : PartialMachine 4 := unpackPartial4 15171300
noncomputable def d1372 : SubtreeDB4 := (.node 1044364752 ⟨3,4,false,p1573,b1573⟩ (.node 615534147 ⟨3,4,false,p1377,b1377⟩ (.node 358235784 ⟨3,4,false,p1375,b1375⟩ (.node 272469663 ⟨3,4,false,p1374,b1374⟩ (.node 186703542 ⟨3,4,false,p1373,b1373⟩ .empty .empty) .empty) (.node 444001905 ⟨3,4,false,p1376,b1376⟩ .empty .empty)) (.node 787066389 ⟨3,4,false,p1507,b1507⟩ (.node 701300268 ⟨3,4,false,p1442,b1442⟩ .empty .empty) (.node 872832510 ⟨3,4,false,p1508,b1508⟩ .empty .empty))) (.node 1473195357 ⟨3,4,false,p1753,b1753⟩ (.node 1215896994 ⟨3,4,false,p1751,b1751⟩ (.node 1130130873 ⟨3,4,false,p1750,b1750⟩ .empty .empty) (.node 1301663115 ⟨3,4,false,p1752,b1752⟩ .empty .empty)) (.node 1644727599 ⟨3,4,false,p2059,b2059⟩ (.node 1558961478 ⟨3,4,false,p1946,b1946⟩ .empty .empty) (.node 1730493720 ⟨3,4,false,p2156,b2156⟩ .empty .empty))))
theorem b1372 : SubtreeBound4 4 4 false p1372 :=
  checkPartition4_sound d1372 _ _ _ _ (by decide +kernel)
noncomputable def p2301 : PartialMachine 4 := unpackPartial4 15560262
noncomputable def d2301 : SubtreeDB4 := (.node 15671394 ⟨3,3,false,p2422,b2422⟩ (.node 15625089 ⟨3,3,false,p2386,b2386⟩ (.node 15597306 ⟨3,3,false,p2304,b2304⟩ (.node 15588045 ⟨3,3,false,p2303,b2303⟩ (.node 15578784 ⟨3,3,false,p2302,b2302⟩ .empty .empty) .empty) (.node 15606567 ⟨3,4,false,p2305,b2305⟩ .empty .empty)) (.node 15643611 ⟨3,3,false,p2388,b2388⟩ (.node 15634350 ⟨3,3,false,p2387,b2387⟩ .empty .empty) (.node 15652872 ⟨3,4,false,p2389,b2389⟩ .empty .empty))) (.node 15717699 ⟨3,3,false,p2746,b2746⟩ (.node 15689916 ⟨3,3,false,p2504,b2504⟩ (.node 15680655 ⟨3,3,false,p2503,b2503⟩ .empty .empty) (.node 15699177 ⟨3,4,false,p2585,b2585⟩ .empty .empty)) (.node 15736221 ⟨3,3,false,p2748,b2748⟩ (.node 15726960 ⟨3,3,false,p2747,b2747⟩ .empty .empty) (.node 15745482 ⟨3,4,false,p2749,b2749⟩ .empty .empty))))
theorem b2301 : SubtreeBound4 4 3 false p2301 :=
  checkPartition4_sound d2301 _ _ _ _ (by decide +kernel)
noncomputable def p2848 : PartialMachine 4 := unpackPartial4 16143705
noncomputable def d2848 : SubtreeDB4 := (.node 1045337157 ⟨3,4,false,p3017,b3017⟩ (.node 616506552 ⟨3,4,false,p3013,b3013⟩ (.node 359208189 ⟨3,4,false,p2963,b2963⟩ (.node 273442068 ⟨3,4,false,p2914,b2914⟩ (.node 187675947 ⟨3,4,false,p2849,b2849⟩ .empty .empty) .empty) (.node 444974310 ⟨3,4,false,p2964,b2964⟩ .empty .empty)) (.node 788038794 ⟨3,4,false,p3015,b3015⟩ (.node 702272673 ⟨3,4,false,p3014,b3014⟩ .empty .empty) (.node 873804915 ⟨3,4,false,p3016,b3016⟩ .empty .empty))) (.node 1474167762 ⟨3,4,false,p3421,b3421⟩ (.node 1216869399 ⟨3,4,false,p3307,b3307⟩ (.node 1131103278 ⟨3,4,false,p3194,b3194⟩ .empty .empty) (.node 1302635520 ⟨3,4,false,p3308,b3308⟩ .empty .empty)) (.node 1645700004 ⟨3,4,false,p3583,b3583⟩ (.node 1559933883 ⟨3,4,false,p3518,b3518⟩ .empty .empty) (.node 1731466125 ⟨3,4,false,p3584,b3584⟩ .empty .empty))))
theorem b2848 : SubtreeBound4 4 4 false p2848 :=
  checkPartition4_sound d2848 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part110
