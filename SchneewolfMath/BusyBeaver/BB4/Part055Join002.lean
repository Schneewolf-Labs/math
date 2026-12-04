import SchneewolfMath.BusyBeaver.BB4.Part055Join000
import SchneewolfMath.BusyBeaver.BB4.Part055Join001
import SchneewolfMath.BusyBeaver.BB4.Part055Tree000
import SchneewolfMath.BusyBeaver.BB4.Part055Tree001
import SchneewolfMath.BusyBeaver.BB4.Part055Tree003
import SchneewolfMath.BusyBeaver.BB4.Part055Tree004
import SchneewolfMath.BusyBeaver.BB4.Part055Tree005
import SchneewolfMath.BusyBeaver.BB4.Part055Tree006
import SchneewolfMath.BusyBeaver.BB4.Part055Tree007
import SchneewolfMath.BusyBeaver.BB4.Part055Tree009
import SchneewolfMath.BusyBeaver.BB4.Part055Tree010
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part055
noncomputable def p4 : PartialMachine 4 := unpackPartial4 1608335
noncomputable def d4 : SubtreeDB4 := (.node 1030801787 ⟨3,4,false,p13,b13⟩ (.node 601971182 ⟨3,4,false,p9,b9⟩ (.node 344672819 ⟨3,4,false,p7,b7⟩ (.node 258906698 ⟨3,4,false,p6,b6⟩ (.node 173140577 ⟨3,4,false,p5,b5⟩ .empty .empty) .empty) (.node 430438940 ⟨3,4,false,p8,b8⟩ .empty .empty)) (.node 773503424 ⟨3,4,false,p11,b11⟩ (.node 687737303 ⟨3,4,false,p10,b10⟩ .empty .empty) (.node 859269545 ⟨3,4,false,p12,b12⟩ .empty .empty))) (.node 1459632392 ⟨3,4,false,p17,b17⟩ (.node 1202334029 ⟨3,4,false,p15,b15⟩ (.node 1116567908 ⟨3,4,false,p14,b14⟩ .empty .empty) (.node 1288100150 ⟨3,4,false,p16,b16⟩ .empty .empty)) (.node 1631164634 ⟨3,4,false,p131,b131⟩ (.node 1545398513 ⟨3,4,false,p18,b18⟩ .empty .empty) (.node 1716930755 ⟨3,4,false,p132,b132⟩ .empty .empty))))
theorem b4 : SubtreeBound4 4 4 false p4 :=
  checkPartition4_sound d4 _ _ _ _ (by decide +kernel)
noncomputable def p136 : PartialMachine 4 := unpackPartial4 1654640
noncomputable def d136 : SubtreeDB4 := (.node 1030848092 ⟨3,4,false,p145,b145⟩ (.node 602017487 ⟨3,4,false,p141,b141⟩ (.node 344719124 ⟨3,4,false,p139,b139⟩ (.node 258953003 ⟨3,4,false,p138,b138⟩ (.node 173186882 ⟨3,4,false,p137,b137⟩ .empty .empty) .empty) (.node 430485245 ⟨3,4,false,p140,b140⟩ .empty .empty)) (.node 773549729 ⟨3,4,false,p143,b143⟩ (.node 687783608 ⟨3,4,false,p142,b142⟩ .empty .empty) (.node 859315850 ⟨3,4,false,p144,b144⟩ .empty .empty))) (.node 1459678697 ⟨3,4,false,p181,b181⟩ (.node 1202380334 ⟨3,4,false,p179,b179⟩ (.node 1116614213 ⟨3,4,false,p146,b146⟩ .empty .empty) (.node 1288146455 ⟨3,4,false,p180,b180⟩ .empty .empty)) (.node 1631210939 ⟨3,4,false,p359,b359⟩ (.node 1545444818 ⟨3,4,false,p182,b182⟩ .empty .empty) (.node 1716977060 ⟨3,4,false,p360,b360⟩ .empty .empty))))
theorem b136 : SubtreeBound4 4 4 false p136 :=
  checkPartition4_sound d136 _ _ _ _ (by decide +kernel)
noncomputable def p364 : PartialMachine 4 := unpackPartial4 1700945
noncomputable def d364 : SubtreeDB4 := (.node 1030894397 ⟨3,4,false,p469,b469⟩ (.node 602063792 ⟨3,4,false,p369,b369⟩ (.node 344765429 ⟨3,4,false,p367,b367⟩ (.node 258999308 ⟨3,4,false,p366,b366⟩ (.node 173233187 ⟨3,4,false,p365,b365⟩ .empty .empty) .empty) (.node 430531550 ⟨3,4,false,p368,b368⟩ .empty .empty)) (.node 773596034 ⟨3,4,false,p403,b403⟩ (.node 687829913 ⟨3,4,false,p402,b402⟩ .empty .empty) (.node 859362155 ⟨3,4,false,p436,b436⟩ .empty .empty))) (.node 1459725002 ⟨3,4,false,p473,b473⟩ (.node 1202426639 ⟨3,4,false,p471,b471⟩ (.node 1116660518 ⟨3,4,false,p470,b470⟩ .empty .empty) (.node 1288192760 ⟨3,4,false,p472,b472⟩ .empty .empty)) (.node 1631257244 ⟨3,4,false,p699,b699⟩ (.node 1545491123 ⟨3,4,false,p570,b570⟩ .empty .empty) (.node 1717023365 ⟨3,4,false,p796,b796⟩ .empty .empty))))
theorem b364 : SubtreeBound4 4 4 false p364 :=
  checkPartition4_sound d364 _ _ _ _ (by decide +kernel)
noncomputable def p894 : PartialMachine 4 := unpackPartial4 1728728
noncomputable def d894 : SubtreeDB4 := (.node 50737940 ⟨3,3,false,p1223,b1223⟩ (.node 30317435 ⟨3,3,false,p1059,b1059⟩ (.node 18065132 ⟨3,3,false,p977,b977⟩ (.node 13981031 ⟨3,3,false,p976,b976⟩ (.node 9896930 ⟨3,3,false,p895,b895⟩ .empty .empty) .empty) (.node 22149233 ⟨3,4,false,p978,b978⟩ .empty .empty)) (.node 38485637 ⟨3,3,false,p1141,b1141⟩ (.node 34401536 ⟨3,3,false,p1140,b1140⟩ .empty .empty) (.node 42569738 ⟨3,4,false,p1142,b1142⟩ .empty .empty))) (.node 71158445 ⟨3,3,false,p1515,b1515⟩ (.node 58906142 ⟨3,3,false,p1305,b1305⟩ (.node 54822041 ⟨3,3,false,p1304,b1304⟩ .empty .empty) (.node 62990243 ⟨3,4,false,p1306,b1306⟩ .empty .empty)) (.node 79326647 ⟨3,3,false,p1597,b1597⟩ (.node 75242546 ⟨3,3,false,p1596,b1596⟩ .empty .empty) (.node 83410748 ⟨3,4,false,p1598,b1598⟩ .empty .empty))))
theorem b894 : SubtreeBound4 4 3 false p894 :=
  checkPartition4_sound d894 _ _ _ _ (by decide +kernel)
noncomputable def p1728 : PartialMachine 4 := unpackPartial4 1747250
noncomputable def d1728 : SubtreeDB4 := (.node 1030940702 ⟨3,4,false,p1881,b1881⟩ (.node 602110097 ⟨3,4,false,p1877,b1877⟩ (.node 344811734 ⟨3,4,false,p1795,b1795⟩ (.node 259045613 ⟨3,4,false,p1794,b1794⟩ (.node 173279492 ⟨3,4,false,p1729,b1729⟩ .empty .empty) .empty) (.node 430577855 ⟨3,4,false,p1844,b1844⟩ .empty .empty)) (.node 773642339 ⟨3,4,false,p1879,b1879⟩ (.node 687876218 ⟨3,4,false,p1878,b1878⟩ .empty .empty) (.node 859408460 ⟨3,4,false,p1880,b1880⟩ .empty .empty))) (.node 1459771307 ⟨3,4,false,p2493,b2493⟩ (.node 1202472944 ⟨3,4,false,p2171,b2171⟩ (.node 1116706823 ⟨3,4,false,p2058,b2058⟩ .empty .empty) (.node 1288239065 ⟨3,4,false,p2348,b2348⟩ .empty .empty)) (.node 1631303549 ⟨3,4,false,p2671,b2671⟩ (.node 1545537428 ⟨3,4,false,p2494,b2494⟩ .empty .empty) (.node 1717069670 ⟨3,4,false,p2672,b2672⟩ .empty .empty))))
theorem b1728 : SubtreeBound4 4 4 false p1728 :=
  checkPartition4_sound d1728 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part055
