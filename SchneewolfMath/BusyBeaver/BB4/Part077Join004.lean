import SchneewolfMath.BusyBeaver.BB4.Part077Join000
import SchneewolfMath.BusyBeaver.BB4.Part077Join001
import SchneewolfMath.BusyBeaver.BB4.Part077Join002
import SchneewolfMath.BusyBeaver.BB4.Part077Join003
import SchneewolfMath.BusyBeaver.BB4.Part077Tree000
import SchneewolfMath.BusyBeaver.BB4.Part077Tree001
import SchneewolfMath.BusyBeaver.BB4.Part077Tree002
import SchneewolfMath.BusyBeaver.BB4.Part077Tree003
import SchneewolfMath.BusyBeaver.BB4.Part077Tree004
import SchneewolfMath.BusyBeaver.BB4.Part077Tree005
import SchneewolfMath.BusyBeaver.BB4.Part077Tree006
import SchneewolfMath.BusyBeaver.BB4.Part077Tree008
import SchneewolfMath.BusyBeaver.BB4.Part077Tree009
import SchneewolfMath.BusyBeaver.BB4.Part077Tree010
import SchneewolfMath.BusyBeaver.BB4.Part077Tree011
import SchneewolfMath.BusyBeaver.BB4.Part077Tree012
import SchneewolfMath.BusyBeaver.BB4.Part077Tree013
import SchneewolfMath.BusyBeaver.BB4.Part077Tree014
import SchneewolfMath.BusyBeaver.BB4.Part077Tree015
import SchneewolfMath.BusyBeaver.BB4.Part077Tree016
import SchneewolfMath.BusyBeaver.BB4.Part077Tree019
import SchneewolfMath.BusyBeaver.BB4.Part077Tree020
import SchneewolfMath.BusyBeaver.BB4.Part077Tree021
import SchneewolfMath.BusyBeaver.BB4.Part077Tree022
import SchneewolfMath.BusyBeaver.BB4.Part077Tree023
import SchneewolfMath.BusyBeaver.BB4.Part077Tree024
import SchneewolfMath.BusyBeaver.BB4.Part077Tree025
import SchneewolfMath.BusyBeaver.BB4.Part077Tree027
import SchneewolfMath.BusyBeaver.BB4.Part077Tree028
import SchneewolfMath.BusyBeaver.BB4.Part077Tree029
import SchneewolfMath.BusyBeaver.BB4.Part077Tree031
import SchneewolfMath.BusyBeaver.BB4.Part077Tree033
import SchneewolfMath.BusyBeaver.BB4.Part077Tree034
import SchneewolfMath.BusyBeaver.BB4.Part077Tree035
import SchneewolfMath.BusyBeaver.BB4.Part077Tree036
import SchneewolfMath.BusyBeaver.BB4.Part077Tree037
import SchneewolfMath.BusyBeaver.BB4.Part077Tree038
import SchneewolfMath.BusyBeaver.BB4.Part077Tree040
import SchneewolfMath.BusyBeaver.BB4.Part077Tree042
import SchneewolfMath.BusyBeaver.BB4.Part077Tree043
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part077
noncomputable def p1 : PartialMachine 4 := unpackPartial4 2555162
noncomputable def d1 : SubtreeDB4 := (.node 51564374 ⟨3,3,false,p282,b282⟩ (.node 31143869 ⟨3,3,false,p182,b182⟩ (.node 18891566 ⟨3,3,false,p84,b84⟩ (.node 14807465 ⟨3,3,false,p83,b83⟩ (.node 10723364 ⟨3,3,false,p2,b2⟩ .empty .empty) .empty) (.node 22975667 ⟨3,4,false,p85,b85⟩ .empty .empty)) (.node 39312071 ⟨3,3,false,p184,b184⟩ (.node 35227970 ⟨3,3,false,p183,b183⟩ .empty .empty) (.node 43396172 ⟨3,4,false,p185,b185⟩ .empty .empty))) (.node 71984879 ⟨3,3,false,p510,b510⟩ (.node 59732576 ⟨3,3,false,p364,b364⟩ (.node 55648475 ⟨3,3,false,p363,b363⟩ .empty .empty) (.node 63816677 ⟨3,4,false,p365,b365⟩ .empty .empty)) (.node 80153081 ⟨3,3,false,p592,b592⟩ (.node 76068980 ⟨3,3,false,p511,b511⟩ .empty .empty) (.node 84237182 ⟨3,4,false,p673,b673⟩ .empty .empty))))
theorem b1 : SubtreeBound4 4 3 false p1 :=
  checkPartition4_sound d1 _ _ _ _ (by decide +kernel)
noncomputable def p835 : PartialMachine 4 := unpackPartial4 2573684
noncomputable def d835 : SubtreeDB4 := (.node 51582896 ⟨3,3,false,p1148,b1148⟩ (.node 31162391 ⟨3,3,false,p1016,b1016⟩ (.node 18910088 ⟨3,3,false,p918,b918⟩ (.node 14825987 ⟨3,3,false,p917,b917⟩ (.node 10741886 ⟨3,3,false,p836,b836⟩ .empty .empty) .empty) (.node 22994189 ⟨3,4,false,p919,b919⟩ .empty .empty)) (.node 39330593 ⟨3,3,false,p1018,b1018⟩ (.node 35246492 ⟨3,3,false,p1017,b1017⟩ .empty .empty) (.node 43414694 ⟨3,4,false,p1019,b1019⟩ .empty .empty))) (.node 72003401 ⟨3,3,false,p1376,b1376⟩ (.node 59751098 ⟨3,3,false,p1230,b1230⟩ (.node 55666997 ⟨3,3,false,p1229,b1229⟩ .empty .empty) (.node 63835199 ⟨3,4,false,p1231,b1231⟩ .empty .empty)) (.node 80171603 ⟨3,3,false,p1378,b1378⟩ (.node 76087502 ⟨3,3,false,p1377,b1377⟩ .empty .empty) (.node 84255704 ⟨3,4,false,p1379,b1379⟩ .empty .empty))))
theorem b835 : SubtreeBound4 4 3 false p835 :=
  checkPartition4_sound d835 _ _ _ _ (by decide +kernel)
noncomputable def p1540 : PartialMachine 4 := unpackPartial4 2582945
noncomputable def d1540 : SubtreeDB4 := (.node 1031776397 ⟨3,4,false,p2045,b2045⟩ (.node 602945792 ⟨3,4,false,p1657,b1657⟩ (.node 345647429 ⟨3,4,false,p1543,b1543⟩ (.node 259881308 ⟨3,4,false,p1542,b1542⟩ (.node 174115187 ⟨3,4,false,p1541,b1541⟩ .empty .empty) .empty) (.node 431413550 ⟨3,4,false,p1656,b1656⟩ .empty .empty)) (.node 774478034 ⟨3,4,false,p1771,b1771⟩ (.node 688711913 ⟨3,4,false,p1658,b1658⟩ .empty .empty) (.node 860244155 ⟨3,4,false,p1948,b1948⟩ .empty .empty))) (.node 1460607002 ⟨3,4,false,p2385,b2385⟩ (.node 1203308639 ⟨3,4,false,p2207,b2207⟩ (.node 1117542518 ⟨3,4,false,p2046,b2046⟩ .empty .empty) (.node 1289074760 ⟨3,4,false,p2384,b2384⟩ .empty .empty)) (.node 1632139244 ⟨3,4,false,p2563,b2563⟩ (.node 1546373123 ⟨3,4,false,p2386,b2386⟩ .empty .empty) (.node 1717905365 ⟨3,4,false,p2564,b2564⟩ .empty .empty))))
theorem b1540 : SubtreeBound4 4 4 false p1540 :=
  checkPartition4_sound d1540 _ _ _ _ (by decide +kernel)
noncomputable def p2709 : PartialMachine 4 := unpackPartial4 2601467
noncomputable def d2709 : SubtreeDB4 := (.node 2601719 ⟨3,3,false,p3038,b3038⟩ (.node 2601614 ⟨3,3,false,p2874,b2874⟩ (.node 2601551 ⟨3,3,false,p2712,b2712⟩ (.node 2601530 ⟨3,3,false,p2711,b2711⟩ (.node 2601509 ⟨3,3,false,p2710,b2710⟩ .empty .empty) .empty) (.node 2601572 ⟨3,4,false,p2793,b2793⟩ .empty .empty)) (.node 2601656 ⟨3,3,false,p2876,b2876⟩ (.node 2601635 ⟨3,3,false,p2875,b2875⟩ .empty .empty) (.node 2601677 ⟨3,4,false,p2957,b2957⟩ .empty .empty))) (.node 2601824 ⟨3,3,false,p3362,b3362⟩ (.node 2601761 ⟨3,3,false,p3120,b3120⟩ (.node 2601740 ⟨3,3,false,p3039,b3039⟩ .empty .empty) (.node 2601782 ⟨3,4,false,p3201,b3201⟩ .empty .empty)) (.node 2601866 ⟨3,3,false,p3364,b3364⟩ (.node 2601845 ⟨3,3,false,p3363,b3363⟩ .empty .empty) (.node 2601887 ⟨3,4,false,p3365,b3365⟩ .empty .empty))))
theorem b2709 : SubtreeBound4 4 3 false p2709 :=
  checkPartition4_sound d2709 _ _ _ _ (by decide +kernel)
noncomputable def p3479 : PartialMachine 4 := unpackPartial4 2619989
noncomputable def d3479 : SubtreeDB4 := (.node 51629201 ⟨3,3,false,p3616,b3616⟩ (.node 31208696 ⟨3,3,false,p3580,b3580⟩ (.node 18956393 ⟨3,3,false,p3482,b3482⟩ (.node 14872292 ⟨3,3,false,p3481,b3481⟩ (.node 10788191 ⟨3,3,false,p3480,b3480⟩ .empty .empty) .empty) (.node 23040494 ⟨3,4,false,p3483,b3483⟩ .empty .empty)) (.node 39376898 ⟨3,3,false,p3582,b3582⟩ (.node 35292797 ⟨3,3,false,p3581,b3581⟩ .empty .empty) (.node 43460999 ⟨3,4,false,p3583,b3583⟩ .empty .empty))) (.node 72049706 ⟨3,3,false,p3892,b3892⟩ (.node 59797403 ⟨3,3,false,p3698,b3698⟩ (.node 55713302 ⟨3,3,false,p3697,b3697⟩ .empty .empty) (.node 63881504 ⟨3,4,false,p3699,b3699⟩ .empty .empty)) (.node 80217908 ⟨3,3,false,p3894,b3894⟩ (.node 76133807 ⟨3,3,false,p3893,b3893⟩ .empty .empty) (.node 84302009 ⟨3,4,false,p3895,b3895⟩ .empty .empty))))
theorem b3479 : SubtreeBound4 4 3 false p3479 :=
  checkPartition4_sound d3479 _ _ _ _ (by decide +kernel)
noncomputable def p3992 : PartialMachine 4 := unpackPartial4 2629250
noncomputable def d3992 : SubtreeDB4 := (.node 21615691742 ⟨3,4,false,p4369,b4369⟩ (.node 12610249037 ⟨3,4,false,p4173,b4173⟩ (.node 7206983414 ⟨3,4,false,p3995,b3995⟩ (.node 5405894873 ⟨3,4,false,p3994,b3994⟩ (.node 3604806332 ⟨3,4,false,p3993,b3993⟩ .empty .empty) .empty) (.node 9008071955 ⟨3,4,false,p4092,b4092⟩ .empty .empty)) (.node 16212426119 ⟨3,4,false,p4175,b4175⟩ (.node 14411337578 ⟨3,4,false,p4174,b4174⟩ .empty .empty) (.node 18013514660 ⟨3,4,false,p4288,b4288⟩ .empty .empty))) (.node 30621134447 ⟨3,4,false,p4821,b4821⟩ (.node 25217868824 ⟨3,4,false,p4547,b4547⟩ (.node 23416780283 ⟨3,4,false,p4450,b4450⟩ .empty .empty) (.node 27018957365 ⟨3,4,false,p4676,b4676⟩ .empty .empty)) (.node 34223311529 ⟨3,4,false,p4823,b4823⟩ (.node 32422222988 ⟨3,4,false,p4822,b4822⟩ .empty .empty) (.node 36024400070 ⟨3,4,false,p4824,b4824⟩ .empty .empty))))
theorem b3992 : SubtreeBound4 4 4 false p3992 :=
  checkPartition4_sound d3992 _ _ _ _ (by decide +kernel)
noncomputable def p4922 : PartialMachine 4 := unpackPartial4 2657033
noncomputable def d4922 : SubtreeDB4 := (.node 51666245 ⟨3,3,false,p5299,b5299⟩ (.node 31245740 ⟨3,3,false,p5087,b5087⟩ (.node 18993437 ⟨3,3,false,p5005,b5005⟩ (.node 14909336 ⟨3,3,false,p5004,b5004⟩ (.node 10825235 ⟨3,3,false,p4923,b4923⟩ .empty .empty) .empty) (.node 23077538 ⟨3,4,false,p5006,b5006⟩ .empty .empty)) (.node 39413942 ⟨3,3,false,p5169,b5169⟩ (.node 35329841 ⟨3,3,false,p5168,b5168⟩ .empty .empty) (.node 43498043 ⟨3,4,false,p5170,b5170⟩ .empty .empty))) (.node 72086750 ⟨3,3,false,p5511,b5511⟩ (.node 59834447 ⟨3,3,false,p5381,b5381⟩ (.node 55750346 ⟨3,3,false,p5380,b5380⟩ .empty .empty) (.node 63918548 ⟨3,4,false,p5382,b5382⟩ .empty .empty)) (.node 80254952 ⟨3,3,false,p5593,b5593⟩ (.node 76170851 ⟨3,3,false,p5592,b5592⟩ .empty .empty) (.node 84339053 ⟨3,4,false,p5594,b5594⟩ .empty .empty))))
theorem b4922 : SubtreeBound4 4 3 false p4922 :=
  checkPartition4_sound d4922 _ _ _ _ (by decide +kernel)
noncomputable def p5739 : PartialMachine 4 := unpackPartial4 2666294
noncomputable def d5739 : SubtreeDB4 := (.node 51675506 ⟨3,3,false,p6164,b6164⟩ (.node 31255001 ⟨3,3,false,p5904,b5904⟩ (.node 19002698 ⟨3,3,false,p5822,b5822⟩ (.node 14918597 ⟨3,3,false,p5821,b5821⟩ (.node 10834496 ⟨3,3,false,p5740,b5740⟩ .empty .empty) .empty) (.node 23086799 ⟨3,4,false,p5823,b5823⟩ .empty .empty)) (.node 39423203 ⟨3,3,false,p5986,b5986⟩ (.node 35339102 ⟨3,3,false,p5985,b5985⟩ .empty .empty) (.node 43507304 ⟨3,4,false,p5987,b5987⟩ .empty .empty))) (.node 72096011 ⟨3,3,false,p6392,b6392⟩ (.node 59843708 ⟨3,3,false,p6246,b6246⟩ (.node 55759607 ⟨3,3,false,p6245,b6245⟩ .empty .empty) (.node 63927809 ⟨3,4,false,p6247,b6247⟩ .empty .empty)) (.node 80264213 ⟨3,3,false,p6474,b6474⟩ (.node 76180112 ⟨3,3,false,p6473,b6473⟩ .empty .empty) (.node 84348314 ⟨3,4,false,p6475,b6475⟩ .empty .empty))))
theorem b5739 : SubtreeBound4 4 3 false p5739 :=
  checkPartition4_sound d5739 _ _ _ _ (by decide +kernel)
noncomputable def p6668 : PartialMachine 4 := unpackPartial4 2675555
noncomputable def d6668 : SubtreeDB4 := (.node 1031869007 ⟨3,4,false,p7429,b7429⟩ (.node 603038402 ⟨3,4,false,p6977,b6977⟩ (.node 345740039 ⟨3,4,false,p6863,b6863⟩ (.node 259973918 ⟨3,4,false,p6862,b6862⟩ (.node 174207797 ⟨3,4,false,p6669,b6669⟩ .empty .empty) .empty) (.node 431506160 ⟨3,4,false,p6976,b6976⟩ .empty .empty)) (.node 774570644 ⟨3,4,false,p7139,b7139⟩ (.node 688804523 ⟨3,4,false,p7138,b7138⟩ .empty .empty) (.node 860336765 ⟨3,4,false,p7284,b7284⟩ .empty .empty))) (.node 1460699612 ⟨3,4,false,p7785,b7785⟩ (.node 1203401249 ⟨3,4,false,p7607,b7607⟩ (.node 1117635128 ⟨3,4,false,p7430,b7430⟩ .empty .empty) (.node 1289167370 ⟨3,4,false,p7784,b7784⟩ .empty .empty)) (.node 1632231854 ⟨3,4,false,p8107,b8107⟩ (.node 1546465733 ⟨3,4,false,p7946,b7946⟩ .empty .empty) (.node 1717997975 ⟨3,4,false,p8284,b8284⟩ .empty .empty))))
theorem b6668 : SubtreeBound4 4 4 false p6668 :=
  checkPartition4_sound d6668 _ _ _ _ (by decide +kernel)
noncomputable def p8429 : PartialMachine 4 := unpackPartial4 2694077
noncomputable def d8429 : SubtreeDB4 := (.node 2694329 ⟨3,3,false,p8838,b8838⟩ (.node 2694224 ⟨3,3,false,p8658,b8658⟩ (.node 2694161 ⟨3,3,false,p8432,b8432⟩ (.node 2694140 ⟨3,3,false,p8431,b8431⟩ (.node 2694119 ⟨3,3,false,p8430,b8430⟩ .empty .empty) .empty) (.node 2694182 ⟨3,4,false,p8513,b8513⟩ .empty .empty)) (.node 2694266 ⟨3,3,false,p8660,b8660⟩ (.node 2694245 ⟨3,3,false,p8659,b8659⟩ .empty .empty) (.node 2694287 ⟨3,4,false,p8741,b8741⟩ .empty .empty))) (.node 2694434 ⟨3,3,false,p9114,b9114⟩ (.node 2694371 ⟨3,3,false,p8840,b8840⟩ (.node 2694350 ⟨3,3,false,p8839,b8839⟩ .empty .empty) (.node 2694392 ⟨3,4,false,p8921,b8921⟩ .empty .empty)) (.node 2694476 ⟨3,3,false,p9116,b9116⟩ (.node 2694455 ⟨3,3,false,p9115,b9115⟩ .empty .empty) (.node 2694497 ⟨3,4,false,p9117,b9117⟩ .empty .empty))))
theorem b8429 : SubtreeBound4 4 3 false p8429 :=
  checkPartition4_sound d8429 _ _ _ _ (by decide +kernel)
noncomputable def p9231 : PartialMachine 4 := unpackPartial4 2712599
noncomputable def d9231 : SubtreeDB4 := (.node 51721811 ⟨3,3,false,p9464,b9464⟩ (.node 31301306 ⟨3,3,false,p9396,b9396⟩ (.node 19049003 ⟨3,3,false,p9314,b9314⟩ (.node 14964902 ⟨3,3,false,p9313,b9313⟩ (.node 10880801 ⟨3,3,false,p9232,b9232⟩ .empty .empty) .empty) (.node 23133104 ⟨3,4,false,p9315,b9315⟩ .empty .empty)) (.node 39469508 ⟨3,3,false,p9398,b9398⟩ (.node 35385407 ⟨3,3,false,p9397,b9397⟩ .empty .empty) (.node 43553609 ⟨3,4,false,p9399,b9399⟩ .empty .empty))) (.node 72142316 ⟨3,3,false,p9676,b9676⟩ (.node 59890013 ⟨3,3,false,p9546,b9546⟩ (.node 55805912 ⟨3,3,false,p9545,b9545⟩ .empty .empty) (.node 63974114 ⟨3,4,false,p9547,b9547⟩ .empty .empty)) (.node 80310518 ⟨3,3,false,p9678,b9678⟩ (.node 76226417 ⟨3,3,false,p9677,b9677⟩ .empty .empty) (.node 84394619 ⟨3,4,false,p9679,b9679⟩ .empty .empty))))
theorem b9231 : SubtreeBound4 4 3 false p9231 :=
  checkPartition4_sound d9231 _ _ _ _ (by decide +kernel)
noncomputable def p9776 : PartialMachine 4 := unpackPartial4 2721860
noncomputable def d9776 : SubtreeDB4 := (.node 21615784352 ⟨3,4,false,p10425,b10425⟩ (.node 12610341647 ⟨3,4,false,p10229,b10229⟩ (.node 7207076024 ⟨3,4,false,p10035,b10035⟩ (.node 5405987483 ⟨3,4,false,p9938,b9938⟩ (.node 3604898942 ⟨3,4,false,p9777,b9777⟩ .empty .empty) .empty) (.node 9008164565 ⟨3,4,false,p10132,b10132⟩ .empty .empty)) (.node 16212518729 ⟨3,4,false,p10231,b10231⟩ (.node 14411430188 ⟨3,4,false,p10230,b10230⟩ .empty .empty) (.node 18013607270 ⟨3,4,false,p10344,b10344⟩ .empty .empty))) (.node 30621227057 ⟨3,4,false,p10893,b10893⟩ (.node 25217961434 ⟨3,4,false,p10619,b10619⟩ (.node 23416872893 ⟨3,4,false,p10618,b10618⟩ .empty .empty) (.node 27019049975 ⟨3,4,false,p10748,b10748⟩ .empty .empty)) (.node 34223404139 ⟨3,4,false,p10895,b10895⟩ (.node 32422315598 ⟨3,4,false,p10894,b10894⟩ .empty .empty) (.node 36024492680 ⟨3,4,false,p10896,b10896⟩ .empty .empty))))
theorem b9776 : SubtreeBound4 4 4 false p9776 :=
  checkPartition4_sound d9776 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part077
