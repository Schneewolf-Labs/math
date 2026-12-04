import SchneewolfMath.BusyBeaver.BB4.Part039Join000
import SchneewolfMath.BusyBeaver.BB4.Part039Join001
import SchneewolfMath.BusyBeaver.BB4.Part039Tree000
import SchneewolfMath.BusyBeaver.BB4.Part039Tree001
import SchneewolfMath.BusyBeaver.BB4.Part039Tree002
import SchneewolfMath.BusyBeaver.BB4.Part039Tree005
import SchneewolfMath.BusyBeaver.BB4.Part039Tree006
import SchneewolfMath.BusyBeaver.BB4.Part039Tree007
import SchneewolfMath.BusyBeaver.BB4.Part039Tree008
import SchneewolfMath.BusyBeaver.BB4.Part039Tree009
import SchneewolfMath.BusyBeaver.BB4.Part039Tree010
import SchneewolfMath.BusyBeaver.BB4.Part039Tree011
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part039
noncomputable def p4 : PartialMachine 4 := unpackPartial4 1014749
noncomputable def d4 : SubtreeDB4 := (.node 1030208201 ⟨3,4,false,p13,b13⟩ (.node 601377596 ⟨3,4,false,p9,b9⟩ (.node 344079233 ⟨3,4,false,p7,b7⟩ (.node 258313112 ⟨3,4,false,p6,b6⟩ (.node 172546991 ⟨3,4,false,p5,b5⟩ .empty .empty) .empty) (.node 429845354 ⟨3,4,false,p8,b8⟩ .empty .empty)) (.node 772909838 ⟨3,4,false,p11,b11⟩ (.node 687143717 ⟨3,4,false,p10,b10⟩ .empty .empty) (.node 858675959 ⟨3,4,false,p12,b12⟩ .empty .empty))) (.node 1459038806 ⟨3,4,false,p17,b17⟩ (.node 1201740443 ⟨3,4,false,p15,b15⟩ (.node 1115974322 ⟨3,4,false,p14,b14⟩ .empty .empty) (.node 1287506564 ⟨3,4,false,p16,b16⟩ .empty .empty)) (.node 1630571048 ⟨3,4,false,p195,b195⟩ (.node 1544804927 ⟨3,4,false,p66,b66⟩ .empty .empty) (.node 1716337169 ⟨3,4,false,p244,b244⟩ .empty .empty))))
theorem b4 : SubtreeBound4 4 4 false p4 :=
  checkPartition4_sound d4 _ _ _ _ (by decide +kernel)
noncomputable def p248 : PartialMachine 4 := unpackPartial4 1987154
noncomputable def d248 : SubtreeDB4 := (.node 1031180606 ⟨3,4,false,p257,b257⟩ (.node 602350001 ⟨3,4,false,p253,b253⟩ (.node 345051638 ⟨3,4,false,p251,b251⟩ (.node 259285517 ⟨3,4,false,p250,b250⟩ (.node 173519396 ⟨3,4,false,p249,b249⟩ .empty .empty) .empty) (.node 430817759 ⟨3,4,false,p252,b252⟩ .empty .empty)) (.node 773882243 ⟨3,4,false,p255,b255⟩ (.node 688116122 ⟨3,4,false,p254,b254⟩ .empty .empty) (.node 859648364 ⟨3,4,false,p256,b256⟩ .empty .empty))) (.node 1460011211 ⟨3,4,false,p309,b309⟩ (.node 1202712848 ⟨3,4,false,p259,b259⟩ (.node 1116946727 ⟨3,4,false,p258,b258⟩ .empty .empty) (.node 1288478969 ⟨3,4,false,p308,b308⟩ .empty .empty)) (.node 1631543453 ⟨3,4,false,p503,b503⟩ (.node 1545777332 ⟨3,4,false,p310,b310⟩ .empty .empty) (.node 1717309574 ⟨3,4,false,p504,b504⟩ .empty .empty))))
theorem b248 : SubtreeBound4 4 4 false p248 :=
  checkPartition4_sound d248 _ _ _ _ (by decide +kernel)
noncomputable def p508 : PartialMachine 4 := unpackPartial4 2959559
noncomputable def d508 : SubtreeDB4 := (.node 1032153011 ⟨3,4,false,p709,b709⟩ (.node 603322406 ⟨3,4,false,p513,b513⟩ (.node 346024043 ⟨3,4,false,p511,b511⟩ (.node 260257922 ⟨3,4,false,p510,b510⟩ (.node 174491801 ⟨3,4,false,p509,b509⟩ .empty .empty) .empty) (.node 431790164 ⟨3,4,false,p512,b512⟩ .empty .empty)) (.node 774854648 ⟨3,4,false,p579,b579⟩ (.node 689088527 ⟨3,4,false,p578,b578⟩ .empty .empty) (.node 860620769 ⟨3,4,false,p644,b644⟩ .empty .empty))) (.node 1460983616 ⟨3,4,false,p713,b713⟩ (.node 1203685253 ⟨3,4,false,p711,b711⟩ (.node 1117919132 ⟨3,4,false,p710,b710⟩ .empty .empty) (.node 1289451374 ⟨3,4,false,p712,b712⟩ .empty .empty)) (.node 1632515858 ⟨3,4,false,p1003,b1003⟩ (.node 1546749737 ⟨3,4,false,p890,b890⟩ .empty .empty) (.node 1718281979 ⟨3,4,false,p1180,b1180⟩ .empty .empty))))
theorem b508 : SubtreeBound4 4 4 false p508 :=
  checkPartition4_sound d508 _ _ _ _ (by decide +kernel)
noncomputable def p1310 : PartialMachine 4 := unpackPartial4 3543002
noncomputable def d1310 : SubtreeDB4 := (.node 3543254 ⟨3,3,false,p1607,b1607⟩ (.node 3543149 ⟨3,3,false,p1427,b1427⟩ (.node 3543086 ⟨3,3,false,p1313,b1313⟩ (.node 3543065 ⟨3,3,false,p1312,b1312⟩ (.node 3543044 ⟨3,3,false,p1311,b1311⟩ .empty .empty) .empty) (.node 3543107 ⟨3,4,false,p1314,b1314⟩ .empty .empty)) (.node 3543191 ⟨3,3,false,p1429,b1429⟩ (.node 3543170 ⟨3,3,false,p1428,b1428⟩ .empty .empty) (.node 3543212 ⟨3,4,false,p1510,b1510⟩ .empty .empty))) (.node 3543359 ⟨3,3,false,p1819,b1819⟩ (.node 3543296 ⟨3,3,false,p1609,b1609⟩ (.node 3543275 ⟨3,3,false,p1608,b1608⟩ .empty .empty) (.node 3543317 ⟨3,4,false,p1690,b1690⟩ .empty .empty)) (.node 3543401 ⟨3,3,false,p1901,b1901⟩ (.node 3543380 ⟨3,3,false,p1820,b1820⟩ .empty .empty) (.node 3543422 ⟨3,4,false,p1982,b1982⟩ .empty .empty))))
theorem b1310 : SubtreeBound4 4 3 false p1310 :=
  checkPartition4_sound d1310 _ _ _ _ (by decide +kernel)
noncomputable def p2112 : PartialMachine 4 := unpackPartial4 3931964
noncomputable def d2112 : SubtreeDB4 := (.node 1033125416 ⟨3,4,false,p2265,b2265⟩ (.node 604294811 ⟨3,4,false,p2261,b2261⟩ (.node 346996448 ⟨3,4,false,p2163,b2163⟩ (.node 261230327 ⟨3,4,false,p2162,b2162⟩ (.node 175464206 ⟨3,4,false,p2113,b2113⟩ .empty .empty) .empty) (.node 432762569 ⟨3,4,false,p2212,b2212⟩ .empty .empty)) (.node 775827053 ⟨3,4,false,p2263,b2263⟩ (.node 690060932 ⟨3,4,false,p2262,b2262⟩ .empty .empty) (.node 861593174 ⟨3,4,false,p2264,b2264⟩ .empty .empty))) (.node 1461956021 ⟨3,4,false,p2637,b2637⟩ (.node 1204657658 ⟨3,4,false,p2379,b2379⟩ (.node 1118891537 ⟨3,4,false,p2378,b2378⟩ .empty .empty) (.node 1290423779 ⟨3,4,false,p2524,b2524⟩ .empty .empty)) (.node 1633488263 ⟨3,4,false,p2831,b2831⟩ (.node 1547722142 ⟨3,4,false,p2638,b2638⟩ .empty .empty) (.node 1719254384 ⟨3,4,false,p2832,b2832⟩ .empty .empty))))
theorem b2112 : SubtreeBound4 4 4 false p2112 :=
  checkPartition4_sound d2112 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part039
