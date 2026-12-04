import SchneewolfMath.BusyBeaver.BB4.Part105Join000
import SchneewolfMath.BusyBeaver.BB4.Part105Join001
import SchneewolfMath.BusyBeaver.BB4.Part105Join002
import SchneewolfMath.BusyBeaver.BB4.Part105Join003
import SchneewolfMath.BusyBeaver.BB4.Part105Tree000
import SchneewolfMath.BusyBeaver.BB4.Part105Tree001
import SchneewolfMath.BusyBeaver.BB4.Part105Tree002
import SchneewolfMath.BusyBeaver.BB4.Part105Tree003
import SchneewolfMath.BusyBeaver.BB4.Part105Tree004
import SchneewolfMath.BusyBeaver.BB4.Part105Tree005
import SchneewolfMath.BusyBeaver.BB4.Part105Tree006
import SchneewolfMath.BusyBeaver.BB4.Part105Tree007
import SchneewolfMath.BusyBeaver.BB4.Part105Tree008
import SchneewolfMath.BusyBeaver.BB4.Part105Tree009
import SchneewolfMath.BusyBeaver.BB4.Part105Tree010
import SchneewolfMath.BusyBeaver.BB4.Part105Tree011
import SchneewolfMath.BusyBeaver.BB4.Part105Tree012
import SchneewolfMath.BusyBeaver.BB4.Part105Tree013
import SchneewolfMath.BusyBeaver.BB4.Part105Tree015
import SchneewolfMath.BusyBeaver.BB4.Part105Tree017
import SchneewolfMath.BusyBeaver.BB4.Part105Tree018
import SchneewolfMath.BusyBeaver.BB4.Part105Tree019
import SchneewolfMath.BusyBeaver.BB4.Part105Tree022
import SchneewolfMath.BusyBeaver.BB4.Part105Tree023
import SchneewolfMath.BusyBeaver.BB4.Part105Tree024
import SchneewolfMath.BusyBeaver.BB4.Part105Tree025
import SchneewolfMath.BusyBeaver.BB4.Part105Tree026
import SchneewolfMath.BusyBeaver.BB4.Part105Tree027
import SchneewolfMath.BusyBeaver.BB4.Part105Tree028
import SchneewolfMath.BusyBeaver.BB4.Part105Tree029
import SchneewolfMath.BusyBeaver.BB4.Part105Tree031
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part105
noncomputable def p4 : PartialMachine 4 := unpackPartial4 1103400
noncomputable def d4 : SubtreeDB4 := (.node 1030296852 ⟨3,4,false,p173,b173⟩ (.node 601466247 ⟨3,4,false,p9,b9⟩ (.node 344167884 ⟨3,4,false,p7,b7⟩ (.node 258401763 ⟨3,4,false,p6,b6⟩ (.node 172635642 ⟨3,4,false,p5,b5⟩ .empty .empty) .empty) (.node 429934005 ⟨3,4,false,p8,b8⟩ .empty .empty)) (.node 772998489 ⟨3,4,false,p123,b123⟩ (.node 687232368 ⟨3,4,false,p122,b122⟩ .empty .empty) (.node 858764610 ⟨3,4,false,p124,b124⟩ .empty .empty))) (.node 1459127457 ⟨3,4,false,p273,b273⟩ (.node 1201829094 ⟨3,4,false,p271,b271⟩ (.node 1116062973 ⟨3,4,false,p270,b270⟩ .empty .empty) (.node 1287595215 ⟨3,4,false,p272,b272⟩ .empty .empty)) (.node 1630659699 ⟨3,4,false,p451,b451⟩ (.node 1544893578 ⟨3,4,false,p450,b450⟩ .empty .empty) (.node 1716425820 ⟨3,4,false,p564,b564⟩ .empty .empty))))
theorem b4 : SubtreeBound4 4 4 false p4 :=
  checkPartition4_sound d4 _ _ _ _ (by decide +kernel)
noncomputable def p741 : PartialMachine 4 := unpackPartial4 1492362
noncomputable def d741 : SubtreeDB4 := (.node 1492614 ⟨3,3,false,p846,b846⟩ (.node 1492509 ⟨3,3,false,p794,b794⟩ (.node 1492446 ⟨3,3,false,p744,b744⟩ (.node 1492425 ⟨3,3,false,p743,b743⟩ (.node 1492404 ⟨3,3,false,p742,b742⟩ .empty .empty) .empty) (.node 1492467 ⟨3,4,false,p745,b745⟩ .empty .empty)) (.node 1492551 ⟨3,3,false,p796,b796⟩ (.node 1492530 ⟨3,3,false,p795,b795⟩ .empty .empty) (.node 1492572 ⟨3,4,false,p797,b797⟩ .empty .empty))) (.node 1492719 ⟨3,3,false,p1074,b1074⟩ (.node 1492656 ⟨3,3,false,p928,b928⟩ (.node 1492635 ⟨3,3,false,p927,b927⟩ .empty .empty) (.node 1492677 ⟨3,4,false,p929,b929⟩ .empty .empty)) (.node 1492761 ⟨3,3,false,p1156,b1156⟩ (.node 1492740 ⟨3,3,false,p1155,b1155⟩ .empty .empty) (.node 1492782 ⟨3,4,false,p1157,b1157⟩ .empty .empty))))
theorem b741 : SubtreeBound4 4 3 false p741 :=
  checkPartition4_sound d741 _ _ _ _ (by decide +kernel)
noncomputable def p1303 : PartialMachine 4 := unpackPartial4 1881324
noncomputable def d1303 : SubtreeDB4 := (.node 50890536 ⟨3,3,false,p1392,b1392⟩ (.node 30470031 ⟨3,3,false,p1340,b1340⟩ (.node 18217728 ⟨3,3,false,p1306,b1306⟩ (.node 14133627 ⟨3,3,false,p1305,b1305⟩ (.node 10049526 ⟨3,3,false,p1304,b1304⟩ .empty .empty) .empty) (.node 22301829 ⟨3,4,false,p1307,b1307⟩ .empty .empty)) (.node 38638233 ⟨3,3,false,p1342,b1342⟩ (.node 34554132 ⟨3,3,false,p1341,b1341⟩ .empty .empty) (.node 42722334 ⟨3,4,false,p1343,b1343⟩ .empty .empty))) (.node 71311041 ⟨3,3,false,p1492,b1492⟩ (.node 59058738 ⟨3,3,false,p1394,b1394⟩ (.node 54974637 ⟨3,3,false,p1393,b1393⟩ .empty .empty) (.node 63142839 ⟨3,4,false,p1395,b1395⟩ .empty .empty)) (.node 79479243 ⟨3,3,false,p1574,b1574⟩ (.node 75395142 ⟨3,3,false,p1573,b1573⟩ .empty .empty) (.node 83563344 ⟨3,4,false,p1575,b1575⟩ .empty .empty))))
theorem b1303 : SubtreeBound4 4 3 false p1303 :=
  checkPartition4_sound d1303 _ _ _ _ (by decide +kernel)
noncomputable def p1720 : PartialMachine 4 := unpackPartial4 2075805
noncomputable def d1720 : SubtreeDB4 := (.node 21615138297 ⟨3,4,false,p1921,b1921⟩ (.node 12609695592 ⟨3,4,false,p1821,b1821⟩ (.node 7206429969 ⟨3,4,false,p1723,b1723⟩ (.node 5405341428 ⟨3,4,false,p1722,b1722⟩ (.node 3604252887 ⟨3,4,false,p1721,b1721⟩ .empty .empty) .empty) (.node 9007518510 ⟨3,4,false,p1772,b1772⟩ .empty .empty)) (.node 16211872674 ⟨3,4,false,p1823,b1823⟩ (.node 14410784133 ⟨3,4,false,p1822,b1822⟩ .empty .empty) (.node 18012961215 ⟨3,4,false,p1872,b1872⟩ .empty .empty))) (.node 30620581002 ⟨3,4,false,p2181,b2181⟩ (.node 25217315379 ⟨3,4,false,p2067,b2067⟩ (.node 23416226838 ⟨3,4,false,p2066,b2066⟩ .empty .empty) (.node 27018403920 ⟨3,4,false,p2068,b2068⟩ .empty .empty)) (.node 34222758084 ⟨3,4,false,p2343,b2343⟩ (.node 32421669543 ⟨3,4,false,p2342,b2342⟩ .empty .empty) (.node 36023846625 ⟨3,4,false,p2424,b2424⟩ .empty .empty))))
theorem b1720 : SubtreeBound4 4 4 false p1720 :=
  checkPartition4_sound d1720 _ _ _ _ (by decide +kernel)
noncomputable def p2553 : PartialMachine 4 := unpackPartial4 2464767
noncomputable def d2553 : SubtreeDB4 := (.node 51473979 ⟨3,3,false,p2866,b2866⟩ (.node 31053474 ⟨3,3,false,p2638,b2638⟩ (.node 18801171 ⟨3,3,false,p2556,b2556⟩ (.node 14717070 ⟨3,3,false,p2555,b2555⟩ (.node 10632969 ⟨3,3,false,p2554,b2554⟩ .empty .empty) .empty) (.node 22885272 ⟨3,4,false,p2557,b2557⟩ .empty .empty)) (.node 39221676 ⟨3,3,false,p2720,b2720⟩ (.node 35137575 ⟨3,3,false,p2719,b2719⟩ .empty .empty) (.node 43305777 ⟨3,4,false,p2721,b2721⟩ .empty .empty))) (.node 71894484 ⟨3,3,false,p2966,b2966⟩ (.node 59642181 ⟨3,3,false,p2868,b2868⟩ (.node 55558080 ⟨3,3,false,p2867,b2867⟩ .empty .empty) (.node 63726282 ⟨3,4,false,p2869,b2869⟩ .empty .empty)) (.node 80062686 ⟨3,3,false,p3048,b3048⟩ (.node 75978585 ⟨3,3,false,p3047,b3047⟩ .empty .empty) (.node 84146787 ⟨3,4,false,p3129,b3129⟩ .empty .empty))))
theorem b2553 : SubtreeBound4 4 3 false p2553 :=
  checkPartition4_sound d2553 _ _ _ _ (by decide +kernel)
noncomputable def p3340 : PartialMachine 4 := unpackPartial4 3048210
noncomputable def d3340 : SubtreeDB4 := (.node 1032241662 ⟨3,4,false,p3701,b3701⟩ (.node 603411057 ⟨3,4,false,p3345,b3345⟩ (.node 346112694 ⟨3,4,false,p3343,b3343⟩ (.node 260346573 ⟨3,4,false,p3342,b3342⟩ (.node 174580452 ⟨3,4,false,p3341,b3341⟩ .empty .empty) .empty) (.node 431878815 ⟨3,4,false,p3344,b3344⟩ .empty .empty)) (.node 774943299 ⟨3,4,false,p3491,b3491⟩ (.node 689177178 ⟨3,4,false,p3490,b3490⟩ .empty .empty) (.node 860709420 ⟨3,4,false,p3588,b3588⟩ .empty .empty))) (.node 1461072267 ⟨3,4,false,p3801,b3801⟩ (.node 1203773904 ⟨3,4,false,p3799,b3799⟩ (.node 1118007783 ⟨3,4,false,p3798,b3798⟩ .empty .empty) (.node 1289540025 ⟨3,4,false,p3800,b3800⟩ .empty .empty)) (.node 1632604509 ⟨3,4,false,p4107,b4107⟩ (.node 1546838388 ⟨3,4,false,p4010,b4010⟩ .empty .empty) (.node 1718370630 ⟨3,4,false,p4284,b4284⟩ .empty .empty))))
theorem b3340 : SubtreeBound4 4 4 false p3340 :=
  checkPartition4_sound d3340 _ _ _ _ (by decide +kernel)
noncomputable def p4445 : PartialMachine 4 := unpackPartial4 3437172
noncomputable def d4445 : SubtreeDB4 := (.node 3437424 ⟨3,3,false,p4918,b4918⟩ (.node 3437319 ⟨3,3,false,p4690,b4690⟩ (.node 3437256 ⟨3,3,false,p4448,b4448⟩ (.node 3437235 ⟨3,3,false,p4447,b4447⟩ (.node 3437214 ⟨3,3,false,p4446,b4446⟩ .empty .empty) .empty) (.node 3437277 ⟨3,4,false,p4529,b4529⟩ .empty .empty)) (.node 3437361 ⟨3,3,false,p4692,b4692⟩ (.node 3437340 ⟨3,3,false,p4691,b4691⟩ .empty .empty) (.node 3437382 ⟨3,4,false,p4773,b4773⟩ .empty .empty))) (.node 3437529 ⟨3,3,false,p5258,b5258⟩ (.node 3437466 ⟨3,3,false,p5000,b5000⟩ (.node 3437445 ⟨3,3,false,p4999,b4999⟩ .empty .empty) (.node 3437487 ⟨3,4,false,p5081,b5081⟩ .empty .empty)) (.node 3437571 ⟨3,3,false,p5420,b5420⟩ (.node 3437550 ⟨3,3,false,p5339,b5339⟩ .empty .empty) (.node 3437592 ⟨3,4,false,p5501,b5501⟩ .empty .empty))))
theorem b4445 : SubtreeBound4 4 3 false p4445 :=
  checkPartition4_sound d4445 _ _ _ _ (by decide +kernel)
noncomputable def p5710 : PartialMachine 4 := unpackPartial4 3631653
noncomputable def d5710 : SubtreeDB4 := (.node 52640865 ⟨3,3,false,p5959,b5959⟩ (.node 32220360 ⟨3,3,false,p5795,b5795⟩ (.node 19968057 ⟨3,3,false,p5713,b5713⟩ (.node 15883956 ⟨3,3,false,p5712,b5712⟩ (.node 11799855 ⟨3,3,false,p5711,b5711⟩ .empty .empty) .empty) (.node 24052158 ⟨3,4,false,p5714,b5714⟩ .empty .empty)) (.node 40388562 ⟨3,3,false,p5877,b5877⟩ (.node 36304461 ⟨3,3,false,p5876,b5876⟩ .empty .empty) (.node 44472663 ⟨3,4,false,p5878,b5878⟩ .empty .empty))) (.node 73061370 ⟨3,3,false,p6059,b6059⟩ (.node 60809067 ⟨3,3,false,p5961,b5961⟩ (.node 56724966 ⟨3,3,false,p5960,b5960⟩ .empty .empty) (.node 64893168 ⟨3,4,false,p5962,b5962⟩ .empty .empty)) (.node 81229572 ⟨3,3,false,p6141,b6141⟩ (.node 77145471 ⟨3,3,false,p6140,b6140⟩ .empty .empty) (.node 85313673 ⟨3,4,false,p6142,b6142⟩ .empty .empty))))
theorem b5710 : SubtreeBound4 4 3 false p5710 :=
  checkPartition4_sound d5710 _ _ _ _ (by decide +kernel)
noncomputable def p6271 : PartialMachine 4 := unpackPartial4 3826134
noncomputable def d6271 : SubtreeDB4 := (.node 52835346 ⟨3,3,false,p6568,b6568⟩ (.node 32414841 ⟨3,3,false,p6468,b6468⟩ (.node 20162538 ⟨3,3,false,p6354,b6354⟩ (.node 16078437 ⟨3,3,false,p6353,b6353⟩ (.node 11994336 ⟨3,3,false,p6272,b6272⟩ .empty .empty) .empty) (.node 24246639 ⟨3,4,false,p6355,b6355⟩ .empty .empty)) (.node 40583043 ⟨3,3,false,p6470,b6470⟩ (.node 36498942 ⟨3,3,false,p6469,b6469⟩ .empty .empty) (.node 44667144 ⟨3,4,false,p6471,b6471⟩ .empty .empty))) (.node 73255851 ⟨3,3,false,p6828,b6828⟩ (.node 61003548 ⟨3,3,false,p6650,b6650⟩ (.node 56919447 ⟨3,3,false,p6649,b6649⟩ .empty .empty) (.node 65087649 ⟨3,4,false,p6651,b6651⟩ .empty .empty)) (.node 81424053 ⟨3,3,false,p6910,b6910⟩ (.node 77339952 ⟨3,3,false,p6909,b6909⟩ .empty .empty) (.node 85508154 ⟨3,4,false,p6911,b6911⟩ .empty .empty))))
theorem b6271 : SubtreeBound4 4 3 false p6271 :=
  checkPartition4_sound d6271 _ _ _ _ (by decide +kernel)
noncomputable def p7088 : PartialMachine 4 := unpackPartial4 4020615
noncomputable def d7088 : SubtreeDB4 := (.node 21617083107 ⟨3,4,false,p7689,b7689⟩ (.node 12611640402 ⟨3,4,false,p7461,b7461⟩ (.node 7208374779 ⟨3,4,false,p7251,b7251⟩ (.node 5407286238 ⟨3,4,false,p7250,b7250⟩ (.node 3606197697 ⟨3,4,false,p7089,b7089⟩ .empty .empty) .empty) (.node 9009463320 ⟨3,4,false,p7396,b7396⟩ .empty .empty)) (.node 16213817484 ⟨3,4,false,p7463,b7463⟩ (.node 14412728943 ⟨3,4,false,p7462,b7462⟩ .empty .empty) (.node 18014906025 ⟨3,4,false,p7608,b7608⟩ .empty .empty))) (.node 30622525812 ⟨3,4,false,p8109,b8109⟩ (.node 25219260189 ⟨3,4,false,p7851,b7851⟩ (.node 23418171648 ⟨3,4,false,p7850,b7850⟩ .empty .empty) (.node 27020348730 ⟨3,4,false,p7980,b7980⟩ .empty .empty)) (.node 34224702894 ⟨3,4,false,p8415,b8415⟩ (.node 32423614353 ⟨3,4,false,p8286,b8286⟩ .empty .empty) (.node 36025791435 ⟨3,4,false,p8592,b8592⟩ .empty .empty))))
theorem b7088 : SubtreeBound4 4 4 false p7088 :=
  checkPartition4_sound d7088 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part105
