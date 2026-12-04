import SchneewolfMath.BusyBeaver.BB4.Part063Join000
import SchneewolfMath.BusyBeaver.BB4.Part063Join001
import SchneewolfMath.BusyBeaver.BB4.Part063Join002
import SchneewolfMath.BusyBeaver.BB4.Part063Join003
import SchneewolfMath.BusyBeaver.BB4.Part063Tree000
import SchneewolfMath.BusyBeaver.BB4.Part063Tree001
import SchneewolfMath.BusyBeaver.BB4.Part063Tree003
import SchneewolfMath.BusyBeaver.BB4.Part063Tree004
import SchneewolfMath.BusyBeaver.BB4.Part063Tree005
import SchneewolfMath.BusyBeaver.BB4.Part063Tree006
import SchneewolfMath.BusyBeaver.BB4.Part063Tree007
import SchneewolfMath.BusyBeaver.BB4.Part063Tree008
import SchneewolfMath.BusyBeaver.BB4.Part063Tree009
import SchneewolfMath.BusyBeaver.BB4.Part063Tree010
import SchneewolfMath.BusyBeaver.BB4.Part063Tree011
import SchneewolfMath.BusyBeaver.BB4.Part063Tree013
import SchneewolfMath.BusyBeaver.BB4.Part063Tree014
import SchneewolfMath.BusyBeaver.BB4.Part063Tree015
import SchneewolfMath.BusyBeaver.BB4.Part063Tree016
import SchneewolfMath.BusyBeaver.BB4.Part063Tree017
import SchneewolfMath.BusyBeaver.BB4.Part063Tree018
import SchneewolfMath.BusyBeaver.BB4.Part063Tree019
import SchneewolfMath.BusyBeaver.BB4.Part063Tree020
import SchneewolfMath.BusyBeaver.BB4.Part063Tree021
import SchneewolfMath.BusyBeaver.BB4.Part063Tree022
import SchneewolfMath.BusyBeaver.BB4.Part063Tree025
import SchneewolfMath.BusyBeaver.BB4.Part063Tree026
import SchneewolfMath.BusyBeaver.BB4.Part063Tree027
import SchneewolfMath.BusyBeaver.BB4.Part063Tree028
import SchneewolfMath.BusyBeaver.BB4.Part063Tree029
import SchneewolfMath.BusyBeaver.BB4.Part063Tree030
import SchneewolfMath.BusyBeaver.BB4.Part063Tree031
import SchneewolfMath.BusyBeaver.BB4.Part063Tree032
import SchneewolfMath.BusyBeaver.BB4.Part063Tree033
import SchneewolfMath.BusyBeaver.BB4.Part063Tree034
import SchneewolfMath.BusyBeaver.BB4.Part063Tree036
import SchneewolfMath.BusyBeaver.BB4.Part063Tree039
import SchneewolfMath.BusyBeaver.BB4.Part063Tree040
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part063
noncomputable def p1 : PartialMachine 4 := unpackPartial4 3525362
noncomputable def d1 : SubtreeDB4 := (.node 3525614 ⟨3,3,false,p346,b346⟩ (.node 3525509 ⟨3,3,false,p182,b182⟩ (.node 3525446 ⟨3,3,false,p4,b4⟩ (.node 3525425 ⟨3,3,false,p3,b3⟩ (.node 3525404 ⟨3,3,false,p2,b2⟩ .empty .empty) .empty) (.node 3525467 ⟨3,4,false,p85,b85⟩ .empty .empty)) (.node 3525551 ⟨3,3,false,p184,b184⟩ (.node 3525530 ⟨3,3,false,p183,b183⟩ .empty .empty) (.node 3525572 ⟨3,4,false,p265,b265⟩ .empty .empty))) (.node 3525719 ⟨3,3,false,p462,b462⟩ (.node 3525656 ⟨3,3,false,p348,b348⟩ (.node 3525635 ⟨3,3,false,p347,b347⟩ .empty .empty) (.node 3525677 ⟨3,4,false,p349,b349⟩ .empty .empty)) (.node 3525761 ⟨3,3,false,p544,b544⟩ (.node 3525740 ⟨3,3,false,p463,b463⟩ .empty .empty) (.node 3525782 ⟨3,4,false,p625,b625⟩ .empty .empty))))
theorem b1 : SubtreeBound4 4 3 false p1 :=
  checkPartition4_sound d1 _ _ _ _ (by decide +kernel)
noncomputable def p771 : PartialMachine 4 := unpackPartial4 3543884
noncomputable def d771 : SubtreeDB4 := (.node 52553096 ⟨3,3,false,p924,b924⟩ (.node 32132591 ⟨3,3,false,p824,b824⟩ (.node 19880288 ⟨3,3,false,p774,b774⟩ (.node 15796187 ⟨3,3,false,p773,b773⟩ (.node 11712086 ⟨3,3,false,p772,b772⟩ .empty .empty) .empty) (.node 23964389 ⟨3,4,false,p775,b775⟩ .empty .empty)) (.node 40300793 ⟨3,3,false,p826,b826⟩ (.node 36216692 ⟨3,3,false,p825,b825⟩ .empty .empty) (.node 44384894 ⟨3,4,false,p827,b827⟩ .empty .empty))) (.node 72973601 ⟨3,3,false,p1024,b1024⟩ (.node 60721298 ⟨3,3,false,p926,b926⟩ (.node 56637197 ⟨3,3,false,p925,b925⟩ .empty .empty) (.node 64805399 ⟨3,4,false,p927,b927⟩ .empty .empty)) (.node 81141803 ⟨3,3,false,p1026,b1026⟩ (.node 77057702 ⟨3,3,false,p1025,b1025⟩ .empty .empty) (.node 85225904 ⟨3,4,false,p1027,b1027⟩ .empty .empty))))
theorem b771 : SubtreeBound4 4 3 false p771 :=
  checkPartition4_sound d771 _ _ _ _ (by decide +kernel)
noncomputable def p1204 : PartialMachine 4 := unpackPartial4 3553145
noncomputable def d1204 : SubtreeDB4 := (.node 21616615637 ⟨3,4,false,p1613,b1613⟩ (.node 12611172932 ⟨3,4,false,p1417,b1417⟩ (.node 7207907309 ⟨3,4,false,p1207,b1207⟩ (.node 5406818768 ⟨3,4,false,p1206,b1206⟩ (.node 3605730227 ⟨3,4,false,p1205,b1205⟩ .empty .empty) .empty) (.node 9008995850 ⟨3,4,false,p1336,b1336⟩ .empty .empty)) (.node 16213350014 ⟨3,4,false,p1419,b1419⟩ (.node 14412261473 ⟨3,4,false,p1418,b1418⟩ .empty .empty) (.node 18014438555 ⟨3,4,false,p1532,b1532⟩ .empty .empty))) (.node 30622058342 ⟨3,4,false,p1809,b1809⟩ (.node 25218792719 ⟨3,4,false,p1711,b1711⟩ (.node 23417704178 ⟨3,4,false,p1710,b1710⟩ .empty .empty) (.node 27019881260 ⟨3,4,false,p1712,b1712⟩ .empty .empty)) (.node 34224235424 ⟨3,4,false,p1923,b1923⟩ (.node 32423146883 ⟨3,4,false,p1810,b1810⟩ .empty .empty) (.node 36025323965 ⟨3,4,false,p2052,b2052⟩ .empty .empty))))
theorem b1204 : SubtreeBound4 4 4 false p1204 :=
  checkPartition4_sound d1204 _ _ _ _ (by decide +kernel)
noncomputable def p2183 : PartialMachine 4 := unpackPartial4 3590189
noncomputable def d2183 : SubtreeDB4 := (.node 52599401 ⟨3,3,false,p2496,b2496⟩ (.node 32178896 ⟨3,3,false,p2316,b2316⟩ (.node 19926593 ⟨3,3,false,p2186,b2186⟩ (.node 15842492 ⟨3,3,false,p2185,b2185⟩ (.node 11758391 ⟨3,3,false,p2184,b2184⟩ .empty .empty) .empty) (.node 24010694 ⟨3,4,false,p2187,b2187⟩ .empty .empty)) (.node 40347098 ⟨3,3,false,p2398,b2398⟩ (.node 36262997 ⟨3,3,false,p2397,b2397⟩ .empty .empty) (.node 44431199 ⟨3,4,false,p2399,b2399⟩ .empty .empty))) (.node 73019906 ⟨3,3,false,p2660,b2660⟩ (.node 60767603 ⟨3,3,false,p2498,b2498⟩ (.node 56683502 ⟨3,3,false,p2497,b2497⟩ .empty .empty) (.node 64851704 ⟨3,4,false,p2499,b2499⟩ .empty .empty)) (.node 81188108 ⟨3,3,false,p2742,b2742⟩ (.node 77104007 ⟨3,3,false,p2741,b2741⟩ .empty .empty) (.node 85272209 ⟨3,4,false,p2743,b2743⟩ .empty .empty))))
theorem b2183 : SubtreeBound4 4 3 false p2183 :=
  checkPartition4_sound d2183 _ _ _ _ (by decide +kernel)
noncomputable def p2888 : PartialMachine 4 := unpackPartial4 3599450
noncomputable def d2888 : SubtreeDB4 := (.node 1032792902 ⟨3,4,false,p3457,b3457⟩ (.node 603962297 ⟨3,4,false,p3309,b3309⟩ (.node 346663934 ⟨3,4,false,p3035,b3035⟩ (.node 260897813 ⟨3,4,false,p2890,b2890⟩ (.node 175131692 ⟨3,4,false,p2889,b2889⟩ .empty .empty) .empty) (.node 432430055 ⟨3,4,false,p3212,b3212⟩ .empty .empty)) (.node 775494539 ⟨3,4,false,p3311,b3311⟩ (.node 689728418 ⟨3,4,false,p3310,b3310⟩ .empty .empty) (.node 861260660 ⟨3,4,false,p3456,b3456⟩ .empty .empty))) (.node 1461623507 ⟨3,4,false,p3829,b3829⟩ (.node 1204325144 ⟨3,4,false,p3667,b3667⟩ (.node 1118559023 ⟨3,4,false,p3458,b3458⟩ .empty .empty) (.node 1290091265 ⟨3,4,false,p3668,b3668⟩ .empty .empty)) (.node 1633155749 ⟨3,4,false,p4007,b4007⟩ (.node 1547389628 ⟨3,4,false,p3830,b3830⟩ .empty .empty) (.node 1718921870 ⟨3,4,false,p4184,b4184⟩ .empty .empty))))
theorem b2888 : SubtreeBound4 4 4 false p2888 :=
  checkPartition4_sound d2888 _ _ _ _ (by decide +kernel)
noncomputable def p4185 : PartialMachine 4 := unpackPartial4 3617972
noncomputable def d4185 : SubtreeDB4 := (.node 3618224 ⟨3,3,false,p4594,b4594⟩ (.node 3618119 ⟨3,3,false,p4366,b4366⟩ (.node 3618056 ⟨3,3,false,p4188,b4188⟩ (.node 3618035 ⟨3,3,false,p4187,b4187⟩ (.node 3618014 ⟨3,3,false,p4186,b4186⟩ .empty .empty) .empty) (.node 3618077 ⟨3,4,false,p4269,b4269⟩ .empty .empty)) (.node 3618161 ⟨3,3,false,p4368,b4368⟩ (.node 3618140 ⟨3,3,false,p4367,b4367⟩ .empty .empty) (.node 3618182 ⟨3,4,false,p4449,b4449⟩ .empty .empty))) (.node 3618329 ⟨3,3,false,p4710,b4710⟩ (.node 3618266 ⟨3,3,false,p4596,b4596⟩ (.node 3618245 ⟨3,3,false,p4595,b4595⟩ .empty .empty) (.node 3618287 ⟨3,4,false,p4597,b4597⟩ .empty .empty)) (.node 3618371 ⟨3,3,false,p4712,b4712⟩ (.node 3618350 ⟨3,3,false,p4711,b4711⟩ .empty .empty) (.node 3618392 ⟨3,4,false,p4793,b4793⟩ .empty .empty))))
theorem b4185 : SubtreeBound4 4 3 false p4185 :=
  checkPartition4_sound d4185 _ _ _ _ (by decide +kernel)
noncomputable def p4971 : PartialMachine 4 := unpackPartial4 3636494
noncomputable def d4971 : SubtreeDB4 := (.node 52645706 ⟨3,3,false,p5220,b5220⟩ (.node 32225201 ⟨3,3,false,p5056,b5056⟩ (.node 19972898 ⟨3,3,false,p4974,b4974⟩ (.node 15888797 ⟨3,3,false,p4973,b4973⟩ (.node 11804696 ⟨3,3,false,p4972,b4972⟩ .empty .empty) .empty) (.node 24056999 ⟨3,4,false,p4975,b4975⟩ .empty .empty)) (.node 40393403 ⟨3,3,false,p5138,b5138⟩ (.node 36309302 ⟨3,3,false,p5137,b5137⟩ .empty .empty) (.node 44477504 ⟨3,4,false,p5139,b5139⟩ .empty .empty))) (.node 73066211 ⟨3,3,false,p5320,b5320⟩ (.node 60813908 ⟨3,3,false,p5222,b5222⟩ (.node 56729807 ⟨3,3,false,p5221,b5221⟩ .empty .empty) (.node 64898009 ⟨3,4,false,p5223,b5223⟩ .empty .empty)) (.node 81234413 ⟨3,3,false,p5402,b5402⟩ (.node 77150312 ⟨3,3,false,p5401,b5401⟩ .empty .empty) (.node 85318514 ⟨3,4,false,p5403,b5403⟩ .empty .empty))))
theorem b4971 : SubtreeBound4 4 3 false p4971 :=
  checkPartition4_sound d4971 _ _ _ _ (by decide +kernel)
noncomputable def p5532 : PartialMachine 4 := unpackPartial4 3645755
noncomputable def d5532 : SubtreeDB4 := (.node 21616708247 ⟨3,4,false,p6197,b6197⟩ (.node 12611265542 ⟨3,4,false,p5761,b5761⟩ (.node 7207999919 ⟨3,4,false,p5535,b5535⟩ (.node 5406911378 ⟨3,4,false,p5534,b5534⟩ (.node 3605822837 ⟨3,4,false,p5533,b5533⟩ .empty .empty) .empty) (.node 9009088460 ⟨3,4,false,p5664,b5664⟩ .empty .empty)) (.node 16213442624 ⟨3,4,false,p6019,b6019⟩ (.node 14412354083 ⟨3,4,false,p5922,b5922⟩ .empty .empty) (.node 18014531165 ⟨3,4,false,p6116,b6116⟩ .empty .empty))) (.node 30622150952 ⟨3,4,false,p6409,b6409⟩ (.node 25218885329 ⟨3,4,false,p6311,b6311⟩ (.node 23417796788 ⟨3,4,false,p6310,b6310⟩ .empty .empty) (.node 27019973870 ⟨3,4,false,p6312,b6312⟩ .empty .empty)) (.node 34224328034 ⟨3,4,false,p6587,b6587⟩ (.node 32423239493 ⟨3,4,false,p6586,b6586⟩ .empty .empty) (.node 36025416575 ⟨3,4,false,p6700,b6700⟩ .empty .empty))))
theorem b5532 : SubtreeBound4 4 4 false p5532 :=
  checkPartition4_sound d5532 _ _ _ _ (by decide +kernel)
noncomputable def p6830 : PartialMachine 4 := unpackPartial4 3673538
noncomputable def d6830 : SubtreeDB4 := (.node 52682750 ⟨3,3,false,p7239,b7239⟩ (.node 32262245 ⟨3,3,false,p7075,b7075⟩ (.node 20009942 ⟨3,3,false,p6913,b6913⟩ (.node 15925841 ⟨3,3,false,p6912,b6912⟩ (.node 11841740 ⟨3,3,false,p6831,b6831⟩ .empty .empty) .empty) (.node 24094043 ⟨3,4,false,p6914,b6914⟩ .empty .empty)) (.node 40430447 ⟨3,3,false,p7157,b7157⟩ (.node 36346346 ⟨3,3,false,p7156,b7156⟩ .empty .empty) (.node 44514548 ⟨3,4,false,p7158,b7158⟩ .empty .empty))) (.node 73103255 ⟨3,3,false,p7499,b7499⟩ (.node 60850952 ⟨3,3,false,p7321,b7321⟩ (.node 56766851 ⟨3,3,false,p7320,b7320⟩ .empty .empty) (.node 64935053 ⟨3,4,false,p7322,b7322⟩ .empty .empty)) (.node 81271457 ⟨3,3,false,p7581,b7581⟩ (.node 77187356 ⟨3,3,false,p7580,b7580⟩ .empty .empty) (.node 85355558 ⟨3,4,false,p7582,b7582⟩ .empty .empty))))
theorem b6830 : SubtreeBound4 4 3 false p6830 :=
  checkPartition4_sound d6830 _ _ _ _ (by decide +kernel)
noncomputable def p7711 : PartialMachine 4 := unpackPartial4 3682799
noncomputable def d7711 : SubtreeDB4 := (.node 52692011 ⟨3,3,false,p8120,b8120⟩ (.node 32271506 ⟨3,3,false,p7956,b7956⟩ (.node 20019203 ⟨3,3,false,p7794,b7794⟩ (.node 15935102 ⟨3,3,false,p7793,b7793⟩ (.node 11851001 ⟨3,3,false,p7712,b7712⟩ .empty .empty) .empty) (.node 24103304 ⟨3,4,false,p7795,b7795⟩ .empty .empty)) (.node 40439708 ⟨3,3,false,p8038,b8038⟩ (.node 36355607 ⟨3,3,false,p8037,b8037⟩ .empty .empty) (.node 44523809 ⟨3,4,false,p8039,b8039⟩ .empty .empty))) (.node 73112516 ⟨3,3,false,p8396,b8396⟩ (.node 60860213 ⟨3,3,false,p8202,b8202⟩ (.node 56776112 ⟨3,3,false,p8201,b8201⟩ .empty .empty) (.node 64944314 ⟨3,4,false,p8203,b8203⟩ .empty .empty)) (.node 81280718 ⟨3,3,false,p8478,b8478⟩ (.node 77196617 ⟨3,3,false,p8477,b8477⟩ .empty .empty) (.node 85364819 ⟨3,4,false,p8479,b8479⟩ .empty .empty))))
theorem b7711 : SubtreeBound4 4 3 false p7711 :=
  checkPartition4_sound d7711 _ _ _ _ (by decide +kernel)
noncomputable def p8624 : PartialMachine 4 := unpackPartial4 3692060
noncomputable def d8624 : SubtreeDB4 := (.node 1032885512 ⟨3,4,false,p9193,b9193⟩ (.node 604054907 ⟨3,4,false,p9045,b9045⟩ (.node 346756544 ⟨3,4,false,p8787,b8787⟩ (.node 260990423 ⟨3,4,false,p8786,b8786⟩ (.node 175224302 ⟨3,4,false,p8625,b8625⟩ .empty .empty) .empty) (.node 432522665 ⟨3,4,false,p8916,b8916⟩ .empty .empty)) (.node 775587149 ⟨3,4,false,p9047,b9047⟩ (.node 689821028 ⟨3,4,false,p9046,b9046⟩ .empty .empty) (.node 861353270 ⟨3,4,false,p9192,b9192⟩ .empty .empty))) (.node 1461716117 ⟨3,4,false,p9837,b9837⟩ (.node 1204417754 ⟨3,4,false,p9515,b9515⟩ (.node 1118651633 ⟨3,4,false,p9370,b9370⟩ .empty .empty) (.node 1290183875 ⟨3,4,false,p9692,b9692⟩ .empty .empty)) (.node 1633248359 ⟨3,4,false,p10015,b10015⟩ (.node 1547482238 ⟨3,4,false,p9838,b9838⟩ .empty .empty) (.node 1719014480 ⟨3,4,false,p10192,b10192⟩ .empty .empty))))
theorem b8624 : SubtreeBound4 4 4 false p8624 :=
  checkPartition4_sound d8624 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part063
