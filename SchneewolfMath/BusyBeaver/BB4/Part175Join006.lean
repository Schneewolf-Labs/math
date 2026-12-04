import SchneewolfMath.BusyBeaver.BB4.Part175Join000
import SchneewolfMath.BusyBeaver.BB4.Part175Join001
import SchneewolfMath.BusyBeaver.BB4.Part175Join002
import SchneewolfMath.BusyBeaver.BB4.Part175Join003
import SchneewolfMath.BusyBeaver.BB4.Part175Join004
import SchneewolfMath.BusyBeaver.BB4.Part175Join005
import SchneewolfMath.BusyBeaver.BB4.Part175Tree000
import SchneewolfMath.BusyBeaver.BB4.Part175Tree001
import SchneewolfMath.BusyBeaver.BB4.Part175Tree002
import SchneewolfMath.BusyBeaver.BB4.Part175Tree003
import SchneewolfMath.BusyBeaver.BB4.Part175Tree004
import SchneewolfMath.BusyBeaver.BB4.Part175Tree005
import SchneewolfMath.BusyBeaver.BB4.Part175Tree006
import SchneewolfMath.BusyBeaver.BB4.Part175Tree007
import SchneewolfMath.BusyBeaver.BB4.Part175Tree009
import SchneewolfMath.BusyBeaver.BB4.Part175Tree011
import SchneewolfMath.BusyBeaver.BB4.Part175Tree013
import SchneewolfMath.BusyBeaver.BB4.Part175Tree014
import SchneewolfMath.BusyBeaver.BB4.Part175Tree015
import SchneewolfMath.BusyBeaver.BB4.Part175Tree017
import SchneewolfMath.BusyBeaver.BB4.Part175Tree019
import SchneewolfMath.BusyBeaver.BB4.Part175Tree020
import SchneewolfMath.BusyBeaver.BB4.Part175Tree021
import SchneewolfMath.BusyBeaver.BB4.Part175Tree024
import SchneewolfMath.BusyBeaver.BB4.Part175Tree025
import SchneewolfMath.BusyBeaver.BB4.Part175Tree026
import SchneewolfMath.BusyBeaver.BB4.Part175Tree028
import SchneewolfMath.BusyBeaver.BB4.Part175Tree029
import SchneewolfMath.BusyBeaver.BB4.Part175Tree032
import SchneewolfMath.BusyBeaver.BB4.Part175Tree034
import SchneewolfMath.BusyBeaver.BB4.Part175Tree035
import SchneewolfMath.BusyBeaver.BB4.Part175Tree037
import SchneewolfMath.BusyBeaver.BB4.Part175Tree039
import SchneewolfMath.BusyBeaver.BB4.Part175Tree040
import SchneewolfMath.BusyBeaver.BB4.Part175Tree041
import SchneewolfMath.BusyBeaver.BB4.Part175Tree042
import SchneewolfMath.BusyBeaver.BB4.Part175Tree045
import SchneewolfMath.BusyBeaver.BB4.Part175Tree046
import SchneewolfMath.BusyBeaver.BB4.Part175Tree048
import SchneewolfMath.BusyBeaver.BB4.Part175Tree049
import SchneewolfMath.BusyBeaver.BB4.Part175Tree050
import SchneewolfMath.BusyBeaver.BB4.Part175Tree052
import SchneewolfMath.BusyBeaver.BB4.Part175Tree053
import SchneewolfMath.BusyBeaver.BB4.Part175Tree054
import SchneewolfMath.BusyBeaver.BB4.Part175Tree055
import SchneewolfMath.BusyBeaver.BB4.Part175Tree056
import SchneewolfMath.BusyBeaver.BB4.Part175Tree057
import SchneewolfMath.BusyBeaver.BB4.Part175Tree059
import SchneewolfMath.BusyBeaver.BB4.Part175Tree060
import SchneewolfMath.BusyBeaver.BB4.Part175Tree061
import SchneewolfMath.BusyBeaver.BB4.Part175Tree065
import SchneewolfMath.BusyBeaver.BB4.Part175Tree068
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def p1 : PartialMachine 4 := unpackPartial4 49033926
noncomputable def d1 : SubtreeDB4 := (.node 49034178 ⟨3,3,false,p666,b666⟩ (.node 49034073 ⟨3,3,false,p342,b342⟩ (.node 49034010 ⟨3,3,false,p84,b84⟩ (.node 49033989 ⟨3,3,false,p3,b3⟩ (.node 49033968 ⟨3,3,false,p2,b2⟩ .empty .empty) .empty) (.node 49034031 ⟨3,4,false,p165,b165⟩ .empty .empty)) (.node 49034115 ⟨3,3,false,p424,b424⟩ (.node 49034094 ⟨3,3,false,p343,b343⟩ .empty .empty) (.node 49034136 ⟨3,4,false,p505,b505⟩ .empty .empty))) (.node 49034283 ⟨3,3,false,p958,b958⟩ (.node 49034220 ⟨3,3,false,p748,b748⟩ (.node 49034199 ⟨3,3,false,p667,b667⟩ .empty .empty) (.node 49034241 ⟨3,4,false,p829,b829⟩ .empty .empty)) (.node 49034325 ⟨3,3,false,p960,b960⟩ (.node 49034304 ⟨3,3,false,p959,b959⟩ .empty .empty) (.node 49034346 ⟨3,4,false,p1041,b1041⟩ .empty .empty))))
theorem b1 : SubtreeBound4 4 3 false p1 :=
  checkPartition4_sound d1 _ _ _ _ (by decide +kernel)
noncomputable def p1218 : PartialMachine 4 := unpackPartial4 49043187
noncomputable def d1218 : SubtreeDB4 := (.node 51376959 ⟨3,3,false,p1515,b1515⟩ (.node 50404554 ⟨3,3,false,p1287,b1287⟩ (.node 49821111 ⟨3,3,false,p1221,b1221⟩ (.node 49626630 ⟨3,3,false,p1220,b1220⟩ (.node 49432149 ⟨3,3,false,p1219,b1219⟩ .empty .empty) .empty) (.node 50015592 ⟨3,4,false,p1222,b1222⟩ .empty .empty)) (.node 50793516 ⟨3,3,false,p1369,b1369⟩ (.node 50599035 ⟨3,3,false,p1368,b1368⟩ .empty .empty) (.node 50987997 ⟨3,4,false,p1370,b1370⟩ .empty .empty))) (.node 52349364 ⟨3,3,false,p1615,b1615⟩ (.node 51765921 ⟨3,3,false,p1517,b1517⟩ (.node 51571440 ⟨3,3,false,p1516,b1516⟩ .empty .empty) (.node 51960402 ⟨3,4,false,p1518,b1518⟩ .empty .empty)) (.node 52738326 ⟨3,3,false,p1697,b1697⟩ (.node 52543845 ⟨3,3,false,p1696,b1696⟩ .empty .empty) (.node 52932807 ⟨3,4,false,p1778,b1778⟩ .empty .empty))))
theorem b1218 : SubtreeBound4 4 3 false p1218 :=
  checkPartition4_sound d1218 _ _ _ _ (by decide +kernel)
noncomputable def p1972 : PartialMachine 4 := unpackPartial4 49061709
noncomputable def d1972 : SubtreeDB4 := (.node 21662124201 ⟨3,4,false,p2829,b2829⟩ (.node 12656681496 ⟨3,4,false,p2377,b2377⟩ (.node 7253415873 ⟨3,4,false,p2103,b2103⟩ (.node 5452327332 ⟨3,4,false,p1974,b1974⟩ (.node 3651238791 ⟨3,4,false,p1973,b1973⟩ .empty .empty) .empty) (.node 9054504414 ⟨3,4,false,p2232,b2232⟩ .empty .empty)) (.node 16258858578 ⟨3,4,false,p2523,b2523⟩ (.node 14457770037 ⟨3,4,false,p2378,b2378⟩ .empty .empty) (.node 18059947119 ⟨3,4,false,p2668,b2668⟩ .empty .empty))) (.node 30667566906 ⟨3,4,false,p3217,b3217⟩ (.node 25264301283 ⟨3,4,false,p2959,b2959⟩ (.node 23463212742 ⟨3,4,false,p2830,b2830⟩ .empty .empty) (.node 27065389824 ⟨3,4,false,p3072,b3072⟩ .empty .empty)) (.node 34269743988 ⟨3,4,false,p3331,b3331⟩ (.node 32468655447 ⟨3,4,false,p3330,b3330⟩ .empty .empty) (.node 36070832529 ⟨3,4,false,p3540,b3540⟩ .empty .empty))))
theorem b1972 : SubtreeBound4 4 4 false p1972 :=
  checkPartition4_sound d1972 _ _ _ _ (by decide +kernel)
noncomputable def p3717 : PartialMachine 4 := unpackPartial4 49080231
noncomputable def d3717 : SubtreeDB4 := (.node 49080483 ⟨3,3,false,p4302,b4302⟩ (.node 49080378 ⟨3,3,false,p3962,b3962⟩ (.node 49080315 ⟨3,3,false,p3720,b3720⟩ (.node 49080294 ⟨3,3,false,p3719,b3719⟩ (.node 49080273 ⟨3,3,false,p3718,b3718⟩ .empty .empty) .empty) (.node 49080336 ⟨3,4,false,p3801,b3801⟩ .empty .empty)) (.node 49080420 ⟨3,3,false,p4044,b4044⟩ (.node 49080399 ⟨3,3,false,p3963,b3963⟩ .empty .empty) (.node 49080441 ⟨3,4,false,p4125,b4125⟩ .empty .empty))) (.node 49080588 ⟨3,3,false,p4514,b4514⟩ (.node 49080525 ⟨3,3,false,p4304,b4304⟩ (.node 49080504 ⟨3,3,false,p4303,b4303⟩ .empty .empty) (.node 49080546 ⟨3,4,false,p4385,b4385⟩ .empty .empty)) (.node 49080630 ⟨3,3,false,p4516,b4516⟩ (.node 49080609 ⟨3,3,false,p4515,b4515⟩ .empty .empty) (.node 49080651 ⟨3,4,false,p4597,b4597⟩ .empty .empty))))
theorem b3717 : SubtreeBound4 4 3 false p3717 :=
  checkPartition4_sound d3717 _ _ _ _ (by decide +kernel)
noncomputable def p4742 : PartialMachine 4 := unpackPartial4 49089492
noncomputable def d4742 : SubtreeDB4 := (.node 51423264 ⟨3,3,false,p5263,b5263⟩ (.node 50450859 ⟨3,3,false,p5035,b5035⟩ (.node 49867416 ⟨3,3,false,p4825,b4825⟩ (.node 49672935 ⟨3,3,false,p4824,b4824⟩ (.node 49478454 ⟨3,3,false,p4743,b4743⟩ .empty .empty) .empty) (.node 50061897 ⟨3,4,false,p4826,b4826⟩ .empty .empty)) (.node 50839821 ⟨3,3,false,p5117,b5117⟩ (.node 50645340 ⟨3,3,false,p5116,b5116⟩ .empty .empty) (.node 51034302 ⟨3,4,false,p5118,b5118⟩ .empty .empty))) (.node 52395669 ⟨3,3,false,p5443,b5443⟩ (.node 51812226 ⟨3,3,false,p5265,b5265⟩ (.node 51617745 ⟨3,3,false,p5264,b5264⟩ .empty .empty) (.node 52006707 ⟨3,4,false,p5266,b5266⟩ .empty .empty)) (.node 52784631 ⟨3,3,false,p5525,b5525⟩ (.node 52590150 ⟨3,3,false,p5524,b5524⟩ .empty .empty) (.node 52979112 ⟨3,4,false,p5606,b5606⟩ .empty .empty))))
theorem b4742 : SubtreeBound4 4 3 false p4742 :=
  checkPartition4_sound d4742 _ _ _ _ (by decide +kernel)
noncomputable def p5799 : PartialMachine 4 := unpackPartial4 49098753
noncomputable def d5799 : SubtreeDB4 := (.node 51432525 ⟨3,3,false,p6352,b6352⟩ (.node 50460120 ⟨3,3,false,p6220,b6220⟩ (.node 49876677 ⟨3,3,false,p5962,b5962⟩ (.node 49682196 ⟨3,3,false,p5881,b5881⟩ (.node 49487715 ⟨3,3,false,p5800,b5800⟩ .empty .empty) .empty) (.node 50071158 ⟨3,4,false,p6043,b6043⟩ .empty .empty)) (.node 50849082 ⟨3,3,false,p6222,b6222⟩ (.node 50654601 ⟨3,3,false,p6221,b6221⟩ .empty .empty) (.node 51043563 ⟨3,4,false,p6223,b6223⟩ .empty .empty))) (.node 52404930 ⟨3,3,false,p6708,b6708⟩ (.node 51821487 ⟨3,3,false,p6434,b6434⟩ (.node 51627006 ⟨3,3,false,p6353,b6353⟩ .empty .empty) (.node 52015968 ⟨3,4,false,p6515,b6515⟩ .empty .empty)) (.node 52793892 ⟨3,3,false,p6790,b6790⟩ (.node 52599411 ⟨3,3,false,p6789,b6789⟩ .empty .empty) (.node 52988373 ⟨3,4,false,p6791,b6791⟩ .empty .empty))))
theorem b5799 : SubtreeBound4 4 3 false p5799 :=
  checkPartition4_sound d5799 _ _ _ _ (by decide +kernel)
noncomputable def p6920 : PartialMachine 4 := unpackPartial4 49108014
noncomputable def d6920 : SubtreeDB4 := (.node 21662170506 ⟨3,4,false,p7905,b7905⟩ (.node 12656727801 ⟨3,4,false,p7421,b7421⟩ (.node 7253462178 ⟨3,4,false,p7051,b7051⟩ (.node 5452373637 ⟨3,4,false,p7050,b7050⟩ (.node 3651285096 ⟨3,4,false,p6921,b6921⟩ .empty .empty) .empty) (.node 9054550719 ⟨3,4,false,p7244,b7244⟩ .empty .empty)) (.node 16258904883 ⟨3,4,false,p7599,b7599⟩ (.node 14457816342 ⟨3,4,false,p7422,b7422⟩ .empty .empty) (.node 18059993424 ⟨3,4,false,p7760,b7760⟩ .empty .empty))) (.node 30667613211 ⟨3,4,false,p8501,b8501⟩ (.node 25264347588 ⟨3,4,false,p8099,b8099⟩ (.node 23463259047 ⟨3,4,false,p8098,b8098⟩ .empty .empty) (.node 27065436129 ⟨3,4,false,p8324,b8324⟩ .empty .empty)) (.node 34269790293 ⟨3,4,false,p8631,b8631⟩ (.node 32468701752 ⟨3,4,false,p8630,b8630⟩ .empty .empty) (.node 36070878834 ⟨3,4,false,p8808,b8808⟩ .empty .empty))))
theorem b6920 : SubtreeBound4 4 4 false p6920 :=
  checkPartition4_sound d6920 _ _ _ _ (by decide +kernel)
noncomputable def p8969 : PartialMachine 4 := unpackPartial4 49126536
noncomputable def d8969 : SubtreeDB4 := (.node 49126788 ⟨3,3,false,p9538,b9538⟩ (.node 49126683 ⟨3,3,false,p9310,b9310⟩ (.node 49126620 ⟨3,3,false,p9052,b9052⟩ (.node 49126599 ⟨3,3,false,p8971,b8971⟩ (.node 49126578 ⟨3,3,false,p8970,b8970⟩ .empty .empty) .empty) (.node 49126641 ⟨3,4,false,p9133,b9133⟩ .empty .empty)) (.node 49126725 ⟨3,3,false,p9312,b9312⟩ (.node 49126704 ⟨3,3,false,p9311,b9311⟩ .empty .empty) (.node 49126746 ⟨3,4,false,p9313,b9313⟩ .empty .empty))) (.node 49126893 ⟨3,3,false,p9830,b9830⟩ (.node 49126830 ⟨3,3,false,p9620,b9620⟩ (.node 49126809 ⟨3,3,false,p9539,b9539⟩ .empty .empty) (.node 49126851 ⟨3,4,false,p9701,b9701⟩ .empty .empty)) (.node 49126935 ⟨3,3,false,p9832,b9832⟩ (.node 49126914 ⟨3,3,false,p9831,b9831⟩ .empty .empty) (.node 49126956 ⟨3,4,false,p9833,b9833⟩ .empty .empty))))
theorem b8969 : SubtreeBound4 4 3 false p8969 :=
  checkPartition4_sound d8969 _ _ _ _ (by decide +kernel)
noncomputable def p10010 : PartialMachine 4 := unpackPartial4 49135797
noncomputable def d10010 : SubtreeDB4 := (.node 51469569 ⟨3,3,false,p10307,b10307⟩ (.node 50497164 ⟨3,3,false,p10079,b10079⟩ (.node 49913721 ⟨3,3,false,p10013,b10013⟩ (.node 49719240 ⟨3,3,false,p10012,b10012⟩ (.node 49524759 ⟨3,3,false,p10011,b10011⟩ .empty .empty) .empty) (.node 50108202 ⟨3,4,false,p10014,b10014⟩ .empty .empty)) (.node 50886126 ⟨3,3,false,p10161,b10161⟩ (.node 50691645 ⟨3,3,false,p10160,b10160⟩ .empty .empty) (.node 51080607 ⟨3,4,false,p10162,b10162⟩ .empty .empty))) (.node 52441974 ⟨3,3,false,p10407,b10407⟩ (.node 51858531 ⟨3,3,false,p10309,b10309⟩ (.node 51664050 ⟨3,3,false,p10308,b10308⟩ .empty .empty) (.node 52053012 ⟨3,4,false,p10310,b10310⟩ .empty .empty)) (.node 52830936 ⟨3,3,false,p10489,b10489⟩ (.node 52636455 ⟨3,3,false,p10488,b10488⟩ .empty .empty) (.node 53025417 ⟨3,4,false,p10570,b10570⟩ .empty .empty))))
theorem b10010 : SubtreeBound4 4 3 false p10010 :=
  checkPartition4_sound d10010 _ _ _ _ (by decide +kernel)
noncomputable def p10732 : PartialMachine 4 := unpackPartial4 49154319
noncomputable def d10732 : SubtreeDB4 := (.node 21662216811 ⟨3,4,false,p11573,b11573⟩ (.node 12656774106 ⟨3,4,false,p11121,b11121⟩ (.node 7253508483 ⟨3,4,false,p10863,b10863⟩ (.node 5452419942 ⟨3,4,false,p10734,b10734⟩ (.node 3651331401 ⟨3,4,false,p10733,b10733⟩ .empty .empty) .empty) (.node 9054597024 ⟨3,4,false,p10976,b10976⟩ .empty .empty)) (.node 16258951188 ⟨3,4,false,p11427,b11427⟩ (.node 14457862647 ⟨3,4,false,p11266,b11266⟩ .empty .empty) (.node 18060039729 ⟨3,4,false,p11428,b11428⟩ .empty .empty))) (.node 30667659516 ⟨3,4,false,p11945,b11945⟩ (.node 25264393893 ⟨3,4,false,p11703,b11703⟩ (.node 23463305352 ⟨3,4,false,p11574,b11574⟩ .empty .empty) (.node 27065482434 ⟨3,4,false,p11816,b11816⟩ .empty .empty)) (.node 34269836598 ⟨3,4,false,p12059,b12059⟩ (.node 32468748057 ⟨3,4,false,p12058,b12058⟩ .empty .empty) (.node 36070925139 ⟨3,4,false,p12220,b12220⟩ .empty .empty))))
theorem b10732 : SubtreeBound4 4 4 false p10732 :=
  checkPartition4_sound d10732 _ _ _ _ (by decide +kernel)
noncomputable def p12381 : PartialMachine 4 := unpackPartial4 49172841
noncomputable def d12381 : SubtreeDB4 := (.node 49173093 ⟨3,3,false,p13062,b13062⟩ (.node 49172988 ⟨3,3,false,p12690,b12690⟩ (.node 49172925 ⟨3,3,false,p12384,b12384⟩ (.node 49172904 ⟨3,3,false,p12383,b12383⟩ (.node 49172883 ⟨3,3,false,p12382,b12382⟩ .empty .empty) .empty) (.node 49172946 ⟨3,4,false,p12465,b12465⟩ .empty .empty)) (.node 49173030 ⟨3,3,false,p12772,b12772⟩ (.node 49173009 ⟨3,3,false,p12691,b12691⟩ .empty .empty) (.node 49173051 ⟨3,4,false,p12853,b12853⟩ .empty .empty))) (.node 49173198 ⟨3,3,false,p13338,b13338⟩ (.node 49173135 ⟨3,3,false,p13064,b13064⟩ (.node 49173114 ⟨3,3,false,p13063,b13063⟩ .empty .empty) (.node 49173156 ⟨3,4,false,p13145,b13145⟩ .empty .empty)) (.node 49173240 ⟨3,3,false,p13340,b13340⟩ (.node 49173219 ⟨3,3,false,p13339,b13339⟩ .empty .empty) (.node 49173261 ⟨3,4,false,p13421,b13421⟩ .empty .empty))))
theorem b12381 : SubtreeBound4 4 3 false p12381 :=
  checkPartition4_sound d12381 _ _ _ _ (by decide +kernel)
noncomputable def p13614 : PartialMachine 4 := unpackPartial4 49182102
noncomputable def d13614 : SubtreeDB4 := (.node 49182354 ⟨3,3,false,p14071,b14071⟩ (.node 49182249 ⟨3,3,false,p13907,b13907⟩ (.node 49182186 ⟨3,3,false,p13617,b13617⟩ (.node 49182165 ⟨3,3,false,p13616,b13616⟩ (.node 49182144 ⟨3,3,false,p13615,b13615⟩ .empty .empty) .empty) (.node 49182207 ⟨3,4,false,p13698,b13698⟩ .empty .empty)) (.node 49182291 ⟨3,3,false,p13909,b13909⟩ (.node 49182270 ⟨3,3,false,p13908,b13908⟩ .empty .empty) (.node 49182312 ⟨3,4,false,p13910,b13910⟩ .empty .empty))) (.node 49182459 ⟨3,3,false,p14267,b14267⟩ (.node 49182396 ⟨3,3,false,p14073,b14073⟩ (.node 49182375 ⟨3,3,false,p14072,b14072⟩ .empty .empty) (.node 49182417 ⟨3,4,false,p14074,b14074⟩ .empty .empty)) (.node 49182501 ⟨3,3,false,p14269,b14269⟩ (.node 49182480 ⟨3,3,false,p14268,b14268⟩ .empty .empty) (.node 49182522 ⟨3,4,false,p14270,b14270⟩ .empty .empty))))
theorem b13614 : SubtreeBound4 4 3 false p13614 :=
  checkPartition4_sound d13614 _ _ _ _ (by decide +kernel)
noncomputable def p14415 : PartialMachine 4 := unpackPartial4 49191363
noncomputable def d14415 : SubtreeDB4 := (.node 49191615 ⟨3,3,false,p15176,b15176⟩ (.node 49191510 ⟨3,3,false,p14820,b14820⟩ (.node 49191447 ⟨3,3,false,p14498,b14498⟩ (.node 49191426 ⟨3,3,false,p14417,b14417⟩ (.node 49191405 ⟨3,3,false,p14416,b14416⟩ .empty .empty) .empty) (.node 49191468 ⟨3,4,false,p14579,b14579⟩ .empty .empty)) (.node 49191552 ⟨3,3,false,p14902,b14902⟩ (.node 49191531 ⟨3,3,false,p14821,b14821⟩ .empty .empty) (.node 49191573 ⟨3,4,false,p14983,b14983⟩ .empty .empty))) (.node 49191720 ⟨3,3,false,p15452,b15452⟩ (.node 49191657 ⟨3,3,false,p15258,b15258⟩ (.node 49191636 ⟨3,3,false,p15177,b15177⟩ .empty .empty) (.node 49191678 ⟨3,4,false,p15259,b15259⟩ .empty .empty)) (.node 49191762 ⟨3,3,false,p15534,b15534⟩ (.node 49191741 ⟨3,3,false,p15453,b15453⟩ .empty .empty) (.node 49191783 ⟨3,4,false,p15535,b15535⟩ .empty .empty))))
theorem b14415 : SubtreeBound4 4 3 false p14415 :=
  checkPartition4_sound d14415 _ _ _ _ (by decide +kernel)
noncomputable def p15744 : PartialMachine 4 := unpackPartial4 49200624
noncomputable def d15744 : SubtreeDB4 := (.node 21662263116 ⟨3,4,false,p17049,b17049⟩ (.node 12656820411 ⟨3,4,false,p16437,b16437⟩ (.node 7253554788 ⟨3,4,false,p16083,b16083⟩ (.node 5452466247 ⟨3,4,false,p15890,b15890⟩ (.node 3651377706 ⟨3,4,false,p15745,b15745⟩ .empty .empty) .empty) (.node 9054643329 ⟨3,4,false,p16276,b16276⟩ .empty .empty)) (.node 16258997493 ⟨3,4,false,p16663,b16663⟩ (.node 14457908952 ⟨3,4,false,p16438,b16438⟩ .empty .empty) (.node 18060086034 ⟨3,4,false,p16872,b16872⟩ .empty .empty))) (.node 30667705821 ⟨3,4,false,p17453,b17453⟩ (.node 25264440198 ⟨3,4,false,p17195,b17195⟩ (.node 23463351657 ⟨3,4,false,p17194,b17194⟩ .empty .empty) (.node 27065528739 ⟨3,4,false,p17324,b17324⟩ .empty .empty)) (.node 34269882903 ⟨3,4,false,p17647,b17647⟩ (.node 32468794362 ⟨3,4,false,p17550,b17550⟩ .empty .empty) (.node 36070971444 ⟨3,4,false,p17840,b17840⟩ .empty .empty))))
theorem b15744 : SubtreeBound4 4 4 false p15744 :=
  checkPartition4_sound d15744 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part175
