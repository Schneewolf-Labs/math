import SchneewolfMath.BusyBeaver.BB4.Part168Join000
import SchneewolfMath.BusyBeaver.BB4.Part168Join001
import SchneewolfMath.BusyBeaver.BB4.Part168Join002
import SchneewolfMath.BusyBeaver.BB4.Part168Join003
import SchneewolfMath.BusyBeaver.BB4.Part168Tree000
import SchneewolfMath.BusyBeaver.BB4.Part168Tree001
import SchneewolfMath.BusyBeaver.BB4.Part168Tree002
import SchneewolfMath.BusyBeaver.BB4.Part168Tree003
import SchneewolfMath.BusyBeaver.BB4.Part168Tree004
import SchneewolfMath.BusyBeaver.BB4.Part168Tree005
import SchneewolfMath.BusyBeaver.BB4.Part168Tree006
import SchneewolfMath.BusyBeaver.BB4.Part168Tree007
import SchneewolfMath.BusyBeaver.BB4.Part168Tree008
import SchneewolfMath.BusyBeaver.BB4.Part168Tree009
import SchneewolfMath.BusyBeaver.BB4.Part168Tree012
import SchneewolfMath.BusyBeaver.BB4.Part168Tree013
import SchneewolfMath.BusyBeaver.BB4.Part168Tree014
import SchneewolfMath.BusyBeaver.BB4.Part168Tree015
import SchneewolfMath.BusyBeaver.BB4.Part168Tree016
import SchneewolfMath.BusyBeaver.BB4.Part168Tree017
import SchneewolfMath.BusyBeaver.BB4.Part168Tree019
import SchneewolfMath.BusyBeaver.BB4.Part168Tree020
import SchneewolfMath.BusyBeaver.BB4.Part168Tree021
import SchneewolfMath.BusyBeaver.BB4.Part168Tree023
import SchneewolfMath.BusyBeaver.BB4.Part168Tree024
import SchneewolfMath.BusyBeaver.BB4.Part168Tree027
import SchneewolfMath.BusyBeaver.BB4.Part168Tree030
import SchneewolfMath.BusyBeaver.BB4.Part168Tree031
import SchneewolfMath.BusyBeaver.BB4.Part168Tree032
import SchneewolfMath.BusyBeaver.BB4.Part168Tree033
import SchneewolfMath.BusyBeaver.BB4.Part168Tree034
import SchneewolfMath.BusyBeaver.BB4.Part168Tree036
import SchneewolfMath.BusyBeaver.BB4.Part168Tree040
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def p4 : PartialMachine 4 := unpackPartial4 13230900
noncomputable def d4 : SubtreeDB4 := (.node 1042424352 ⟨3,4,false,p237,b237⟩ (.node 613593747 ⟨3,4,false,p9,b9⟩ (.node 356295384 ⟨3,4,false,p7,b7⟩ (.node 270529263 ⟨3,4,false,p6,b6⟩ (.node 184763142 ⟨3,4,false,p5,b5⟩ .empty .empty) .empty) (.node 442061505 ⟨3,4,false,p8,b8⟩ .empty .empty)) (.node 785125989 ⟨3,4,false,p155,b155⟩ (.node 699359868 ⟨3,4,false,p154,b154⟩ .empty .empty) (.node 870892110 ⟨3,4,false,p156,b156⟩ .empty .empty))) (.node 1471254957 ⟨3,4,false,p401,b401⟩ (.node 1213956594 ⟨3,4,false,p399,b399⟩ (.node 1128190473 ⟨3,4,false,p398,b398⟩ .empty .empty) (.node 1299722715 ⟨3,4,false,p400,b400⟩ .empty .empty)) (.node 1642787199 ⟨3,4,false,p547,b547⟩ (.node 1557021078 ⟨3,4,false,p546,b546⟩ .empty .empty) (.node 1728553320 ⟨3,4,false,p660,b660⟩ .empty .empty))))
theorem b4 : SubtreeBound4 4 4 false p4 :=
  checkPartition4_sound d4 _ _ _ _ (by decide +kernel)
noncomputable def p837 : PartialMachine 4 := unpackPartial4 13619862
noncomputable def d837 : SubtreeDB4 := (.node 13620114 ⟨3,3,false,p1294,b1294⟩ (.node 13620009 ⟨3,3,false,p954,b954⟩ (.node 13619946 ⟨3,3,false,p840,b840⟩ (.node 13619925 ⟨3,3,false,p839,b839⟩ (.node 13619904 ⟨3,3,false,p838,b838⟩ .empty .empty) .empty) (.node 13619967 ⟨3,4,false,p841,b841⟩ .empty .empty)) (.node 13620051 ⟨3,3,false,p1116,b1116⟩ (.node 13620030 ⟨3,3,false,p1035,b1035⟩ .empty .empty) (.node 13620072 ⟨3,4,false,p1117,b1117⟩ .empty .empty))) (.node 13620219 ⟨3,3,false,p1522,b1522⟩ (.node 13620156 ⟨3,3,false,p1376,b1376⟩ (.node 13620135 ⟨3,3,false,p1375,b1375⟩ .empty .empty) (.node 13620177 ⟨3,4,false,p1377,b1377⟩ .empty .empty)) (.node 13620261 ⟨3,3,false,p1604,b1604⟩ (.node 13620240 ⟨3,3,false,p1603,b1603⟩ .empty .empty) (.node 13620282 ⟨3,4,false,p1605,b1605⟩ .empty .empty))))
theorem b837 : SubtreeBound4 4 3 false p837 :=
  checkPartition4_sound d837 _ _ _ _ (by decide +kernel)
noncomputable def p1798 : PartialMachine 4 := unpackPartial4 13814343
noncomputable def d1798 : SubtreeDB4 := (.node 13925475 ⟨3,3,false,p2015,b2015⟩ (.node 13879170 ⟨3,3,false,p1867,b1867⟩ (.node 13851387 ⟨3,3,false,p1801,b1801⟩ (.node 13842126 ⟨3,3,false,p1800,b1800⟩ (.node 13832865 ⟨3,3,false,p1799,b1799⟩ .empty .empty) .empty) (.node 13860648 ⟨3,4,false,p1802,b1802⟩ .empty .empty)) (.node 13897692 ⟨3,3,false,p1869,b1869⟩ (.node 13888431 ⟨3,3,false,p1868,b1868⟩ .empty .empty) (.node 13906953 ⟨3,4,false,p1870,b1870⟩ .empty .empty))) (.node 13971780 ⟨3,3,false,p2211,b2211⟩ (.node 13943997 ⟨3,3,false,p2097,b2097⟩ (.node 13934736 ⟨3,3,false,p2096,b2096⟩ .empty .empty) (.node 13953258 ⟨3,4,false,p2098,b2098⟩ .empty .empty)) (.node 13990302 ⟨3,3,false,p2213,b2213⟩ (.node 13981041 ⟨3,3,false,p2212,b2212⟩ .empty .empty) (.node 13999563 ⟨3,4,false,p2214,b2214⟩ .empty .empty))))
theorem b1798 : SubtreeBound4 4 3 false p1798 :=
  checkPartition4_sound d1798 _ _ _ _ (by decide +kernel)
noncomputable def p2376 : PartialMachine 4 := unpackPartial4 14203305
noncomputable def d2376 : SubtreeDB4 := (.node 21627265797 ⟨3,4,false,p2993,b2993⟩ (.node 12621823092 ⟨3,4,false,p2541,b2541⟩ (.node 7218557469 ⟨3,4,false,p2379,b2379⟩ (.node 5417468928 ⟨3,4,false,p2378,b2378⟩ (.node 3616380387 ⟨3,4,false,p2377,b2377⟩ .empty .empty) .empty) (.node 9019646010 ⟨3,4,false,p2476,b2476⟩ .empty .empty)) (.node 16224000174 ⟨3,4,false,p2831,b2831⟩ (.node 14422911633 ⟨3,4,false,p2686,b2686⟩ .empty .empty) (.node 18025088715 ⟨3,4,false,p2880,b2880⟩ .empty .empty))) (.node 30632708502 ⟨3,4,false,p3221,b3221⟩ (.node 25229442879 ⟨3,4,false,p3107,b3107⟩ (.node 23428354338 ⟨3,4,false,p3106,b3106⟩ .empty .empty) (.node 27030531420 ⟨3,4,false,p3108,b3108⟩ .empty .empty)) (.node 34234885584 ⟨3,4,false,p3415,b3415⟩ (.node 32433797043 ⟨3,4,false,p3414,b3414⟩ .empty .empty) (.node 36035974125 ⟨3,4,false,p3512,b3512⟩ .empty .empty))))
theorem b2376 : SubtreeBound4 4 4 false p2376 :=
  checkPartition4_sound d2376 _ _ _ _ (by decide +kernel)
noncomputable def p3673 : PartialMachine 4 := unpackPartial4 14592267
noncomputable def d3673 : SubtreeDB4 := (.node 14703399 ⟨3,3,false,p4178,b4178⟩ (.node 14657094 ⟨3,3,false,p3870,b3870⟩ (.node 14629311 ⟨3,3,false,p3756,b3756⟩ (.node 14620050 ⟨3,3,false,p3755,b3755⟩ (.node 14610789 ⟨3,3,false,p3674,b3674⟩ .empty .empty) .empty) (.node 14638572 ⟨3,4,false,p3757,b3757⟩ .empty .empty)) (.node 14675616 ⟨3,3,false,p3952,b3952⟩ (.node 14666355 ⟨3,3,false,p3951,b3951⟩ .empty .empty) (.node 14684877 ⟨3,4,false,p3953,b3953⟩ .empty .empty))) (.node 14749704 ⟨3,3,false,p4406,b4406⟩ (.node 14721921 ⟨3,3,false,p4260,b4260⟩ (.node 14712660 ⟨3,3,false,p4259,b4259⟩ .empty .empty) (.node 14731182 ⟨3,4,false,p4261,b4261⟩ .empty .empty)) (.node 14768226 ⟨3,3,false,p4488,b4488⟩ (.node 14758965 ⟨3,3,false,p4487,b4487⟩ .empty .empty) (.node 14777487 ⟨3,4,false,p4569,b4569⟩ .empty .empty))))
theorem b3673 : SubtreeBound4 4 3 false p3673 :=
  checkPartition4_sound d3673 _ _ _ _ (by decide +kernel)
noncomputable def p4828 : PartialMachine 4 := unpackPartial4 15175710
noncomputable def d4828 : SubtreeDB4 := (.node 1044369162 ⟨3,4,false,p5221,b5221⟩ (.node 615538557 ⟨3,4,false,p4833,b4833⟩ (.node 358240194 ⟨3,4,false,p4831,b4831⟩ (.node 272474073 ⟨3,4,false,p4830,b4830⟩ (.node 186707952 ⟨3,4,false,p4829,b4829⟩ .empty .empty) .empty) (.node 444006315 ⟨3,4,false,p4832,b4832⟩ .empty .empty)) (.node 787070799 ⟨3,4,false,p5107,b5107⟩ (.node 701304678 ⟨3,4,false,p4994,b4994⟩ .empty .empty) (.node 872836920 ⟨3,4,false,p5108,b5108⟩ .empty .empty))) (.node 1473199767 ⟨3,4,false,p5385,b5385⟩ (.node 1215901404 ⟨3,4,false,p5383,b5383⟩ (.node 1130135283 ⟨3,4,false,p5382,b5382⟩ .empty .empty) (.node 1301667525 ⟨3,4,false,p5384,b5384⟩ .empty .empty)) (.node 1644732009 ⟨3,4,false,p5755,b5755⟩ (.node 1558965888 ⟨3,4,false,p5594,b5594⟩ .empty .empty) (.node 1730498130 ⟨3,4,false,p5852,b5852⟩ .empty .empty))))
theorem b4828 : SubtreeBound4 4 4 false p4828 :=
  checkPartition4_sound d4828 _ _ _ _ (by decide +kernel)
noncomputable def p6013 : PartialMachine 4 := unpackPartial4 15564672
noncomputable def d6013 : SubtreeDB4 := (.node 15564924 ⟨3,3,false,p6726,b6726⟩ (.node 15564819 ⟨3,3,false,p6258,b6258⟩ (.node 15564756 ⟨3,3,false,p6096,b6096⟩ (.node 15564735 ⟨3,3,false,p6015,b6015⟩ (.node 15564714 ⟨3,3,false,p6014,b6014⟩ .empty .empty) .empty) (.node 15564777 ⟨3,4,false,p6097,b6097⟩ .empty .empty)) (.node 15564861 ⟨3,3,false,p6420,b6420⟩ (.node 15564840 ⟨3,3,false,p6339,b6339⟩ .empty .empty) (.node 15564882 ⟨3,4,false,p6501,b6501⟩ .empty .empty))) (.node 15565029 ⟨3,3,false,p7066,b7066⟩ (.node 15564966 ⟨3,3,false,p6888,b6888⟩ (.node 15564945 ⟨3,3,false,p6807,b6807⟩ .empty .empty) (.node 15564987 ⟨3,4,false,p6889,b6889⟩ .empty .empty)) (.node 15565071 ⟨3,3,false,p7228,b7228⟩ (.node 15565050 ⟨3,3,false,p7147,b7147⟩ .empty .empty) (.node 15565092 ⟨3,4,false,p7309,b7309⟩ .empty .empty))))
theorem b6013 : SubtreeBound4 4 3 false p6013 :=
  checkPartition4_sound d6013 _ _ _ _ (by decide +kernel)
noncomputable def p7566 : PartialMachine 4 := unpackPartial4 15759153
noncomputable def d7566 : SubtreeDB4 := (.node 15870285 ⟨3,3,false,p7911,b7911⟩ (.node 15823980 ⟨3,3,false,p7763,b7763⟩ (.node 15796197 ⟨3,3,false,p7649,b7649⟩ (.node 15786936 ⟨3,3,false,p7648,b7648⟩ (.node 15777675 ⟨3,3,false,p7567,b7567⟩ .empty .empty) .empty) (.node 15805458 ⟨3,4,false,p7650,b7650⟩ .empty .empty)) (.node 15842502 ⟨3,3,false,p7765,b7765⟩ (.node 15833241 ⟨3,3,false,p7764,b7764⟩ .empty .empty) (.node 15851763 ⟨3,4,false,p7766,b7766⟩ .empty .empty))) (.node 15916590 ⟨3,3,false,p8139,b8139⟩ (.node 15888807 ⟨3,3,false,p7993,b7993⟩ (.node 15879546 ⟨3,3,false,p7992,b7992⟩ .empty .empty) (.node 15898068 ⟨3,4,false,p7994,b7994⟩ .empty .empty)) (.node 15935112 ⟨3,3,false,p8141,b8141⟩ (.node 15925851 ⟨3,3,false,p8140,b8140⟩ .empty .empty) (.node 15944373 ⟨3,4,false,p8142,b8142⟩ .empty .empty))))
theorem b7566 : SubtreeBound4 4 3 false p7566 :=
  checkPartition4_sound d7566 _ _ _ _ (by decide +kernel)
noncomputable def p8303 : PartialMachine 4 := unpackPartial4 15953634
noncomputable def d8303 : SubtreeDB4 := (.node 16064766 ⟨3,3,false,p8504,b8504⟩ (.node 16018461 ⟨3,3,false,p8420,b8420⟩ (.node 15990678 ⟨3,3,false,p8306,b8306⟩ (.node 15981417 ⟨3,3,false,p8305,b8305⟩ (.node 15972156 ⟨3,3,false,p8304,b8304⟩ .empty .empty) .empty) (.node 15999939 ⟨3,4,false,p8307,b8307⟩ .empty .empty)) (.node 16036983 ⟨3,3,false,p8422,b8422⟩ (.node 16027722 ⟨3,3,false,p8421,b8421⟩ .empty .empty) (.node 16046244 ⟨3,4,false,p8423,b8423⟩ .empty .empty))) (.node 16111071 ⟨3,3,false,p8716,b8716⟩ (.node 16083288 ⟨3,3,false,p8586,b8586⟩ (.node 16074027 ⟨3,3,false,p8585,b8585⟩ .empty .empty) (.node 16092549 ⟨3,4,false,p8587,b8587⟩ .empty .empty)) (.node 16129593 ⟨3,3,false,p8798,b8798⟩ (.node 16120332 ⟨3,3,false,p8797,b8797⟩ .empty .empty) (.node 16138854 ⟨3,4,false,p8799,b8799⟩ .empty .empty))))
theorem b8303 : SubtreeBound4 4 3 false p8303 :=
  checkPartition4_sound d8303 _ _ _ _ (by decide +kernel)
noncomputable def p8976 : PartialMachine 4 := unpackPartial4 16148115
noncomputable def d8976 : SubtreeDB4 := (.node 21629210607 ⟨3,4,false,p9913,b9913⟩ (.node 12623767902 ⟨3,4,false,p9349,b9349⟩ (.node 7220502279 ⟨3,4,false,p9299,b9299⟩ (.node 5419413738 ⟨3,4,false,p9138,b9138⟩ (.node 3618325197 ⟨3,4,false,p8977,b8977⟩ .empty .empty) .empty) (.node 9021590820 ⟨3,4,false,p9300,b9300⟩ .empty .empty)) (.node 16225944984 ⟨3,4,false,p9655,b9655⟩ (.node 14424856443 ⟨3,4,false,p9494,b9494⟩ .empty .empty) (.node 18027033525 ⟨3,4,false,p9768,b9768⟩ .empty .empty))) (.node 30634653312 ⟨3,4,false,p10333,b10333⟩ (.node 25231387689 ⟨3,4,false,p10219,b10219⟩ (.node 23430299148 ⟨3,4,false,p10090,b10090⟩ .empty .empty) (.node 27032476230 ⟨3,4,false,p10220,b10220⟩ .empty .empty)) (.node 34236830394 ⟨3,4,false,p10687,b10687⟩ (.node 32435741853 ⟨3,4,false,p10510,b10510⟩ .empty .empty) (.node 36037918935 ⟨3,4,false,p10864,b10864⟩ .empty .empty))))
theorem b8976 : SubtreeBound4 4 4 false p8976 :=
  checkPartition4_sound d8976 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part168
