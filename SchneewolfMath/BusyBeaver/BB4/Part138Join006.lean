import SchneewolfMath.BusyBeaver.BB4.Part138Join000
import SchneewolfMath.BusyBeaver.BB4.Part138Join001
import SchneewolfMath.BusyBeaver.BB4.Part138Join002
import SchneewolfMath.BusyBeaver.BB4.Part138Join003
import SchneewolfMath.BusyBeaver.BB4.Part138Join004
import SchneewolfMath.BusyBeaver.BB4.Part138Join005
import SchneewolfMath.BusyBeaver.BB4.Part138Tree000
import SchneewolfMath.BusyBeaver.BB4.Part138Tree001
import SchneewolfMath.BusyBeaver.BB4.Part138Tree007
import SchneewolfMath.BusyBeaver.BB4.Part138Tree008
import SchneewolfMath.BusyBeaver.BB4.Part138Tree009
import SchneewolfMath.BusyBeaver.BB4.Part138Tree010
import SchneewolfMath.BusyBeaver.BB4.Part138Tree011
import SchneewolfMath.BusyBeaver.BB4.Part138Tree012
import SchneewolfMath.BusyBeaver.BB4.Part138Tree013
import SchneewolfMath.BusyBeaver.BB4.Part138Tree014
import SchneewolfMath.BusyBeaver.BB4.Part138Tree015
import SchneewolfMath.BusyBeaver.BB4.Part138Tree016
import SchneewolfMath.BusyBeaver.BB4.Part138Tree017
import SchneewolfMath.BusyBeaver.BB4.Part138Tree018
import SchneewolfMath.BusyBeaver.BB4.Part138Tree019
import SchneewolfMath.BusyBeaver.BB4.Part138Tree020
import SchneewolfMath.BusyBeaver.BB4.Part138Tree021
import SchneewolfMath.BusyBeaver.BB4.Part138Tree022
import SchneewolfMath.BusyBeaver.BB4.Part138Tree023
import SchneewolfMath.BusyBeaver.BB4.Part138Tree026
import SchneewolfMath.BusyBeaver.BB4.Part138Tree032
import SchneewolfMath.BusyBeaver.BB4.Part138Tree042
import SchneewolfMath.BusyBeaver.BB4.Part138Tree044
import SchneewolfMath.BusyBeaver.BB4.Part138Tree045
import SchneewolfMath.BusyBeaver.BB4.Part138Tree046
import SchneewolfMath.BusyBeaver.BB4.Part138Tree049
import SchneewolfMath.BusyBeaver.BB4.Part138Tree051
import SchneewolfMath.BusyBeaver.BB4.Part138Tree052
import SchneewolfMath.BusyBeaver.BB4.Part138Tree054
import SchneewolfMath.BusyBeaver.BB4.Part138Tree056
import SchneewolfMath.BusyBeaver.BB4.Part138Tree059
import SchneewolfMath.BusyBeaver.BB4.Part138Tree060
import SchneewolfMath.BusyBeaver.BB4.Part138Tree061
import SchneewolfMath.BusyBeaver.BB4.Part138Tree063
import SchneewolfMath.BusyBeaver.BB4.Part138Tree064
import SchneewolfMath.BusyBeaver.BB4.Part138Tree065
import SchneewolfMath.BusyBeaver.BB4.Part138Tree067
import SchneewolfMath.BusyBeaver.BB4.Part138Tree068
import SchneewolfMath.BusyBeaver.BB4.Part138Tree070
import SchneewolfMath.BusyBeaver.BB4.Part138Tree072
import SchneewolfMath.BusyBeaver.BB4.Part138Tree073
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
noncomputable def p1 : PartialMachine 4 := unpackPartial4 174453444
noncomputable def d1 : SubtreeDB4 := (.node 174453696 ⟨3,4,false,p730,b730⟩ (.node 174453591 ⟨3,4,false,p278,b278⟩ (.node 174453528 ⟨3,4,false,p132,b132⟩ (.node 174453507 ⟨3,4,false,p3,b3⟩ (.node 174453486 ⟨3,4,false,p2,b2⟩ .empty .empty) .empty) (.node 174453549 ⟨3,4,false,p277,b277⟩ .empty .empty)) (.node 174453633 ⟨3,4,false,p504,b504⟩ (.node 174453612 ⟨3,4,false,p423,b423⟩ .empty .empty) (.node 174453654 ⟨3,4,false,p649,b649⟩ .empty .empty))) (.node 174453801 ⟨3,4,false,p1310,b1310⟩ (.node 174453738 ⟨3,4,false,p1036,b1036⟩ (.node 174453717 ⟨3,4,false,p923,b923⟩ .empty .empty) (.node 174453759 ⟨3,4,false,p1181,b1181⟩ .empty .empty)) (.node 174453843 ⟨3,4,false,p1536,b1536⟩ (.node 174453822 ⟨3,4,false,p1455,b1455⟩ .empty .empty) (.node 174453864 ⟨3,4,false,p1761,b1761⟩ .empty .empty))))
theorem b1 : SubtreeBound4 4 4 false p1 :=
  checkPartition4_sound d1 _ _ _ _ (by decide +kernel)
noncomputable def p1762 : PartialMachine 4 := unpackPartial4 260219565
noncomputable def d1762 : SubtreeDB4 := (.node 260330697 ⟨3,4,false,p1803,b1803⟩ (.node 260284392 ⟨3,4,false,p1767,b1767⟩ (.node 260256609 ⟨3,4,false,p1765,b1765⟩ (.node 260247348 ⟨3,4,false,p1764,b1764⟩ (.node 260238087 ⟨3,4,false,p1763,b1763⟩ .empty .empty) .empty) (.node 260265870 ⟨3,4,false,p1766,b1766⟩ .empty .empty)) (.node 260302914 ⟨3,4,false,p1801,b1801⟩ (.node 260293653 ⟨3,4,false,p1768,b1768⟩ .empty .empty) (.node 260312175 ⟨3,4,false,p1802,b1802⟩ .empty .empty))) (.node 260377002 ⟨3,4,false,p1983,b1983⟩ (.node 260349219 ⟨3,4,false,p1981,b1981⟩ (.node 260339958 ⟨3,4,false,p1916,b1916⟩ .empty .empty) (.node 260358480 ⟨3,4,false,p1982,b1982⟩ .empty .empty)) (.node 260395524 ⟨3,4,false,p2065,b2065⟩ (.node 260386263 ⟨3,4,false,p1984,b1984⟩ .empty .empty) (.node 260404785 ⟨3,4,false,p2226,b2226⟩ .empty .empty))))
theorem b1762 : SubtreeBound4 4 4 false p1762 :=
  checkPartition4_sound d1762 _ _ _ _ (by decide +kernel)
noncomputable def p2227 : PartialMachine 4 := unpackPartial4 345985686
noncomputable def d2227 : SubtreeDB4 := (.node 394994898 ⟨3,4,false,p2396,b2396⟩ (.node 374574393 ⟨3,4,false,p2232,b2232⟩ (.node 362322090 ⟨3,4,false,p2230,b2230⟩ (.node 358237989 ⟨3,4,false,p2229,b2229⟩ (.node 354153888 ⟨3,4,false,p2228,b2228⟩ .empty .empty) .empty) (.node 366406191 ⟨3,4,false,p2231,b2231⟩ .empty .empty)) (.node 382742595 ⟨3,4,false,p2394,b2394⟩ (.node 378658494 ⟨3,4,false,p2393,b2393⟩ .empty .empty) (.node 386826696 ⟨3,4,false,p2395,b2395⟩ .empty .empty))) (.node 415415403 ⟨3,4,false,p2576,b2576⟩ (.node 403163100 ⟨3,4,false,p2574,b2574⟩ (.node 399078999 ⟨3,4,false,p2573,b2573⟩ .empty .empty) (.node 407247201 ⟨3,4,false,p2575,b2575⟩ .empty .empty)) (.node 423583605 ⟨3,4,false,p2738,b2738⟩ (.node 419499504 ⟨3,4,false,p2737,b2737⟩ .empty .empty) (.node 427667706 ⟨3,4,false,p2867,b2867⟩ .empty .empty))))
theorem b2227 : SubtreeBound4 4 4 false p2227 :=
  checkPartition4_sound d2227 _ _ _ _ (by decide +kernel)
noncomputable def p2868 : PartialMachine 4 := unpackPartial4 431751807
noncomputable def d2868 : SubtreeDB4 := (.node 22044814299 ⟨3,4,false,p3069,b3069⟩ (.node 13039371594 ⟨3,4,false,p2873,b2873⟩ (.node 7636105971 ⟨3,4,false,p2871,b2871⟩ (.node 5835017430 ⟨3,4,false,p2870,b2870⟩ (.node 4033928889 ⟨3,4,false,p2869,b2869⟩ .empty .empty) .empty) (.node 9437194512 ⟨3,4,false,p2872,b2872⟩ .empty .empty)) (.node 16641548676 ⟨3,4,false,p3067,b3067⟩ (.node 14840460135 ⟨3,4,false,p3018,b3018⟩ .empty .empty) (.node 18442637217 ⟨3,4,false,p3068,b3068⟩ .empty .empty))) (.node 31050257004 ⟨3,4,false,p3329,b3329⟩ (.node 25646991381 ⟨3,4,false,p3327,b3327⟩ (.node 23845902840 ⟨3,4,false,p3246,b3246⟩ .empty .empty) (.node 27448079922 ⟨3,4,false,p3328,b3328⟩ .empty .empty)) (.node 34652434086 ⟨3,4,false,p3555,b3555⟩ (.node 32851345545 ⟨3,4,false,p3474,b3474⟩ .empty .empty) (.node 36453522627 ⟨3,4,false,p3700,b3700⟩ .empty .empty))))
theorem b2868 : SubtreeBound4 4 4 false p2868 :=
  checkPartition4_sound d2868 _ _ _ _ (by decide +kernel)
noncomputable def p3701 : PartialMachine 4 := unpackPartial4 603284049
noncomputable def d3701 : SubtreeDB4 := (.node 603284301 ⟨3,4,false,p3870,b3870⟩ (.node 603284196 ⟨3,4,false,p3866,b3866⟩ (.node 603284133 ⟨3,4,false,p3704,b3704⟩ (.node 603284112 ⟨3,4,false,p3703,b3703⟩ (.node 603284091 ⟨3,4,false,p3702,b3702⟩ .empty .empty) .empty) (.node 603284154 ⟨3,4,false,p3865,b3865⟩ .empty .empty)) (.node 603284238 ⟨3,4,false,p3868,b3868⟩ (.node 603284217 ⟨3,4,false,p3867,b3867⟩ .empty .empty) (.node 603284259 ⟨3,4,false,p3869,b3869⟩ .empty .empty))) (.node 603284406 ⟨3,4,false,p4226,b4226⟩ (.node 603284343 ⟨3,4,false,p4064,b4064⟩ (.node 603284322 ⟨3,4,false,p3983,b3983⟩ .empty .empty) (.node 603284364 ⟨3,4,false,p4225,b4225⟩ .empty .empty)) (.node 603284448 ⟨3,4,false,p4228,b4228⟩ (.node 603284427 ⟨3,4,false,p4227,b4227⟩ .empty .empty) (.node 603284469 ⟨3,4,false,p4421,b4421⟩ .empty .empty))))
theorem b3701 : SubtreeBound4 4 4 false p3701 :=
  checkPartition4_sound d3701 _ _ _ _ (by decide +kernel)
noncomputable def p4422 : PartialMachine 4 := unpackPartial4 689050170
noncomputable def d4422 : SubtreeDB4 := (.node 689161302 ⟨3,4,false,p4591,b4591⟩ (.node 689114997 ⟨3,4,false,p4587,b4587⟩ (.node 689087214 ⟨3,4,false,p4425,b4425⟩ (.node 689077953 ⟨3,4,false,p4424,b4424⟩ (.node 689068692 ⟨3,4,false,p4423,b4423⟩ .empty .empty) .empty) (.node 689096475 ⟨3,4,false,p4586,b4586⟩ .empty .empty)) (.node 689133519 ⟨3,4,false,p4589,b4589⟩ (.node 689124258 ⟨3,4,false,p4588,b4588⟩ .empty .empty) (.node 689142780 ⟨3,4,false,p4590,b4590⟩ .empty .empty))) (.node 689207607 ⟨3,4,false,p4979,b4979⟩ (.node 689179824 ⟨3,4,false,p4817,b4817⟩ (.node 689170563 ⟨3,4,false,p4752,b4752⟩ .empty .empty) (.node 689189085 ⟨3,4,false,p4978,b4978⟩ .empty .empty)) (.node 689226129 ⟨3,4,false,p4981,b4981⟩ (.node 689216868 ⟨3,4,false,p4980,b4980⟩ .empty .empty) (.node 689235390 ⟨3,4,false,p5174,b5174⟩ .empty .empty))))
theorem b4422 : SubtreeBound4 4 4 false p4422 :=
  checkPartition4_sound d4422 _ _ _ _ (by decide +kernel)
noncomputable def p5175 : PartialMachine 4 := unpackPartial4 774816291
noncomputable def d5175 : SubtreeDB4 := (.node 823825503 ⟨3,4,false,p5280,b5280⟩ (.node 803404998 ⟨3,4,false,p5276,b5276⟩ (.node 791152695 ⟨3,4,false,p5178,b5178⟩ (.node 787068594 ⟨3,4,false,p5177,b5177⟩ (.node 782984493 ⟨3,4,false,p5176,b5176⟩ .empty .empty) .empty) (.node 795236796 ⟨3,4,false,p5275,b5275⟩ .empty .empty)) (.node 811573200 ⟨3,4,false,p5278,b5278⟩ (.node 807489099 ⟨3,4,false,p5277,b5277⟩ .empty .empty) (.node 815657301 ⟨3,4,false,p5279,b5279⟩ .empty .empty))) (.node 844246008 ⟨3,4,false,p5508,b5508⟩ (.node 831993705 ⟨3,4,false,p5410,b5410⟩ (.node 827909604 ⟨3,4,false,p5409,b5409⟩ .empty .empty) (.node 836077806 ⟨3,4,false,p5507,b5507⟩ .empty .empty)) (.node 852414210 ⟨3,4,false,p5510,b5510⟩ (.node 848330109 ⟨3,4,false,p5509,b5509⟩ .empty .empty) (.node 856498311 ⟨3,4,false,p5639,b5639⟩ .empty .empty))))
theorem b5175 : SubtreeBound4 4 4 false p5175 :=
  checkPartition4_sound d5175 _ _ _ _ (by decide +kernel)
noncomputable def p5640 : PartialMachine 4 := unpackPartial4 860582412
noncomputable def d5640 : SubtreeDB4 := (.node 22473644904 ⟨3,4,false,p5649,b5649⟩ (.node 13468202199 ⟨3,4,false,p5645,b5645⟩ (.node 8064936576 ⟨3,4,false,p5643,b5643⟩ (.node 6263848035 ⟨3,4,false,p5642,b5642⟩ (.node 4462759494 ⟨3,4,false,p5641,b5641⟩ .empty .empty) .empty) (.node 9866025117 ⟨3,4,false,p5644,b5644⟩ .empty .empty)) (.node 17070379281 ⟨3,4,false,p5647,b5647⟩ (.node 15269290740 ⟨3,4,false,p5646,b5646⟩ .empty .empty) (.node 18871467822 ⟨3,4,false,p5648,b5648⟩ .empty .empty))) (.node 31479087609 ⟨3,4,false,p5845,b5845⟩ (.node 26075821986 ⟨3,4,false,p5843,b5843⟩ (.node 24274733445 ⟨3,4,false,p5794,b5794⟩ .empty .empty) (.node 27876910527 ⟨3,4,false,p5844,b5844⟩ .empty .empty)) (.node 35081264691 ⟨3,4,false,p5847,b5847⟩ (.node 33280176150 ⟨3,4,false,p5846,b5846⟩ .empty .empty) (.node 36882353232 ⟨3,4,false,p5928,b5928⟩ .empty .empty))))
theorem b5640 : SubtreeBound4 4 4 false p5640 :=
  checkPartition4_sound d5640 _ _ _ _ (by decide +kernel)
noncomputable def p5929 : PartialMachine 4 := unpackPartial4 1032114654
noncomputable def d5929 : SubtreeDB4 := (.node 1032114906 ⟨3,4,false,p7346,b7346⟩ (.node 1032114801 ⟨3,4,false,p6686,b6686⟩ (.node 1032114738 ⟨3,4,false,p6268,b6268⟩ (.node 1032114717 ⟨3,4,false,p6091,b6091⟩ (.node 1032114696 ⟨3,4,false,p5930,b5930⟩ .empty .empty) .empty) (.node 1032114759 ⟨3,4,false,p6493,b6493⟩ .empty .empty)) (.node 1032114843 ⟨3,4,false,p6864,b6864⟩ (.node 1032114822 ⟨3,4,false,p6687,b6687⟩ .empty .empty) (.node 1032114864 ⟨3,4,false,p7089,b7089⟩ .empty .empty))) (.node 1032115011 ⟨3,4,false,p8150,b8150⟩ (.node 1032114948 ⟨3,4,false,p7748,b7748⟩ (.node 1032114927 ⟨3,4,false,p7507,b7507⟩ .empty .empty) (.node 1032114969 ⟨3,4,false,p7957,b7957⟩ .empty .empty)) (.node 1032115053 ⟨3,4,false,p8328,b8328⟩ (.node 1032115032 ⟨3,4,false,p8151,b8151⟩ .empty .empty) (.node 1032115074 ⟨3,4,false,p8585,b8585⟩ .empty .empty))))
theorem b5929 : SubtreeBound4 4 4 false p5929 :=
  checkPartition4_sound d5929 _ _ _ _ (by decide +kernel)
noncomputable def p8778 : PartialMachine 4 := unpackPartial4 1117880775
noncomputable def d8778 : SubtreeDB4 := (.node 1117991907 ⟨3,4,false,p9907,b9907⟩ (.node 1117945602 ⟨3,4,false,p9263,b9263⟩ (.node 1117917819 ⟨3,4,false,p9053,b9053⟩ (.node 1117908558 ⟨3,4,false,p8956,b8956⟩ (.node 1117899297 ⟨3,4,false,p8779,b8779⟩ .empty .empty) .empty) (.node 1117927080 ⟨3,4,false,p9150,b9150⟩ .empty .empty)) (.node 1117964124 ⟨3,4,false,p9553,b9553⟩ (.node 1117954863 ⟨3,4,false,p9456,b9456⟩ .empty .empty) (.node 1117973385 ⟨3,4,false,p9650,b9650⟩ .empty .empty))) (.node 1118038212 ⟨3,4,false,p10455,b10455⟩ (.node 1118010429 ⟨3,4,false,p10197,b10197⟩ (.node 1118001168 ⟨3,4,false,p10100,b10100⟩ .empty .empty) (.node 1118019690 ⟨3,4,false,p10310,b10310⟩ .empty .empty)) (.node 1118056734 ⟨3,4,false,p10601,b10601⟩ (.node 1118047473 ⟨3,4,false,p10600,b10600⟩ .empty .empty) (.node 1118065995 ⟨3,4,false,p10810,b10810⟩ .empty .empty))))
theorem b8778 : SubtreeBound4 4 4 false p8778 :=
  checkPartition4_sound d8778 _ _ _ _ (by decide +kernel)
noncomputable def p11019 : PartialMachine 4 := unpackPartial4 1203646896
noncomputable def d11019 : SubtreeDB4 := (.node 1252656108 ⟨3,4,false,p11492,b11492⟩ (.node 1232235603 ⟨3,4,false,p11184,b11184⟩ (.node 1219983300 ⟨3,4,false,p11182,b11182⟩ (.node 1215899199 ⟨3,4,false,p11181,b11181⟩ (.node 1211815098 ⟨3,4,false,p11020,b11020⟩ .empty .empty) .empty) (.node 1224067401 ⟨3,4,false,p11183,b11183⟩ .empty .empty)) (.node 1240403805 ⟨3,4,false,p11394,b11394⟩ (.node 1236319704 ⟨3,4,false,p11281,b11281⟩ .empty .empty) (.node 1244487906 ⟨3,4,false,p11395,b11395⟩ .empty .empty))) (.node 1273076613 ⟨3,4,false,p11704,b11704⟩ (.node 1260824310 ⟨3,4,false,p11702,b11702⟩ (.node 1256740209 ⟨3,4,false,p11701,b11701⟩ .empty .empty) (.node 1264908411 ⟨3,4,false,p11703,b11703⟩ .empty .empty)) (.node 1281244815 ⟨3,4,false,p12026,b12026⟩ (.node 1277160714 ⟨3,4,false,p11881,b11881⟩ .empty .empty) (.node 1285328916 ⟨3,4,false,p12171,b12171⟩ .empty .empty))))
theorem b11019 : SubtreeBound4 4 4 false p11019 :=
  checkPartition4_sound d11019 _ _ _ _ (by decide +kernel)
noncomputable def p12316 : PartialMachine 4 := unpackPartial4 1289413017
noncomputable def d12316 : SubtreeDB4 := (.node 22902475509 ⟨3,4,false,p12821,b12821⟩ (.node 13897032804 ⟨3,4,false,p12465,b12465⟩ (.node 8493767181 ⟨3,4,false,p12463,b12463⟩ (.node 6692678640 ⟨3,4,false,p12462,b12462⟩ (.node 4891590099 ⟨3,4,false,p12317,b12317⟩ .empty .empty) .empty) (.node 10294855722 ⟨3,4,false,p12464,b12464⟩ .empty .empty)) (.node 17499209886 ⟨3,4,false,p12723,b12723⟩ (.node 15698121345 ⟨3,4,false,p12594,b12594⟩ .empty .empty) (.node 19300298427 ⟨3,4,false,p12820,b12820⟩ .empty .empty))) (.node 31907918214 ⟨3,4,false,p13177,b13177⟩ (.node 26504652591 ⟨3,4,false,p13175,b13175⟩ (.node 24703564050 ⟨3,4,false,p13030,b13030⟩ .empty .empty) (.node 28305741132 ⟨3,4,false,p13176,b13176⟩ .empty .empty)) (.node 35510095296 ⟨3,4,false,p13531,b13531⟩ (.node 33709006755 ⟨3,4,false,p13354,b13354⟩ .empty .empty) (.node 37311183837 ⟨3,4,false,p13676,b13676⟩ .empty .empty))))
theorem b12316 : SubtreeBound4 4 4 false p12316 :=
  checkPartition4_sound d12316 _ _ _ _ (by decide +kernel)
noncomputable def p13677 : PartialMachine 4 := unpackPartial4 1460945259
noncomputable def d13677 : SubtreeDB4 := (.node 1460945511 ⟨3,4,false,p14022,b14022⟩ (.node 1460945406 ⟨3,4,false,p14018,b14018⟩ (.node 1460945343 ⟨3,4,false,p13792,b13792⟩ (.node 1460945322 ⟨3,4,false,p13679,b13679⟩ (.node 1460945301 ⟨3,4,false,p13678,b13678⟩ .empty .empty) .empty) (.node 1460945364 ⟨3,4,false,p13905,b13905⟩ .empty .empty)) (.node 1460945448 ⟨3,4,false,p14020,b14020⟩ (.node 1460945427 ⟨3,4,false,p14019,b14019⟩ .empty .empty) (.node 1460945469 ⟨3,4,false,p14021,b14021⟩ .empty .empty))) (.node 1460945616 ⟨3,4,false,p14778,b14778⟩ (.node 1460945553 ⟨3,4,false,p14392,b14392⟩ (.node 1460945532 ⟨3,4,false,p14183,b14183⟩ .empty .empty) (.node 1460945574 ⟨3,4,false,p14585,b14585⟩ .empty .empty)) (.node 1460945658 ⟨3,4,false,p14780,b14780⟩ (.node 1460945637 ⟨3,4,false,p14779,b14779⟩ .empty .empty) (.node 1460945679 ⟨3,4,false,p14989,b14989⟩ .empty .empty))))
theorem b13677 : SubtreeBound4 4 4 false p13677 :=
  checkPartition4_sound d13677 _ _ _ _ (by decide +kernel)
noncomputable def p14990 : PartialMachine 4 := unpackPartial4 1546711380
noncomputable def d14990 : SubtreeDB4 := (.node 1546822512 ⟨3,4,false,p15319,b15319⟩ (.node 1546776207 ⟨3,4,false,p15315,b15315⟩ (.node 1546748424 ⟨3,4,false,p15105,b15105⟩ (.node 1546739163 ⟨3,4,false,p15104,b15104⟩ (.node 1546729902 ⟨3,4,false,p14991,b14991⟩ .empty .empty) .empty) (.node 1546757685 ⟨3,4,false,p15202,b15202⟩ .empty .empty)) (.node 1546794729 ⟨3,4,false,p15317,b15317⟩ (.node 1546785468 ⟨3,4,false,p15316,b15316⟩ .empty .empty) (.node 1546803990 ⟨3,4,false,p15318,b15318⟩ .empty .empty))) (.node 1546868817 ⟨3,4,false,p15915,b15915⟩ (.node 1546841034 ⟨3,4,false,p15577,b15577⟩ (.node 1546831773 ⟨3,4,false,p15480,b15480⟩ .empty .empty) (.node 1546850295 ⟨3,4,false,p15754,b15754⟩ .empty .empty)) (.node 1546887339 ⟨3,4,false,p15917,b15917⟩ (.node 1546878078 ⟨3,4,false,p15916,b15916⟩ .empty .empty) (.node 1546896600 ⟨3,4,false,p16110,b16110⟩ .empty .empty))))
theorem b14990 : SubtreeBound4 4 4 false p14990 :=
  checkPartition4_sound d14990 _ _ _ _ (by decide +kernel)
noncomputable def p16111 : PartialMachine 4 := unpackPartial4 1632477501
noncomputable def d16111 : SubtreeDB4 := (.node 1681486713 ⟨3,4,false,p16568,b16568⟩ (.node 1661066208 ⟨3,4,false,p16468,b16468⟩ (.node 1648813905 ⟨3,4,false,p16386,b16386⟩ (.node 1644729804 ⟨3,4,false,p16257,b16257⟩ (.node 1640645703 ⟨3,4,false,p16112,b16112⟩ .empty .empty) .empty) (.node 1652898006 ⟨3,4,false,p16387,b16387⟩ .empty .empty)) (.node 1669234410 ⟨3,4,false,p16470,b16470⟩ (.node 1665150309 ⟨3,4,false,p16469,b16469⟩ .empty .empty) (.node 1673318511 ⟨3,4,false,p16471,b16471⟩ .empty .empty))) (.node 1701907218 ⟨3,4,false,p17068,b17068⟩ (.node 1689654915 ⟨3,4,false,p16922,b16922⟩ (.node 1685570814 ⟨3,4,false,p16777,b16777⟩ .empty .empty) (.node 1693739016 ⟨3,4,false,p16923,b16923⟩ .empty .empty)) (.node 1710075420 ⟨3,4,false,p17070,b17070⟩ (.node 1705991319 ⟨3,4,false,p17069,b17069⟩ .empty .empty) (.node 1714159521 ⟨3,4,false,p17215,b17215⟩ .empty .empty))))
theorem b16111 : SubtreeBound4 4 4 false p16111 :=
  checkPartition4_sound d16111 _ _ _ _ (by decide +kernel)
noncomputable def p17360 : PartialMachine 4 := unpackPartial4 1718243622
noncomputable def d17360 : SubtreeDB4 := (.node 23331306114 ⟨3,4,false,p17673,b17673⟩ (.node 14325863409 ⟨3,4,false,p17669,b17669⟩ (.node 8922597786 ⟨3,4,false,p17587,b17587⟩ (.node 7121509245 ⟨3,4,false,p17490,b17490⟩ (.node 5320420704 ⟨3,4,false,p17361,b17361⟩ .empty .empty) .empty) (.node 10723686327 ⟨3,4,false,p17668,b17668⟩ .empty .empty)) (.node 17928040491 ⟨3,4,false,p17671,b17671⟩ (.node 16126951950 ⟨3,4,false,p17670,b17670⟩ .empty .empty) (.node 19729129032 ⟨3,4,false,p17672,b17672⟩ .empty .empty))) (.node 32336748819 ⟨3,4,false,p18237,b18237⟩ (.node 26933483196 ⟨3,4,false,p18091,b18091⟩ (.node 25132394655 ⟨3,4,false,p17882,b17882⟩ .empty .empty) (.node 28734571737 ⟨3,4,false,p18236,b18236⟩ .empty .empty)) (.node 35938925901 ⟨3,4,false,p18239,b18239⟩ (.node 34137837360 ⟨3,4,false,p18238,b18238⟩ .empty .empty) (.node 37740014442 ⟨3,4,false,p18320,b18320⟩ .empty .empty))))
theorem b17360 : SubtreeBound4 4 4 false p17360 :=
  checkPartition4_sound d17360 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part138
