import SchneewolfMath.BusyBeaver.BB4.Part178Join000
import SchneewolfMath.BusyBeaver.BB4.Part178Join001
import SchneewolfMath.BusyBeaver.BB4.Part178Join002
import SchneewolfMath.BusyBeaver.BB4.Part178Join003
import SchneewolfMath.BusyBeaver.BB4.Part178Join004
import SchneewolfMath.BusyBeaver.BB4.Part178Join005
import SchneewolfMath.BusyBeaver.BB4.Part178Tree000
import SchneewolfMath.BusyBeaver.BB4.Part178Tree001
import SchneewolfMath.BusyBeaver.BB4.Part178Tree004
import SchneewolfMath.BusyBeaver.BB4.Part178Tree005
import SchneewolfMath.BusyBeaver.BB4.Part178Tree006
import SchneewolfMath.BusyBeaver.BB4.Part178Tree007
import SchneewolfMath.BusyBeaver.BB4.Part178Tree008
import SchneewolfMath.BusyBeaver.BB4.Part178Tree010
import SchneewolfMath.BusyBeaver.BB4.Part178Tree013
import SchneewolfMath.BusyBeaver.BB4.Part178Tree015
import SchneewolfMath.BusyBeaver.BB4.Part178Tree020
import SchneewolfMath.BusyBeaver.BB4.Part178Tree023
import SchneewolfMath.BusyBeaver.BB4.Part178Tree024
import SchneewolfMath.BusyBeaver.BB4.Part178Tree026
import SchneewolfMath.BusyBeaver.BB4.Part178Tree027
import SchneewolfMath.BusyBeaver.BB4.Part178Tree028
import SchneewolfMath.BusyBeaver.BB4.Part178Tree029
import SchneewolfMath.BusyBeaver.BB4.Part178Tree033
import SchneewolfMath.BusyBeaver.BB4.Part178Tree037
import SchneewolfMath.BusyBeaver.BB4.Part178Tree038
import SchneewolfMath.BusyBeaver.BB4.Part178Tree039
import SchneewolfMath.BusyBeaver.BB4.Part178Tree042
import SchneewolfMath.BusyBeaver.BB4.Part178Tree043
import SchneewolfMath.BusyBeaver.BB4.Part178Tree044
import SchneewolfMath.BusyBeaver.BB4.Part178Tree047
import SchneewolfMath.BusyBeaver.BB4.Part178Tree048
import SchneewolfMath.BusyBeaver.BB4.Part178Tree052
import SchneewolfMath.BusyBeaver.BB4.Part178Tree056
import SchneewolfMath.BusyBeaver.BB4.Part178Tree060
import SchneewolfMath.BusyBeaver.BB4.Part178Tree063
import SchneewolfMath.BusyBeaver.BB4.Part178Tree066
import SchneewolfMath.BusyBeaver.BB4.Part178Tree068
import SchneewolfMath.BusyBeaver.BB4.Part178Tree069
import SchneewolfMath.BusyBeaver.BB4.Part178Tree071
import SchneewolfMath.BusyBeaver.BB4.Part178Tree072
import SchneewolfMath.BusyBeaver.BB4.Part178Tree074
import SchneewolfMath.BusyBeaver.BB4.Part178Tree075
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part178
noncomputable def p2 : PartialMachine 4 := unpackPartial4 318566070
noncomputable def d2 : SubtreeDB4 := (.node 320899842 ⟨3,4,false,p299,b299⟩ (.node 319927437 ⟨3,4,false,p7,b7⟩ (.node 319343994 ⟨3,4,false,p5,b5⟩ (.node 319149513 ⟨3,4,false,p4,b4⟩ (.node 318955032 ⟨3,4,false,p3,b3⟩ .empty .empty) .empty) (.node 319538475 ⟨3,4,false,p6,b6⟩ .empty .empty)) (.node 320316399 ⟨3,4,false,p201,b201⟩ (.node 320121918 ⟨3,4,false,p120,b120⟩ .empty .empty) (.node 320510880 ⟨3,4,false,p202,b202⟩ .empty .empty))) (.node 321872247 ⟨3,4,false,p479,b479⟩ (.node 321288804 ⟨3,4,false,p477,b477⟩ (.node 321094323 ⟨3,4,false,p476,b476⟩ .empty .empty) (.node 321483285 ⟨3,4,false,p478,b478⟩ .empty .empty)) (.node 322261209 ⟨3,4,false,p833,b833⟩ (.node 322066728 ⟨3,4,false,p688,b688⟩ .empty .empty) (.node 322455690 ⟨3,4,false,p946,b946⟩ .empty .empty))))
theorem b2 : SubtreeBound4 4 4 false p2 :=
  checkPartition4_sound d2 _ _ _ _ (by decide +kernel)
noncomputable def p1123 : PartialMachine 4 := unpackPartial4 404332191
noncomputable def d1123 : SubtreeDB4 := (.node 406665963 ⟨3,4,false,p1500,b1500⟩ (.node 405693558 ⟨3,4,false,p1128,b1128⟩ (.node 405110115 ⟨3,4,false,p1126,b1126⟩ (.node 404915634 ⟨3,4,false,p1125,b1125⟩ (.node 404721153 ⟨3,4,false,p1124,b1124⟩ .empty .empty) .empty) (.node 405304596 ⟨3,4,false,p1127,b1127⟩ .empty .empty)) (.node 406082520 ⟨3,4,false,p1498,b1498⟩ (.node 405888039 ⟨3,4,false,p1369,b1369⟩ .empty .empty) (.node 406277001 ⟨3,4,false,p1499,b1499⟩ .empty .empty))) (.node 407638368 ⟨3,4,false,p1712,b1712⟩ (.node 407054925 ⟨3,4,false,p1710,b1710⟩ (.node 406860444 ⟨3,4,false,p1709,b1709⟩ .empty .empty) (.node 407249406 ⟨3,4,false,p1711,b1711⟩ .empty .empty)) (.node 408027330 ⟨3,4,false,p1986,b1986⟩ (.node 407832849 ⟨3,4,false,p1985,b1985⟩ .empty .empty) (.node 408221811 ⟨3,4,false,p2131,b2131⟩ .empty .empty))))
theorem b1123 : SubtreeBound4 4 4 false p1123 :=
  checkPartition4_sound d1123 _ _ _ _ (by decide +kernel)
noncomputable def p2133 : PartialMachine 4 := unpackPartial4 661630554
noncomputable def d2133 : SubtreeDB4 := (.node 661630806 ⟨3,4,false,p2910,b2910⟩ (.node 661630701 ⟨3,4,false,p2538,b2538⟩ (.node 661630638 ⟨3,4,false,p2280,b2280⟩ (.node 661630617 ⟨3,4,false,p2135,b2135⟩ (.node 661630596 ⟨3,4,false,p2134,b2134⟩ .empty .empty) .empty) (.node 661630659 ⟨3,4,false,p2377,b2377⟩ .empty .empty)) (.node 661630743 ⟨3,4,false,p2700,b2700⟩ (.node 661630722 ⟨3,4,false,p2539,b2539⟩ .empty .empty) (.node 661630764 ⟨3,4,false,p2765,b2765⟩ .empty .empty))) (.node 661630911 ⟨3,4,false,p3362,b3362⟩ (.node 661630848 ⟨3,4,false,p3232,b3232⟩ (.node 661630827 ⟨3,4,false,p3087,b3087⟩ .empty .empty) (.node 661630869 ⟨3,4,false,p3361,b3361⟩ .empty .empty)) (.node 661630953 ⟨3,4,false,p3636,b3636⟩ (.node 661630932 ⟨3,4,false,p3475,b3475⟩ .empty .empty) (.node 661630974 ⟨3,4,false,p3829,b3829⟩ .empty .empty))))
theorem b2133 : SubtreeBound4 4 4 false p2133 :=
  checkPartition4_sound d2133 _ _ _ _ (by decide +kernel)
noncomputable def p3942 : PartialMachine 4 := unpackPartial4 747396675
noncomputable def d3942 : SubtreeDB4 := (.node 747507807 ⟨3,4,false,p4831,b4831⟩ (.node 747461502 ⟨3,4,false,p4251,b4251⟩ (.node 747433719 ⟨3,4,false,p4041,b4041⟩ (.node 747424458 ⟨3,4,false,p3944,b3944⟩ (.node 747415197 ⟨3,4,false,p3943,b3943⟩ .empty .empty) .empty) (.node 747442980 ⟨3,4,false,p4122,b4122⟩ .empty .empty)) (.node 747480024 ⟨3,4,false,p4541,b4541⟩ (.node 747470763 ⟨3,4,false,p4444,b4444⟩ .empty .empty) (.node 747489285 ⟨3,4,false,p4606,b4606⟩ .empty .empty))) (.node 747554112 ⟨3,4,false,p5187,b5187⟩ (.node 747526329 ⟨3,4,false,p5089,b5089⟩ (.node 747517068 ⟨3,4,false,p4992,b4992⟩ .empty .empty) (.node 747535590 ⟨3,4,false,p5186,b5186⟩ .empty .empty)) (.node 747572634 ⟨3,4,false,p5573,b5573⟩ (.node 747563373 ⟨3,4,false,p5380,b5380⟩ .empty .empty) (.node 747581895 ⟨3,4,false,p5798,b5798⟩ .empty .empty))))
theorem b3942 : SubtreeBound4 4 4 false p3942 :=
  checkPartition4_sound d3942 _ _ _ _ (by decide +kernel)
noncomputable def p5992 : PartialMachine 4 := unpackPartial4 918928917
noncomputable def d5992 : SubtreeDB4 := (.node 22531991409 ⟨3,4,false,p6561,b6561⟩ (.node 13526548704 ⟨3,4,false,p6189,b6189⟩ (.node 8123283081 ⟨3,4,false,p6107,b6107⟩ (.node 6322194540 ⟨3,4,false,p5994,b5994⟩ (.node 4521105999 ⟨3,4,false,p5993,b5993⟩ .empty .empty) .empty) (.node 9924371622 ⟨3,4,false,p6188,b6188⟩ .empty .empty)) (.node 17128725786 ⟨3,4,false,p6511,b6511⟩ (.node 15327637245 ⟨3,4,false,p6334,b6334⟩ .empty .empty) (.node 18929814327 ⟨3,4,false,p6560,b6560⟩ .empty .empty))) (.node 31537434114 ⟨3,4,false,p6965,b6965⟩ (.node 26134168491 ⟨3,4,false,p6867,b6867⟩ (.node 24333079950 ⟨3,4,false,p6754,b6754⟩ .empty .empty) (.node 27935257032 ⟨3,4,false,p6964,b6964⟩ .empty .empty)) (.node 35139611196 ⟨3,4,false,p7271,b7271⟩ (.node 33338522655 ⟨3,4,false,p7126,b7126⟩ .empty .empty) (.node 36940699737 ⟨3,4,false,p7272,b7272⟩ .empty .empty))))
theorem b5992 : SubtreeBound4 4 4 false p5992 :=
  checkPartition4_sound d5992 _ _ _ _ (by decide +kernel)
noncomputable def p7273 : PartialMachine 4 := unpackPartial4 1090461159
noncomputable def d7273 : SubtreeDB4 := (.node 1090572291 ⟨3,4,false,p8274,b8274⟩ (.node 1090525986 ⟨3,4,false,p7694,b7694⟩ (.node 1090498203 ⟨3,4,false,p7532,b7532⟩ (.node 1090488942 ⟨3,4,false,p7435,b7435⟩ (.node 1090479681 ⟨3,4,false,p7274,b7274⟩ .empty .empty) .empty) (.node 1090507464 ⟨3,4,false,p7533,b7533⟩ .empty .empty)) (.node 1090544508 ⟨3,4,false,p7968,b7968⟩ (.node 1090535247 ⟨3,4,false,p7839,b7839⟩ .empty .empty) (.node 1090553769 ⟨3,4,false,p8129,b8129⟩ .empty .empty))) (.node 1090618596 ⟨3,4,false,p8646,b8646⟩ (.node 1090590813 ⟨3,4,false,p8516,b8516⟩ (.node 1090581552 ⟨3,4,false,p8419,b8419⟩ .empty .empty) (.node 1090600074 ⟨3,4,false,p8517,b8517⟩ .empty .empty)) (.node 1090637118 ⟨3,4,false,p9000,b9000⟩ (.node 1090627857 ⟨3,4,false,p8839,b8839⟩ .empty .empty) (.node 1090646379 ⟨3,4,false,p9209,b9209⟩ .empty .empty))))
theorem b7273 : SubtreeBound4 4 4 false p7273 :=
  checkPartition4_sound d7273 _ _ _ _ (by decide +kernel)
noncomputable def p9434 : PartialMachine 4 := unpackPartial4 1176227280
noncomputable def d9434 : SubtreeDB4 := (.node 1178561052 ⟨3,4,false,p9827,b9827⟩ (.node 1177588647 ⟨3,4,false,p9439,b9439⟩ (.node 1177005204 ⟨3,4,false,p9437,b9437⟩ (.node 1176810723 ⟨3,4,false,p9436,b9436⟩ (.node 1176616242 ⟨3,4,false,p9435,b9435⟩ .empty .empty) .empty) (.node 1177199685 ⟨3,4,false,p9438,b9438⟩ .empty .empty)) (.node 1177977609 ⟨3,4,false,p9713,b9713⟩ (.node 1177783128 ⟨3,4,false,p9584,b9584⟩ .empty .empty) (.node 1178172090 ⟨3,4,false,p9714,b9714⟩ .empty .empty))) (.node 1179533457 ⟨3,4,false,p10007,b10007⟩ (.node 1178950014 ⟨3,4,false,p10005,b10005⟩ (.node 1178755533 ⟨3,4,false,p10004,b10004⟩ .empty .empty) (.node 1179144495 ⟨3,4,false,p10006,b10006⟩ .empty .empty)) (.node 1179922419 ⟨3,4,false,p10393,b10393⟩ (.node 1179727938 ⟨3,4,false,p10216,b10216⟩ .empty .empty) (.node 1180116900 ⟨3,4,false,p10506,b10506⟩ .empty .empty))))
theorem b9434 : SubtreeBound4 4 4 false p9434 :=
  checkPartition4_sound d9434 _ _ _ _ (by decide +kernel)
noncomputable def p10683 : PartialMachine 4 := unpackPartial4 1261993401
noncomputable def d10683 : SubtreeDB4 := (.node 1264327173 ⟨3,4,false,p11060,b11060⟩ (.node 1263354768 ⟨3,4,false,p10688,b10688⟩ (.node 1262771325 ⟨3,4,false,p10686,b10686⟩ (.node 1262576844 ⟨3,4,false,p10685,b10685⟩ (.node 1262382363 ⟨3,4,false,p10684,b10684⟩ .empty .empty) .empty) (.node 1262965806 ⟨3,4,false,p10687,b10687⟩ .empty .empty)) (.node 1263743730 ⟨3,4,false,p10962,b10962⟩ (.node 1263549249 ⟨3,4,false,p10833,b10833⟩ .empty .empty) (.node 1263938211 ⟨3,4,false,p10963,b10963⟩ .empty .empty))) (.node 1265299578 ⟨3,4,false,p11240,b11240⟩ (.node 1264716135 ⟨3,4,false,p11238,b11238⟩ (.node 1264521654 ⟨3,4,false,p11237,b11237⟩ .empty .empty) (.node 1264910616 ⟨3,4,false,p11239,b11239⟩ .empty .empty)) (.node 1265688540 ⟨3,4,false,p11610,b11610⟩ (.node 1265494059 ⟨3,4,false,p11433,b11433⟩ .empty .empty) (.node 1265883021 ⟨3,4,false,p11707,b11707⟩ .empty .empty))))
theorem b10683 : SubtreeBound4 4 4 false p10683 :=
  checkPartition4_sound d10683 _ _ _ _ (by decide +kernel)
noncomputable def p11853 : PartialMachine 4 := unpackPartial4 1519291764
noncomputable def d11853 : SubtreeDB4 := (.node 1519292016 ⟨3,4,false,p12774,b12774⟩ (.node 1519291911 ⟨3,4,false,p12258,b12258⟩ (.node 1519291848 ⟨3,4,false,p12064,b12064⟩ (.node 1519291827 ⟨3,4,false,p11855,b11855⟩ (.node 1519291806 ⟨3,4,false,p11854,b11854⟩ .empty .empty) .empty) (.node 1519291869 ⟨3,4,false,p12065,b12065⟩ .empty .empty)) (.node 1519291953 ⟨3,4,false,p12452,b12452⟩ (.node 1519291932 ⟨3,4,false,p12259,b12259⟩ .empty .empty) (.node 1519291974 ⟨3,4,false,p12645,b12645⟩ .empty .empty))) (.node 1519292121 ⟨3,4,false,p13290,b13290⟩ (.node 1519292058 ⟨3,4,false,p13144,b13144⟩ (.node 1519292037 ⟨3,4,false,p12935,b12935⟩ .empty .empty) (.node 1519292079 ⟨3,4,false,p13145,b13145⟩ .empty .empty)) (.node 1519292163 ⟨3,4,false,p13676,b13676⟩ (.node 1519292142 ⟨3,4,false,p13435,b13435⟩ .empty .empty) (.node 1519292184 ⟨3,4,false,p13869,b13869⟩ .empty .empty))))
theorem b11853 : SubtreeBound4 4 4 false p11853 :=
  checkPartition4_sound d11853 _ _ _ _ (by decide +kernel)
noncomputable def p14030 : PartialMachine 4 := unpackPartial4 1605057885
noncomputable def d14030 : SubtreeDB4 := (.node 1605169017 ⟨3,4,false,p14983,b14983⟩ (.node 1605122712 ⟨3,4,false,p14435,b14435⟩ (.node 1605094929 ⟨3,4,false,p14289,b14289⟩ (.node 1605085668 ⟨3,4,false,p14192,b14192⟩ (.node 1605076407 ⟨3,4,false,p14031,b14031⟩ .empty .empty) .empty) (.node 1605104190 ⟨3,4,false,p14290,b14290⟩ .empty .empty)) (.node 1605141234 ⟨3,4,false,p14725,b14725⟩ (.node 1605131973 ⟨3,4,false,p14596,b14596⟩ .empty .empty) (.node 1605150495 ⟨3,4,false,p14870,b14870⟩ .empty .empty))) (.node 1605215322 ⟨3,4,false,p15339,b15339⟩ (.node 1605187539 ⟨3,4,false,p15225,b15225⟩ (.node 1605178278 ⟨3,4,false,p15128,b15128⟩ .empty .empty) (.node 1605196800 ⟨3,4,false,p15226,b15226⟩ .empty .empty)) (.node 1605233844 ⟨3,4,false,p15629,b15629⟩ (.node 1605224583 ⟨3,4,false,p15532,b15532⟩ .empty .empty) (.node 1605243105 ⟨3,4,false,p15806,b15806⟩ .empty .empty))))
theorem b14030 : SubtreeBound4 4 4 false p14030 :=
  checkPartition4_sound d14030 _ _ _ _ (by decide +kernel)
noncomputable def p15951 : PartialMachine 4 := unpackPartial4 1690824006
noncomputable def d15951 : SubtreeDB4 := (.node 23303886498 ⟨3,4,false,p16792,b16792⟩ (.node 14298443793 ⟨3,4,false,p16292,b16292⟩ (.node 8895178170 ⟨3,4,false,p16066,b16066⟩ (.node 7094089629 ⟨3,4,false,p15953,b15953⟩ (.node 5293001088 ⟨3,4,false,p15952,b15952⟩ .empty .empty) .empty) (.node 10696266711 ⟨3,4,false,p16147,b16147⟩ .empty .empty)) (.node 17900620875 ⟨3,4,false,p16694,b16694⟩ (.node 16099532334 ⟨3,4,false,p16469,b16469⟩ .empty .empty) (.node 19701709416 ⟨3,4,false,p16695,b16695⟩ .empty .empty))) (.node 32309329203 ⟨3,4,false,p17212,b17212⟩ (.node 26906063580 ⟨3,4,false,p17114,b17114⟩ (.node 25104975039 ⟨3,4,false,p17001,b17001⟩ .empty .empty) (.node 28707152121 ⟨3,4,false,p17211,b17211⟩ .empty .empty)) (.node 35911506285 ⟨3,4,false,p17518,b17518⟩ (.node 34110417744 ⟨3,4,false,p17357,b17357⟩ .empty .empty) (.node 37712594826 ⟨3,4,false,p17519,b17519⟩ .empty .empty))))
theorem b15951 : SubtreeBound4 4 4 false p15951 :=
  checkPartition4_sound d15951 _ _ _ _ (by decide +kernel)
noncomputable def p17616 : PartialMachine 4 := unpackPartial4 1776590127
noncomputable def d17616 : SubtreeDB4 := (.node 23389652619 ⟨3,4,false,p18265,b18265⟩ (.node 14384209914 ⟨3,4,false,p17957,b17957⟩ (.node 8980944291 ⟨3,4,false,p17955,b17955⟩ (.node 7179855750 ⟨3,4,false,p17794,b17794⟩ (.node 5378767209 ⟨3,4,false,p17617,b17617⟩ .empty .empty) .empty) (.node 10782032832 ⟨3,4,false,p17956,b17956⟩ .empty .empty)) (.node 17986386996 ⟨3,4,false,p18215,b18215⟩ (.node 16185298455 ⟨3,4,false,p18070,b18070⟩ .empty .empty) (.node 19787475537 ⟨3,4,false,p18264,b18264⟩ .empty .empty))) (.node 32395095324 ⟨3,4,false,p18637,b18637⟩ (.node 26991829701 ⟨3,4,false,p18635,b18635⟩ (.node 25190741160 ⟨3,4,false,p18442,b18442⟩ .empty .empty) (.node 28792918242 ⟨3,4,false,p18636,b18636⟩ .empty .empty)) (.node 35997272406 ⟨3,4,false,p18927,b18927⟩ (.node 34196183865 ⟨3,4,false,p18782,b18782⟩ .empty .empty) (.node 37798360947 ⟨3,4,false,p18928,b18928⟩ .empty .empty))))
theorem b17616 : SubtreeBound4 4 4 false p17616 :=
  checkPartition4_sound d17616 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part178
