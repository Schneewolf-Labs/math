import SchneewolfMath.BusyBeaver.BB4.Part071Join000
import SchneewolfMath.BusyBeaver.BB4.Part071Join001
import SchneewolfMath.BusyBeaver.BB4.Part071Join002
import SchneewolfMath.BusyBeaver.BB4.Part071Tree000
import SchneewolfMath.BusyBeaver.BB4.Part071Tree001
import SchneewolfMath.BusyBeaver.BB4.Part071Tree002
import SchneewolfMath.BusyBeaver.BB4.Part071Tree003
import SchneewolfMath.BusyBeaver.BB4.Part071Tree004
import SchneewolfMath.BusyBeaver.BB4.Part071Tree005
import SchneewolfMath.BusyBeaver.BB4.Part071Tree006
import SchneewolfMath.BusyBeaver.BB4.Part071Tree008
import SchneewolfMath.BusyBeaver.BB4.Part071Tree010
import SchneewolfMath.BusyBeaver.BB4.Part071Tree011
import SchneewolfMath.BusyBeaver.BB4.Part071Tree012
import SchneewolfMath.BusyBeaver.BB4.Part071Tree013
import SchneewolfMath.BusyBeaver.BB4.Part071Tree014
import SchneewolfMath.BusyBeaver.BB4.Part071Tree016
import SchneewolfMath.BusyBeaver.BB4.Part071Tree017
import SchneewolfMath.BusyBeaver.BB4.Part071Tree019
import SchneewolfMath.BusyBeaver.BB4.Part071Tree021
import SchneewolfMath.BusyBeaver.BB4.Part071Tree022
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part071
noncomputable def p3 : PartialMachine 4 := unpackPartial4 7205334956
noncomputable def d3 : SubtreeDB4 := (.node 8234528408 ⟨3,4,false,p12,b12⟩ (.node 7805697803 ⟨3,4,false,p8,b8⟩ (.node 7548399440 ⟨3,4,false,p6,b6⟩ (.node 7462633319 ⟨3,4,false,p5,b5⟩ (.node 7376867198 ⟨3,4,false,p4,b4⟩ .empty .empty) .empty) (.node 7634165561 ⟨3,4,false,p7,b7⟩ .empty .empty)) (.node 7977230045 ⟨3,4,false,p10,b10⟩ (.node 7891463924 ⟨3,4,false,p9,b9⟩ .empty .empty) (.node 8062996166 ⟨3,4,false,p11,b11⟩ .empty .empty))) (.node 8663359013 ⟨3,4,false,p208,b208⟩ (.node 8406060650 ⟨3,4,false,p206,b206⟩ (.node 8320294529 ⟨3,4,false,p77,b77⟩ .empty .empty) (.node 8491826771 ⟨3,4,false,p207,b207⟩ .empty .empty)) (.node 8834891255 ⟨3,4,false,p274,b274⟩ (.node 8749125134 ⟨3,4,false,p209,b209⟩ .empty .empty) (.node 8920657376 ⟨3,4,false,p275,b275⟩ .empty .empty))))
theorem b3 : SubtreeBound4 4 4 false p3 :=
  checkPartition4_sound d3 _ _ _ _ (by decide +kernel)
noncomputable def p276 : PartialMachine 4 := unpackPartial4 9006423497
noncomputable def d276 : SubtreeDB4 := (.node 10035616949 ⟨3,4,false,p285,b285⟩ (.node 9606786344 ⟨3,4,false,p281,b281⟩ (.node 9349487981 ⟨3,4,false,p279,b279⟩ (.node 9263721860 ⟨3,4,false,p278,b278⟩ (.node 9177955739 ⟨3,4,false,p277,b277⟩ .empty .empty) .empty) (.node 9435254102 ⟨3,4,false,p280,b280⟩ .empty .empty)) (.node 9778318586 ⟨3,4,false,p283,b283⟩ (.node 9692552465 ⟨3,4,false,p282,b282⟩ .empty .empty) (.node 9864084707 ⟨3,4,false,p284,b284⟩ .empty .empty))) (.node 10464447554 ⟨3,4,false,p497,b497⟩ (.node 10207149191 ⟨3,4,false,p495,b495⟩ (.node 10121383070 ⟨3,4,false,p350,b350⟩ .empty .empty) (.node 10292915312 ⟨3,4,false,p496,b496⟩ .empty .empty)) (.node 10635979796 ⟨3,4,false,p499,b499⟩ (.node 10550213675 ⟨3,4,false,p498,b498⟩ .empty .empty) (.node 10721745917 ⟨3,4,false,p500,b500⟩ .empty .empty))))
theorem b276 : SubtreeBound4 4 4 false p276 :=
  checkPartition4_sound d276 _ _ _ _ (by decide +kernel)
noncomputable def p503 : PartialMachine 4 := unpackPartial4 16210777661
noncomputable def d503 : SubtreeDB4 := (.node 17239971113 ⟨3,4,false,p512,b512⟩ (.node 16811140508 ⟨3,4,false,p508,b508⟩ (.node 16553842145 ⟨3,4,false,p506,b506⟩ (.node 16468076024 ⟨3,4,false,p505,b505⟩ (.node 16382309903 ⟨3,4,false,p504,b504⟩ .empty .empty) .empty) (.node 16639608266 ⟨3,4,false,p507,b507⟩ .empty .empty)) (.node 16982672750 ⟨3,4,false,p510,b510⟩ (.node 16896906629 ⟨3,4,false,p509,b509⟩ .empty .empty) (.node 17068438871 ⟨3,4,false,p511,b511⟩ .empty .empty))) (.node 17668801718 ⟨3,4,false,p724,b724⟩ (.node 17411503355 ⟨3,4,false,p722,b722⟩ (.node 17325737234 ⟨3,4,false,p577,b577⟩ .empty .empty) (.node 17497269476 ⟨3,4,false,p723,b723⟩ .empty .empty)) (.node 17840333960 ⟨3,4,false,p726,b726⟩ (.node 17754567839 ⟨3,4,false,p725,b725⟩ .empty .empty) (.node 17926100081 ⟨3,4,false,p727,b727⟩ .empty .empty))))
theorem b503 : SubtreeBound4 4 4 false p503 :=
  checkPartition4_sound d503 _ _ _ _ (by decide +kernel)
noncomputable def p728 : PartialMachine 4 := unpackPartial4 18011866202
noncomputable def d728 : SubtreeDB4 := (.node 19041059654 ⟨3,4,false,p737,b737⟩ (.node 18612229049 ⟨3,4,false,p733,b733⟩ (.node 18354930686 ⟨3,4,false,p731,b731⟩ (.node 18269164565 ⟨3,4,false,p730,b730⟩ (.node 18183398444 ⟨3,4,false,p729,b729⟩ .empty .empty) .empty) (.node 18440696807 ⟨3,4,false,p732,b732⟩ .empty .empty)) (.node 18783761291 ⟨3,4,false,p735,b735⟩ (.node 18697995170 ⟨3,4,false,p734,b734⟩ .empty .empty) (.node 18869527412 ⟨3,4,false,p736,b736⟩ .empty .empty))) (.node 19469890259 ⟨3,4,false,p901,b901⟩ (.node 19212591896 ⟨3,4,false,p899,b899⟩ (.node 19126825775 ⟨3,4,false,p786,b786⟩ .empty .empty) (.node 19298358017 ⟨3,4,false,p900,b900⟩ .empty .empty)) (.node 19641422501 ⟨3,4,false,p903,b903⟩ (.node 19555656380 ⟨3,4,false,p902,b902⟩ .empty .empty) (.node 19727188622 ⟨3,4,false,p904,b904⟩ .empty .empty))))
theorem b728 : SubtreeBound4 4 4 false p728 :=
  checkPartition4_sound d728 _ _ _ _ (by decide +kernel)
noncomputable def p905 : PartialMachine 4 := unpackPartial4 21614043284
noncomputable def d905 : SubtreeDB4 := (.node 21614154416 ⟨3,4,false,p1106,b1106⟩ (.node 21614108111 ⟨3,4,false,p1006,b1006⟩ (.node 21614080328 ⟨3,4,false,p908,b908⟩ (.node 21614071067 ⟨3,4,false,p907,b907⟩ (.node 21614061806 ⟨3,4,false,p906,b906⟩ .empty .empty) .empty) (.node 21614089589 ⟨3,4,false,p957,b957⟩ .empty .empty)) (.node 21614126633 ⟨3,4,false,p1008,b1008⟩ (.node 21614117372 ⟨3,4,false,p1007,b1007⟩ .empty .empty) (.node 21614135894 ⟨3,4,false,p1057,b1057⟩ .empty .empty))) (.node 21614200721 ⟨3,4,false,p1478,b1478⟩ (.node 21614172938 ⟨3,4,false,p1268,b1268⟩ (.node 21614163677 ⟨3,4,false,p1107,b1107⟩ .empty .empty) (.node 21614182199 ⟨3,4,false,p1349,b1349⟩ .empty .empty)) (.node 21614219243 ⟨3,4,false,p1640,b1640⟩ (.node 21614209982 ⟨3,4,false,p1479,b1479⟩ .empty .empty) (.node 21614228504 ⟨3,4,false,p1641,b1641⟩ .empty .empty))))
theorem b905 : SubtreeBound4 4 4 false p905 :=
  checkPartition4_sound d905 _ _ _ _ (by decide +kernel)
noncomputable def p1786 : PartialMachine 4 := unpackPartial4 23415131825
noncomputable def d1786 : SubtreeDB4 := (.node 23464141037 ⟨3,4,false,p2323,b2323⟩ (.node 23443720532 ⟨3,4,false,p2127,b2127⟩ (.node 23431468229 ⟨3,4,false,p2077,b2077⟩ (.node 23427384128 ⟨3,4,false,p1948,b1948⟩ (.node 23423300027 ⟨3,4,false,p1787,b1787⟩ .empty .empty) .empty) (.node 23435552330 ⟨3,4,false,p2126,b2126⟩ .empty .empty)) (.node 23451888734 ⟨3,4,false,p2129,b2129⟩ (.node 23447804633 ⟨3,4,false,p2128,b2128⟩ .empty .empty) (.node 23455972835 ⟨3,4,false,p2242,b2242⟩ .empty .empty))) (.node 23484561542 ⟨3,4,false,p2679,b2679⟩ (.node 23472309239 ⟨3,4,false,p2597,b2597⟩ (.node 23468225138 ⟨3,4,false,p2484,b2484⟩ .empty .empty) (.node 23476393340 ⟨3,4,false,p2678,b2678⟩ .empty .empty)) (.node 23492729744 ⟨3,4,false,p2777,b2777⟩ (.node 23488645643 ⟨3,4,false,p2680,b2680⟩ .empty .empty) (.node 23496813845 ⟨3,4,false,p2890,b2890⟩ .empty .empty))))
theorem b1786 : SubtreeBound4 4 4 false p1786 :=
  checkPartition4_sound d1786 _ _ _ _ (by decide +kernel)
noncomputable def p3051 : PartialMachine 4 := unpackPartial4 25216220366
noncomputable def d3051 : SubtreeDB4 := (.node 26245413818 ⟨3,4,false,p3236,b3236⟩ (.node 25816583213 ⟨3,4,false,p3056,b3056⟩ (.node 25559284850 ⟨3,4,false,p3054,b3054⟩ (.node 25473518729 ⟨3,4,false,p3053,b3053⟩ (.node 25387752608 ⟨3,4,false,p3052,b3052⟩ .empty .empty) .empty) (.node 25645050971 ⟨3,4,false,p3055,b3055⟩ .empty .empty)) (.node 25988115455 ⟨3,4,false,p3234,b3234⟩ (.node 25902349334 ⟨3,4,false,p3121,b3121⟩ .empty .empty) (.node 26073881576 ⟨3,4,false,p3235,b3235⟩ .empty .empty))) (.node 26674244423 ⟨3,4,false,p3480,b3480⟩ (.node 26416946060 ⟨3,4,false,p3478,b3478⟩ (.node 26331179939 ⟨3,4,false,p3317,b3317⟩ .empty .empty) (.node 26502712181 ⟨3,4,false,p3479,b3479⟩ .empty .empty)) (.node 26845776665 ⟨3,4,false,p3754,b3754⟩ (.node 26760010544 ⟨3,4,false,p3609,b3609⟩ .empty .empty) (.node 26931542786 ⟨3,4,false,p3755,b3755⟩ .empty .empty))))
theorem b3051 : SubtreeBound4 4 4 false p3051 :=
  checkPartition4_sound d3051 _ _ _ _ (by decide +kernel)
noncomputable def p3900 : PartialMachine 4 := unpackPartial4 27017308907
noncomputable def d3900 : SubtreeDB4 := (.node 28046502359 ⟨3,4,false,p4277,b4277⟩ (.node 27617671754 ⟨3,4,false,p4081,b4081⟩ (.node 27360373391 ⟨3,4,false,p4079,b4079⟩ (.node 27274607270 ⟨3,4,false,p4078,b4078⟩ (.node 27188841149 ⟨3,4,false,p3901,b3901⟩ .empty .empty) .empty) (.node 27446139512 ⟨3,4,false,p4080,b4080⟩ .empty .empty)) (.node 27789203996 ⟨3,4,false,p4211,b4211⟩ (.node 27703437875 ⟨3,4,false,p4162,b4162⟩ .empty .empty) (.node 27874970117 ⟨3,4,false,p4276,b4276⟩ .empty .empty))) (.node 28475332964 ⟨3,4,false,p4569,b4569⟩ (.node 28218034601 ⟨3,4,false,p4567,b4567⟩ (.node 28132268480 ⟨3,4,false,p4390,b4390⟩ .empty .empty) (.node 28303800722 ⟨3,4,false,p4568,b4568⟩ .empty .empty)) (.node 28646865206 ⟨3,4,false,p4827,b4827⟩ (.node 28561099085 ⟨3,4,false,p4698,b4698⟩ .empty .empty) (.node 28732631327 ⟨3,4,false,p4924,b4924⟩ .empty .empty))))
theorem b3900 : SubtreeBound4 4 4 false p3900 :=
  checkPartition4_sound d3900 _ _ _ _ (by decide +kernel)
noncomputable def p4928 : PartialMachine 4 := unpackPartial4 36022751612
noncomputable def d4928 : SubtreeDB4 := (.node 37051945064 ⟨3,4,false,p5081,b5081⟩ (.node 36623114459 ⟨3,4,false,p5077,b5077⟩ (.node 36365816096 ⟨3,4,false,p5027,b5027⟩ (.node 36280049975 ⟨3,4,false,p4994,b4994⟩ (.node 36194283854 ⟨3,4,false,p4929,b4929⟩ .empty .empty) .empty) (.node 36451582217 ⟨3,4,false,p5076,b5076⟩ .empty .empty)) (.node 36794646701 ⟨3,4,false,p5079,b5079⟩ (.node 36708880580 ⟨3,4,false,p5078,b5078⟩ .empty .empty) (.node 36880412822 ⟨3,4,false,p5080,b5080⟩ .empty .empty))) (.node 37480775669 ⟨3,4,false,p5581,b5581⟩ (.node 37223477306 ⟨3,4,false,p5451,b5451⟩ (.node 37137711185 ⟨3,4,false,p5274,b5274⟩ .empty .empty) (.node 37309243427 ⟨3,4,false,p5580,b5580⟩ .empty .empty)) (.node 37652307911 ⟨3,4,false,p5583,b5583⟩ (.node 37566541790 ⟨3,4,false,p5582,b5582⟩ .empty .empty) (.node 37738074032 ⟨3,4,false,p5584,b5584⟩ .empty .empty))))
theorem b4928 : SubtreeBound4 4 4 false p4928 :=
  checkPartition4_sound d4928 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part071
