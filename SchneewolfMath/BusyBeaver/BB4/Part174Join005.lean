import SchneewolfMath.BusyBeaver.BB4.Part174Join000
import SchneewolfMath.BusyBeaver.BB4.Part174Join001
import SchneewolfMath.BusyBeaver.BB4.Part174Join002
import SchneewolfMath.BusyBeaver.BB4.Part174Join003
import SchneewolfMath.BusyBeaver.BB4.Part174Join004
import SchneewolfMath.BusyBeaver.BB4.Part174Tree000
import SchneewolfMath.BusyBeaver.BB4.Part174Tree001
import SchneewolfMath.BusyBeaver.BB4.Part174Tree003
import SchneewolfMath.BusyBeaver.BB4.Part174Tree004
import SchneewolfMath.BusyBeaver.BB4.Part174Tree005
import SchneewolfMath.BusyBeaver.BB4.Part174Tree006
import SchneewolfMath.BusyBeaver.BB4.Part174Tree008
import SchneewolfMath.BusyBeaver.BB4.Part174Tree009
import SchneewolfMath.BusyBeaver.BB4.Part174Tree010
import SchneewolfMath.BusyBeaver.BB4.Part174Tree011
import SchneewolfMath.BusyBeaver.BB4.Part174Tree013
import SchneewolfMath.BusyBeaver.BB4.Part174Tree014
import SchneewolfMath.BusyBeaver.BB4.Part174Tree015
import SchneewolfMath.BusyBeaver.BB4.Part174Tree016
import SchneewolfMath.BusyBeaver.BB4.Part174Tree017
import SchneewolfMath.BusyBeaver.BB4.Part174Tree018
import SchneewolfMath.BusyBeaver.BB4.Part174Tree019
import SchneewolfMath.BusyBeaver.BB4.Part174Tree022
import SchneewolfMath.BusyBeaver.BB4.Part174Tree023
import SchneewolfMath.BusyBeaver.BB4.Part174Tree025
import SchneewolfMath.BusyBeaver.BB4.Part174Tree027
import SchneewolfMath.BusyBeaver.BB4.Part174Tree028
import SchneewolfMath.BusyBeaver.BB4.Part174Tree029
import SchneewolfMath.BusyBeaver.BB4.Part174Tree030
import SchneewolfMath.BusyBeaver.BB4.Part174Tree031
import SchneewolfMath.BusyBeaver.BB4.Part174Tree033
import SchneewolfMath.BusyBeaver.BB4.Part174Tree034
import SchneewolfMath.BusyBeaver.BB4.Part174Tree036
import SchneewolfMath.BusyBeaver.BB4.Part174Tree037
import SchneewolfMath.BusyBeaver.BB4.Part174Tree039
import SchneewolfMath.BusyBeaver.BB4.Part174Tree041
import SchneewolfMath.BusyBeaver.BB4.Part174Tree042
import SchneewolfMath.BusyBeaver.BB4.Part174Tree044
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part174
noncomputable def p2 : PartialMachine 4 := unpackPartial4 5444112825
noncomputable def d2 : SubtreeDB4 := (.node 5446446597 ⟨3,4,false,p315,b315⟩ (.node 5445474192 ⟨3,4,false,p87,b87⟩ (.node 5444890749 ⟨3,4,false,p5,b5⟩ (.node 5444696268 ⟨3,4,false,p4,b4⟩ (.node 5444501787 ⟨3,4,false,p3,b3⟩ .empty .empty) .empty) (.node 5445085230 ⟨3,4,false,p6,b6⟩ .empty .empty)) (.node 5445863154 ⟨3,4,false,p281,b281⟩ (.node 5445668673 ⟨3,4,false,p184,b184⟩ .empty .empty) (.node 5446057635 ⟨3,4,false,p314,b314⟩ .empty .empty))) (.node 5447419002 ⟨3,4,false,p575,b575⟩ (.node 5446835559 ⟨3,4,false,p461,b461⟩ (.node 5446641078 ⟨3,4,false,p460,b460⟩ .empty .empty) (.node 5447030040 ⟨3,4,false,p462,b462⟩ .empty .empty)) (.node 5447807964 ⟨3,4,false,p785,b785⟩ (.node 5447613483 ⟨3,4,false,p688,b688⟩ .empty .empty) (.node 5448002445 ⟨3,4,false,p818,b818⟩ .empty .empty))))
theorem b2 : SubtreeBound4 4 4 false p2 :=
  checkPartition4_sound d2 _ _ _ _ (by decide +kernel)
noncomputable def p963 : PartialMachine 4 := unpackPartial4 7245201366
noncomputable def d963 : SubtreeDB4 := (.node 7247535138 ⟨3,4,false,p1132,b1132⟩ (.node 7246562733 ⟨3,4,false,p1000,b1000⟩ (.node 7245979290 ⟨3,4,false,p966,b966⟩ (.node 7245784809 ⟨3,4,false,p965,b965⟩ (.node 7245590328 ⟨3,4,false,p964,b964⟩ .empty .empty) .empty) (.node 7246173771 ⟨3,4,false,p967,b967⟩ .empty .empty)) (.node 7246951695 ⟨3,4,false,p1098,b1098⟩ (.node 7246757214 ⟨3,4,false,p1001,b1001⟩ .empty .empty) (.node 7247146176 ⟨3,4,false,p1099,b1099⟩ .empty .empty))) (.node 7248507543 ⟨3,4,false,p1392,b1392⟩ (.node 7247924100 ⟨3,4,false,p1294,b1294⟩ (.node 7247729619 ⟨3,4,false,p1293,b1293⟩ .empty .empty) (.node 7248118581 ⟨3,4,false,p1295,b1295⟩ .empty .empty)) (.node 7248896505 ⟨3,4,false,p1394,b1394⟩ (.node 7248702024 ⟨3,4,false,p1393,b1393⟩ .empty .empty) (.node 7249090986 ⟨3,4,false,p1395,b1395⟩ .empty .empty))))
theorem b963 : SubtreeBound4 4 4 false p963 :=
  checkPartition4_sound d963 _ _ _ _ (by decide +kernel)
noncomputable def p1476 : PartialMachine 4 := unpackPartial4 9046289907
noncomputable def d1476 : SubtreeDB4 := (.node 10075483359 ⟨3,4,false,p1789,b1789⟩ (.node 9646652754 ⟨3,4,false,p1625,b1625⟩ (.node 9389354391 ⟨3,4,false,p1575,b1575⟩ (.node 9303588270 ⟨3,4,false,p1478,b1478⟩ (.node 9217822149 ⟨3,4,false,p1477,b1477⟩ .empty .empty) .empty) (.node 9475120512 ⟨3,4,false,p1624,b1624⟩ .empty .empty)) (.node 9818184996 ⟨3,4,false,p1739,b1739⟩ (.node 9732418875 ⟨3,4,false,p1626,b1626⟩ .empty .empty) (.node 9903951117 ⟨3,4,false,p1788,b1788⟩ .empty .empty))) (.node 10504313964 ⟨3,4,false,p2177,b2177⟩ (.node 10247015601 ⟨3,4,false,p2079,b2079⟩ (.node 10161249480 ⟨3,4,false,p1966,b1966⟩ .empty .empty) (.node 10332781722 ⟨3,4,false,p2176,b2176⟩ .empty .empty)) (.node 10675846206 ⟨3,4,false,p2179,b2179⟩ (.node 10590080085 ⟨3,4,false,p2178,b2178⟩ .empty .empty) (.node 10761612327 ⟨3,4,false,p2276,b2276⟩ .empty .empty))))
theorem b1476 : SubtreeBound4 4 4 false p1476 :=
  checkPartition4_sound d1476 _ _ _ _ (by decide +kernel)
noncomputable def p2278 : PartialMachine 4 := unpackPartial4 14449555530
noncomputable def d2278 : SubtreeDB4 := (.node 14451889302 ⟨3,4,false,p2719,b2719⟩ (.node 14450916897 ⟨3,4,false,p2491,b2491⟩ (.node 14450333454 ⟨3,4,false,p2393,b2393⟩ (.node 14450138973 ⟨3,4,false,p2392,b2392⟩ (.node 14449944492 ⟨3,4,false,p2279,b2279⟩ .empty .empty) .empty) (.node 14450527935 ⟨3,4,false,p2394,b2394⟩ .empty .empty)) (.node 14451305859 ⟨3,4,false,p2685,b2685⟩ (.node 14451111378 ⟨3,4,false,p2588,b2588⟩ .empty .empty) (.node 14451500340 ⟨3,4,false,p2718,b2718⟩ .empty .empty))) (.node 14452861707 ⟨3,4,false,p3027,b3027⟩ (.node 14452278264 ⟨3,4,false,p2881,b2881⟩ (.node 14452083783 ⟨3,4,false,p2880,b2880⟩ .empty .empty) (.node 14452472745 ⟨3,4,false,p2882,b2882⟩ .empty .empty)) (.node 14453250669 ⟨3,4,false,p3269,b3269⟩ (.node 14453056188 ⟨3,4,false,p3156,b3156⟩ .empty .empty) (.node 14453445150 ⟨3,4,false,p3334,b3334⟩ .empty .empty))))
theorem b2278 : SubtreeBound4 4 4 false p2278 :=
  checkPartition4_sound d2278 _ _ _ _ (by decide +kernel)
noncomputable def p3335 : PartialMachine 4 := unpackPartial4 16250644071
noncomputable def d3335 : SubtreeDB4 := (.node 16252977843 ⟨3,4,false,p3504,b3504⟩ (.node 16252005438 ⟨3,4,false,p3372,b3372⟩ (.node 16251421995 ⟨3,4,false,p3338,b3338⟩ (.node 16251227514 ⟨3,4,false,p3337,b3337⟩ (.node 16251033033 ⟨3,4,false,p3336,b3336⟩ .empty .empty) .empty) (.node 16251616476 ⟨3,4,false,p3339,b3339⟩ .empty .empty)) (.node 16252394400 ⟨3,4,false,p3470,b3470⟩ (.node 16252199919 ⟨3,4,false,p3373,b3373⟩ .empty .empty) (.node 16252588881 ⟨3,4,false,p3471,b3471⟩ .empty .empty))) (.node 16253950248 ⟨3,4,false,p3748,b3748⟩ (.node 16253366805 ⟨3,4,false,p3650,b3650⟩ (.node 16253172324 ⟨3,4,false,p3649,b3649⟩ .empty .empty) (.node 16253561286 ⟨3,4,false,p3651,b3651⟩ .empty .empty)) (.node 16254339210 ⟨3,4,false,p3750,b3750⟩ (.node 16254144729 ⟨3,4,false,p3749,b3749⟩ .empty .empty) (.node 16254533691 ⟨3,4,false,p3751,b3751⟩ .empty .empty))))
theorem b3335 : SubtreeBound4 4 4 false p3335 :=
  checkPartition4_sound d3335 _ _ _ _ (by decide +kernel)
noncomputable def p3832 : PartialMachine 4 := unpackPartial4 18051732612
noncomputable def d3832 : SubtreeDB4 := (.node 19080926064 ⟨3,4,false,p4145,b4145⟩ (.node 18652095459 ⟨3,4,false,p3981,b3981⟩ (.node 18394797096 ⟨3,4,false,p3931,b3931⟩ (.node 18309030975 ⟨3,4,false,p3834,b3834⟩ (.node 18223264854 ⟨3,4,false,p3833,b3833⟩ .empty .empty) .empty) (.node 18480563217 ⟨3,4,false,p3980,b3980⟩ .empty .empty)) (.node 18823627701 ⟨3,4,false,p4095,b4095⟩ (.node 18737861580 ⟨3,4,false,p3982,b3982⟩ .empty .empty) (.node 18909393822 ⟨3,4,false,p4144,b4144⟩ .empty .empty))) (.node 19509756669 ⟨3,4,false,p4485,b4485⟩ (.node 19252458306 ⟨3,4,false,p4387,b4387⟩ (.node 19166692185 ⟨3,4,false,p4290,b4290⟩ .empty .empty) (.node 19338224427 ⟨3,4,false,p4484,b4484⟩ .empty .empty)) (.node 19681288911 ⟨3,4,false,p4487,b4487⟩ (.node 19595522790 ⟨3,4,false,p4486,b4486⟩ .empty .empty) (.node 19767055032 ⟨3,4,false,p4584,b4584⟩ .empty .empty))))
theorem b3832 : SubtreeBound4 4 4 false p3832 :=
  checkPartition4_sound d3832 _ _ _ _ (by decide +kernel)
noncomputable def p4585 : PartialMachine 4 := unpackPartial4 21653909694
noncomputable def d4585 : SubtreeDB4 := (.node 21654020826 ⟨3,4,false,p5442,b5442⟩ (.node 21653974521 ⟨3,4,false,p5038,b5038⟩ (.node 21653946738 ⟨3,4,false,p4908,b4908⟩ (.node 21653937477 ⟨3,4,false,p4779,b4779⟩ (.node 21653928216 ⟨3,4,false,p4586,b4586⟩ .empty .empty) .empty) (.node 21653955999 ⟨3,4,false,p5037,b5037⟩ .empty .empty)) (.node 21653993043 ⟨3,4,false,p5200,b5200⟩ (.node 21653983782 ⟨3,4,false,p5039,b5039⟩ .empty .empty) (.node 21654002304 ⟨3,4,false,p5329,b5329⟩ .empty .empty))) (.node 21654067131 ⟨3,4,false,p5686,b5686⟩ (.node 21654039348 ⟨3,4,false,p5684,b5684⟩ (.node 21654030087 ⟨3,4,false,p5587,b5587⟩ .empty .empty) (.node 21654048609 ⟨3,4,false,p5685,b5685⟩ .empty .empty)) (.node 21654085653 ⟨3,4,false,p5688,b5688⟩ (.node 21654076392 ⟨3,4,false,p5687,b5687⟩ .empty .empty) (.node 21654094914 ⟨3,4,false,p5833,b5833⟩ .empty .empty))))
theorem b4585 : SubtreeBound4 4 4 false p4585 :=
  checkPartition4_sound d4585 _ _ _ _ (by decide +kernel)
noncomputable def p5994 : PartialMachine 4 := unpackPartial4 23454998235
noncomputable def d5994 : SubtreeDB4 := (.node 23457332007 ⟨3,4,false,p6371,b6371⟩ (.node 23456359602 ⟨3,4,false,p6079,b6079⟩ (.node 23455776159 ⟨3,4,false,p5997,b5997⟩ (.node 23455581678 ⟨3,4,false,p5996,b5996⟩ (.node 23455387197 ⟨3,4,false,p5995,b5995⟩ .empty .empty) .empty) (.node 23455970640 ⟨3,4,false,p5998,b5998⟩ .empty .empty)) (.node 23456748564 ⟨3,4,false,p6369,b6369⟩ (.node 23456554083 ⟨3,4,false,p6240,b6240⟩ .empty .empty) (.node 23456943045 ⟨3,4,false,p6370,b6370⟩ .empty .empty))) (.node 23458304412 ⟨3,4,false,p6599,b6599⟩ (.node 23457720969 ⟨3,4,false,p6485,b6485⟩ (.node 23457526488 ⟨3,4,false,p6484,b6484⟩ .empty .empty) (.node 23457915450 ⟨3,4,false,p6486,b6486⟩ .empty .empty)) (.node 23458693374 ⟨3,4,false,p6889,b6889⟩ (.node 23458498893 ⟨3,4,false,p6760,b6760⟩ .empty .empty) (.node 23458887855 ⟨3,4,false,p6890,b6890⟩ .empty .empty))))
theorem b5994 : SubtreeBound4 4 4 false p5994 :=
  checkPartition4_sound d5994 _ _ _ _ (by decide +kernel)
noncomputable def p7003 : PartialMachine 4 := unpackPartial4 25256086776
noncomputable def d7003 : SubtreeDB4 := (.node 25258420548 ⟨3,4,false,p7300,b7300⟩ (.node 25257448143 ⟨3,4,false,p7072,b7072⟩ (.node 25256864700 ⟨3,4,false,p7006,b7006⟩ (.node 25256670219 ⟨3,4,false,p7005,b7005⟩ (.node 25256475738 ⟨3,4,false,p7004,b7004⟩ .empty .empty) .empty) (.node 25257059181 ⟨3,4,false,p7007,b7007⟩ .empty .empty)) (.node 25257837105 ⟨3,4,false,p7266,b7266⟩ (.node 25257642624 ⟨3,4,false,p7169,b7169⟩ .empty .empty) (.node 25258031586 ⟨3,4,false,p7299,b7299⟩ .empty .empty))) (.node 25259392953 ⟨3,4,false,p7576,b7576⟩ (.node 25258809510 ⟨3,4,false,p7478,b7478⟩ (.node 25258615029 ⟨3,4,false,p7477,b7477⟩ .empty .empty) (.node 25259003991 ⟨3,4,false,p7479,b7479⟩ .empty .empty)) (.node 25259781915 ⟨3,4,false,p7786,b7786⟩ (.node 25259587434 ⟨3,4,false,p7689,b7689⟩ .empty .empty) (.node 25259976396 ⟨3,4,false,p7819,b7819⟩ .empty .empty))))
theorem b7003 : SubtreeBound4 4 4 false p7003 :=
  checkPartition4_sound d7003 _ _ _ _ (by decide +kernel)
noncomputable def p7820 : PartialMachine 4 := unpackPartial4 27057175317
noncomputable def d7820 : SubtreeDB4 := (.node 28086368769 ⟨3,4,false,p8389,b8389⟩ (.node 27657538164 ⟨3,4,false,p8001,b8001⟩ (.node 27400239801 ⟨3,4,false,p7919,b7919⟩ (.node 27314473680 ⟨3,4,false,p7822,b7822⟩ (.node 27228707559 ⟨3,4,false,p7821,b7821⟩ .empty .empty) .empty) (.node 27486005922 ⟨3,4,false,p8000,b8000⟩ .empty .empty)) (.node 27829070406 ⟨3,4,false,p8339,b8339⟩ (.node 27743304285 ⟨3,4,false,p8146,b8146⟩ .empty .empty) (.node 27914836527 ⟨3,4,false,p8388,b8388⟩ .empty .empty))) (.node 28515199374 ⟨3,4,false,p8793,b8793⟩ (.node 28257901011 ⟨3,4,false,p8695,b8695⟩ (.node 28172134890 ⟨3,4,false,p8582,b8582⟩ .empty .empty) (.node 28343667132 ⟨3,4,false,p8792,b8792⟩ .empty .empty)) (.node 28686731616 ⟨3,4,false,p9035,b9035⟩ (.node 28600965495 ⟨3,4,false,p8906,b8906⟩ .empty .empty) (.node 28772497737 ⟨3,4,false,p9132,b9132⟩ .empty .empty))))
theorem b7820 : SubtreeBound4 4 4 false p7820 :=
  checkPartition4_sound d7820 _ _ _ _ (by decide +kernel)
noncomputable def p9135 : PartialMachine 4 := unpackPartial4 34261529481
noncomputable def d9135 : SubtreeDB4 := (.node 34263863253 ⟨3,4,false,p9576,b9576⟩ (.node 34262890848 ⟨3,4,false,p9428,b9428⟩ (.node 34262307405 ⟨3,4,false,p9394,b9394⟩ (.node 34262112924 ⟨3,4,false,p9297,b9297⟩ (.node 34261918443 ⟨3,4,false,p9136,b9136⟩ .empty .empty) .empty) (.node 34262501886 ⟨3,4,false,p9427,b9427⟩ .empty .empty)) (.node 34263279810 ⟨3,4,false,p9542,b9542⟩ (.node 34263085329 ⟨3,4,false,p9429,b9429⟩ .empty .empty) (.node 34263474291 ⟨3,4,false,p9543,b9543⟩ .empty .empty))) (.node 34264835658 ⟨3,4,false,p9980,b9980⟩ (.node 34264252215 ⟨3,4,false,p9930,b9930⟩ (.node 34264057734 ⟨3,4,false,p9785,b9785⟩ .empty .empty) (.node 34264446696 ⟨3,4,false,p9931,b9931⟩ .empty .empty)) (.node 34265224620 ⟨3,4,false,p9982,b9982⟩ (.node 34265030139 ⟨3,4,false,p9981,b9981⟩ .empty .empty) (.node 34265419101 ⟨3,4,false,p9983,b9983⟩ .empty .empty))))
theorem b9135 : SubtreeBound4 4 4 false p9135 :=
  checkPartition4_sound d9135 _ _ _ _ (by decide +kernel)
noncomputable def p10064 : PartialMachine 4 := unpackPartial4 36062618022
noncomputable def d10064 : SubtreeDB4 := (.node 37091811474 ⟨3,4,false,p10681,b10681⟩ (.node 36662980869 ⟨3,4,false,p10453,b10453⟩ (.node 36405682506 ⟨3,4,false,p10403,b10403⟩ (.node 36319916385 ⟨3,4,false,p10210,b10210⟩ (.node 36234150264 ⟨3,4,false,p10065,b10065⟩ .empty .empty) .empty) (.node 36491448627 ⟨3,4,false,p10452,b10452⟩ .empty .empty)) (.node 36834513111 ⟨3,4,false,p10631,b10631⟩ (.node 36748746990 ⟨3,4,false,p10454,b10454⟩ .empty .empty) (.node 36920279232 ⟨3,4,false,p10680,b10680⟩ .empty .empty))) (.node 37520642079 ⟨3,4,false,p11085,b11085⟩ (.node 37263343716 ⟨3,4,false,p11083,b11083⟩ (.node 37177577595 ⟨3,4,false,p10874,b10874⟩ .empty .empty) (.node 37349109837 ⟨3,4,false,p11084,b11084⟩ .empty .empty)) (.node 37692174321 ⟨3,4,false,p11087,b11087⟩ (.node 37606408200 ⟨3,4,false,p11086,b11086⟩ .empty .empty) (.node 37777940442 ⟨3,4,false,p11184,b11184⟩ .empty .empty))))
theorem b10064 : SubtreeBound4 4 4 false p10064 :=
  checkPartition4_sound d10064 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part174
