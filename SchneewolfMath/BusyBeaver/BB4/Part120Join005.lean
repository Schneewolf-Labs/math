import SchneewolfMath.BusyBeaver.BB4.Part120Join000
import SchneewolfMath.BusyBeaver.BB4.Part120Join001
import SchneewolfMath.BusyBeaver.BB4.Part120Join002
import SchneewolfMath.BusyBeaver.BB4.Part120Join003
import SchneewolfMath.BusyBeaver.BB4.Part120Join004
import SchneewolfMath.BusyBeaver.BB4.Part120Tree000
import SchneewolfMath.BusyBeaver.BB4.Part120Tree001
import SchneewolfMath.BusyBeaver.BB4.Part120Tree002
import SchneewolfMath.BusyBeaver.BB4.Part120Tree003
import SchneewolfMath.BusyBeaver.BB4.Part120Tree004
import SchneewolfMath.BusyBeaver.BB4.Part120Tree005
import SchneewolfMath.BusyBeaver.BB4.Part120Tree006
import SchneewolfMath.BusyBeaver.BB4.Part120Tree007
import SchneewolfMath.BusyBeaver.BB4.Part120Tree008
import SchneewolfMath.BusyBeaver.BB4.Part120Tree009
import SchneewolfMath.BusyBeaver.BB4.Part120Tree010
import SchneewolfMath.BusyBeaver.BB4.Part120Tree011
import SchneewolfMath.BusyBeaver.BB4.Part120Tree012
import SchneewolfMath.BusyBeaver.BB4.Part120Tree013
import SchneewolfMath.BusyBeaver.BB4.Part120Tree014
import SchneewolfMath.BusyBeaver.BB4.Part120Tree015
import SchneewolfMath.BusyBeaver.BB4.Part120Tree016
import SchneewolfMath.BusyBeaver.BB4.Part120Tree020
import SchneewolfMath.BusyBeaver.BB4.Part120Tree024
import SchneewolfMath.BusyBeaver.BB4.Part120Tree025
import SchneewolfMath.BusyBeaver.BB4.Part120Tree026
import SchneewolfMath.BusyBeaver.BB4.Part120Tree028
import SchneewolfMath.BusyBeaver.BB4.Part120Tree029
import SchneewolfMath.BusyBeaver.BB4.Part120Tree030
import SchneewolfMath.BusyBeaver.BB4.Part120Tree032
import SchneewolfMath.BusyBeaver.BB4.Part120Tree033
import SchneewolfMath.BusyBeaver.BB4.Part120Tree034
import SchneewolfMath.BusyBeaver.BB4.Part120Tree037
import SchneewolfMath.BusyBeaver.BB4.Part120Tree041
import SchneewolfMath.BusyBeaver.BB4.Part120Tree042
import SchneewolfMath.BusyBeaver.BB4.Part120Tree043
import SchneewolfMath.BusyBeaver.BB4.Part120Tree046
import SchneewolfMath.BusyBeaver.BB4.Part120Tree048
import SchneewolfMath.BusyBeaver.BB4.Part120Tree050
import SchneewolfMath.BusyBeaver.BB4.Part120Tree052
import SchneewolfMath.BusyBeaver.BB4.Part120Tree053
import SchneewolfMath.BusyBeaver.BB4.Part120Tree054
import SchneewolfMath.BusyBeaver.BB4.Part120Tree055
import SchneewolfMath.BusyBeaver.BB4.Part120Tree057
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part120
noncomputable def p2 : PartialMachine 4 := unpackPartial4 318561660
noncomputable def d2 : SubtreeDB4 := (.node 320895432 ⟨3,4,false,p11,b11⟩ (.node 319923027 ⟨3,4,false,p7,b7⟩ (.node 319339584 ⟨3,4,false,p5,b5⟩ (.node 319145103 ⟨3,4,false,p4,b4⟩ (.node 318950622 ⟨3,4,false,p3,b3⟩ .empty .empty) .empty) (.node 319534065 ⟨3,4,false,p6,b6⟩ .empty .empty)) (.node 320311989 ⟨3,4,false,p9,b9⟩ (.node 320117508 ⟨3,4,false,p8,b8⟩ .empty .empty) (.node 320506470 ⟨3,4,false,p10,b10⟩ .empty .empty))) (.node 321867837 ⟨3,4,false,p159,b159⟩ (.node 321284394 ⟨3,4,false,p157,b157⟩ (.node 321089913 ⟨3,4,false,p156,b156⟩ .empty .empty) (.node 321478875 ⟨3,4,false,p158,b158⟩ .empty .empty)) (.node 322256799 ⟨3,4,false,p321,b321⟩ (.node 322062318 ⟨3,4,false,p320,b320⟩ .empty .empty) (.node 322451280 ⟨3,4,false,p498,b498⟩ .empty .empty))))
theorem b2 : SubtreeBound4 4 4 false p2 :=
  checkPartition4_sound d2 _ _ _ _ (by decide +kernel)
noncomputable def p595 : PartialMachine 4 := unpackPartial4 404327781
noncomputable def d595 : SubtreeDB4 := (.node 406661553 ⟨3,4,false,p748,b748⟩ (.node 405689148 ⟨3,4,false,p600,b600⟩ (.node 405105705 ⟨3,4,false,p598,b598⟩ (.node 404911224 ⟨3,4,false,p597,b597⟩ (.node 404716743 ⟨3,4,false,p596,b596⟩ .empty .empty) .empty) (.node 405300186 ⟨3,4,false,p599,b599⟩ .empty .empty)) (.node 406078110 ⟨3,4,false,p746,b746⟩ (.node 405883629 ⟨3,4,false,p745,b745⟩ .empty .empty) (.node 406272591 ⟨3,4,false,p747,b747⟩ .empty .empty))) (.node 407633958 ⟨3,4,false,p944,b944⟩ (.node 407050515 ⟨3,4,false,p942,b942⟩ (.node 406856034 ⟨3,4,false,p941,b941⟩ .empty .empty) (.node 407244996 ⟨3,4,false,p943,b943⟩ .empty .empty)) (.node 408022920 ⟨3,4,false,p1202,b1202⟩ (.node 407828439 ⟨3,4,false,p1201,b1201⟩ .empty .empty) (.node 408217401 ⟨3,4,false,p1347,b1347⟩ .empty .empty))))
theorem b595 : SubtreeBound4 4 4 false p595 :=
  checkPartition4_sound d595 _ _ _ _ (by decide +kernel)
noncomputable def p1349 : PartialMachine 4 := unpackPartial4 661626144
noncomputable def d1349 : SubtreeDB4 := (.node 661626396 ⟨3,4,false,p1550,b1550⟩ (.node 661626291 ⟨3,4,false,p1450,b1450⟩ (.node 661626228 ⟨3,4,false,p1400,b1400⟩ (.node 661626207 ⟨3,4,false,p1351,b1351⟩ (.node 661626186 ⟨3,4,false,p1350,b1350⟩ .empty .empty) .empty) (.node 661626249 ⟨3,4,false,p1449,b1449⟩ .empty .empty)) (.node 661626333 ⟨3,4,false,p1500,b1500⟩ (.node 661626312 ⟨3,4,false,p1451,b1451⟩ .empty .empty) (.node 661626354 ⟨3,4,false,p1549,b1549⟩ .empty .empty))) (.node 661626501 ⟨3,4,false,p1922,b1922⟩ (.node 661626438 ⟨3,4,false,p1792,b1792⟩ (.node 661626417 ⟨3,4,false,p1711,b1711⟩ .empty .empty) (.node 661626459 ⟨3,4,false,p1921,b1921⟩ .empty .empty)) (.node 661626543 ⟨3,4,false,p2084,b2084⟩ (.node 661626522 ⟨3,4,false,p2083,b2083⟩ .empty .empty) (.node 661626564 ⟨3,4,false,p2229,b2229⟩ .empty .empty))))
theorem b1349 : SubtreeBound4 4 4 false p1349 :=
  checkPartition4_sound d1349 _ _ _ _ (by decide +kernel)
noncomputable def p2230 : PartialMachine 4 := unpackPartial4 747392265
noncomputable def d2230 : SubtreeDB4 := (.node 747503397 ⟨3,4,false,p2463,b2463⟩ (.node 747457092 ⟨3,4,false,p2347,b2347⟩ (.node 747429309 ⟨3,4,false,p2265,b2265⟩ (.node 747420048 ⟨3,4,false,p2232,b2232⟩ (.node 747410787 ⟨3,4,false,p2231,b2231⟩ .empty .empty) .empty) (.node 747438570 ⟨3,4,false,p2298,b2298⟩ .empty .empty)) (.node 747475614 ⟨3,4,false,p2397,b2397⟩ (.node 747466353 ⟨3,4,false,p2348,b2348⟩ .empty .empty) (.node 747484875 ⟨3,4,false,p2430,b2430⟩ .empty .empty))) (.node 747549702 ⟨3,4,false,p2755,b2755⟩ (.node 747521919 ⟨3,4,false,p2657,b2657⟩ (.node 747512658 ⟨3,4,false,p2624,b2624⟩ .empty .empty) (.node 747531180 ⟨3,4,false,p2754,b2754⟩ .empty .empty)) (.node 747568224 ⟨3,4,false,p2965,b2965⟩ (.node 747558963 ⟨3,4,false,p2964,b2964⟩ .empty .empty) (.node 747577485 ⟨3,4,false,p3110,b3110⟩ .empty .empty))))
theorem b2230 : SubtreeBound4 4 4 false p2230 :=
  checkPartition4_sound d2230 _ _ _ _ (by decide +kernel)
noncomputable def p3256 : PartialMachine 4 := unpackPartial4 918924507
noncomputable def d3256 : SubtreeDB4 := (.node 22531986999 ⟨3,4,false,p3425,b3425⟩ (.node 13526544294 ⟨3,4,false,p3341,b3341⟩ (.node 8123278671 ⟨3,4,false,p3291,b3291⟩ (.node 6322190130 ⟨3,4,false,p3258,b3258⟩ (.node 4521101589 ⟨3,4,false,p3257,b3257⟩ .empty .empty) .empty) (.node 9924367212 ⟨3,4,false,p3340,b3340⟩ .empty .empty)) (.node 17128721376 ⟨3,4,false,p3391,b3391⟩ (.node 15327632835 ⟨3,4,false,p3342,b3342⟩ .empty .empty) (.node 18929809917 ⟨3,4,false,p3424,b3424⟩ .empty .empty))) (.node 31537429704 ⟨3,4,false,p3765,b3765⟩ (.node 26134164081 ⟨3,4,false,p3667,b3667⟩ (.node 24333075540 ⟨3,4,false,p3586,b3586⟩ .empty .empty) (.node 27935252622 ⟨3,4,false,p3764,b3764⟩ .empty .empty)) (.node 35139606786 ⟨3,4,false,p3879,b3879⟩ (.node 33338518245 ⟨3,4,false,p3878,b3878⟩ .empty .empty) (.node 36940695327 ⟨3,4,false,p3960,b3960⟩ .empty .empty))))
theorem b3256 : SubtreeBound4 4 4 false p3256 :=
  checkPartition4_sound d3256 _ _ _ _ (by decide +kernel)
noncomputable def p3961 : PartialMachine 4 := unpackPartial4 1090456749
noncomputable def d3961 : SubtreeDB4 := (.node 1090567881 ⟨3,4,false,p4978,b4978⟩ (.node 1090521576 ⟨3,4,false,p4350,b4350⟩ (.node 1090493793 ⟨3,4,false,p4188,b4188⟩ (.node 1090484532 ⟨3,4,false,p4123,b4123⟩ (.node 1090475271 ⟨3,4,false,p3962,b3962⟩ .empty .empty) .empty) (.node 1090503054 ⟨3,4,false,p4189,b4189⟩ .empty .empty)) (.node 1090540098 ⟨3,4,false,p4640,b4640⟩ (.node 1090530837 ⟨3,4,false,p4511,b4511⟩ .empty .empty) (.node 1090549359 ⟨3,4,false,p4801,b4801⟩ .empty .empty))) (.node 1090614186 ⟨3,4,false,p5302,b5302⟩ (.node 1090586403 ⟨3,4,false,p5172,b5172⟩ (.node 1090577142 ⟨3,4,false,p5123,b5123⟩ .empty .empty) (.node 1090595664 ⟨3,4,false,p5173,b5173⟩ .empty .empty)) (.node 1090632708 ⟨3,4,false,p5640,b5640⟩ (.node 1090623447 ⟨3,4,false,p5511,b5511⟩ .empty .empty) (.node 1090641969 ⟨3,4,false,p5849,b5849⟩ .empty .empty))))
theorem b3961 : SubtreeBound4 4 4 false p3961 :=
  checkPartition4_sound d3961 _ _ _ _ (by decide +kernel)
noncomputable def p6090 : PartialMachine 4 := unpackPartial4 1176222870
noncomputable def d6090 : SubtreeDB4 := (.node 1178556642 ⟨3,4,false,p6275,b6275⟩ (.node 1177584237 ⟨3,4,false,p6095,b6095⟩ (.node 1177000794 ⟨3,4,false,p6093,b6093⟩ (.node 1176806313 ⟨3,4,false,p6092,b6092⟩ (.node 1176611832 ⟨3,4,false,p6091,b6091⟩ .empty .empty) .empty) (.node 1177195275 ⟨3,4,false,p6094,b6094⟩ .empty .empty)) (.node 1177973199 ⟨3,4,false,p6273,b6273⟩ (.node 1177778718 ⟨3,4,false,p6272,b6272⟩ .empty .empty) (.node 1178167680 ⟨3,4,false,p6274,b6274⟩ .empty .empty))) (.node 1179529047 ⟨3,4,false,p6455,b6455⟩ (.node 1178945604 ⟨3,4,false,p6453,b6453⟩ (.node 1178751123 ⟨3,4,false,p6452,b6452⟩ .empty .empty) (.node 1179140085 ⟨3,4,false,p6454,b6454⟩ .empty .empty)) (.node 1179918009 ⟨3,4,false,p6697,b6697⟩ (.node 1179723528 ⟨3,4,false,p6696,b6696⟩ .empty .empty) (.node 1180112490 ⟨3,4,false,p6874,b6874⟩ .empty .empty))))
theorem b6090 : SubtreeBound4 4 4 false p6090 :=
  checkPartition4_sound d6090 _ _ _ _ (by decide +kernel)
noncomputable def p7019 : PartialMachine 4 := unpackPartial4 1261988991
noncomputable def d7019 : SubtreeDB4 := (.node 1264322763 ⟨3,4,false,p7412,b7412⟩ (.node 1263350358 ⟨3,4,false,p7024,b7024⟩ (.node 1262766915 ⟨3,4,false,p7022,b7022⟩ (.node 1262572434 ⟨3,4,false,p7021,b7021⟩ (.node 1262377953 ⟨3,4,false,p7020,b7020⟩ .empty .empty) .empty) (.node 1262961396 ⟨3,4,false,p7023,b7023⟩ .empty .empty)) (.node 1263739320 ⟨3,4,false,p7314,b7314⟩ (.node 1263544839 ⟨3,4,false,p7185,b7185⟩ .empty .empty) (.node 1263933801 ⟨3,4,false,p7315,b7315⟩ .empty .empty))) (.node 1265295168 ⟨3,4,false,p7608,b7608⟩ (.node 1264711725 ⟨3,4,false,p7606,b7606⟩ (.node 1264517244 ⟨3,4,false,p7605,b7605⟩ .empty .empty) (.node 1264906206 ⟨3,4,false,p7607,b7607⟩ .empty .empty)) (.node 1265684130 ⟨3,4,false,p7978,b7978⟩ (.node 1265489649 ⟨3,4,false,p7801,b7801⟩ .empty .empty) (.node 1265878611 ⟨3,4,false,p8107,b8107⟩ .empty .empty))))
theorem b7019 : SubtreeBound4 4 4 false p7019 :=
  checkPartition4_sound d7019 _ _ _ _ (by decide +kernel)
noncomputable def p8253 : PartialMachine 4 := unpackPartial4 1519287354
noncomputable def d8253 : SubtreeDB4 := (.node 1519287606 ⟨3,4,false,p9062,b9062⟩ (.node 1519287501 ⟨3,4,false,p8626,b8626⟩ (.node 1519287438 ⟨3,4,false,p8464,b8464⟩ (.node 1519287417 ⟨3,4,false,p8255,b8255⟩ (.node 1519287396 ⟨3,4,false,p8254,b8254⟩ .empty .empty) .empty) (.node 1519287459 ⟨3,4,false,p8465,b8465⟩ .empty .empty)) (.node 1519287543 ⟨3,4,false,p8804,b8804⟩ (.node 1519287522 ⟨3,4,false,p8627,b8627⟩ .empty .empty) (.node 1519287564 ⟨3,4,false,p8933,b8933⟩ .empty .empty))) (.node 1519287711 ⟨3,4,false,p9578,b9578⟩ (.node 1519287648 ⟨3,4,false,p9432,b9432⟩ (.node 1519287627 ⟨3,4,false,p9223,b9223⟩ .empty .empty) (.node 1519287669 ⟨3,4,false,p9433,b9433⟩ .empty .empty)) (.node 1519287753 ⟨3,4,false,p9868,b9868⟩ (.node 1519287732 ⟨3,4,false,p9707,b9707⟩ .empty .empty) (.node 1519287774 ⟨3,4,false,p10061,b10061⟩ .empty .empty))))
theorem b8253 : SubtreeBound4 4 4 false p8253 :=
  checkPartition4_sound d8253 _ _ _ _ (by decide +kernel)
noncomputable def p10190 : PartialMachine 4 := unpackPartial4 1605053475
noncomputable def d10190 : SubtreeDB4 := (.node 1605164607 ⟨3,4,false,p10775,b10775⟩ (.node 1605118302 ⟨3,4,false,p10547,b10547⟩ (.node 1605090519 ⟨3,4,false,p10401,b10401⟩ (.node 1605081258 ⟨3,4,false,p10352,b10352⟩ (.node 1605071997 ⟨3,4,false,p10191,b10191⟩ .empty .empty) .empty) (.node 1605099780 ⟨3,4,false,p10402,b10402⟩ .empty .empty)) (.node 1605136824 ⟨3,4,false,p10677,b10677⟩ (.node 1605127563 ⟨3,4,false,p10548,b10548⟩ .empty .empty) (.node 1605146085 ⟨3,4,false,p10774,b10774⟩ .empty .empty))) (.node 1605210912 ⟨3,4,false,p11067,b11067⟩ (.node 1605183129 ⟨3,4,false,p10953,b10953⟩ (.node 1605173868 ⟨3,4,false,p10920,b10920⟩ .empty .empty) (.node 1605192390 ⟨3,4,false,p10954,b10954⟩ .empty .empty)) (.node 1605229434 ⟨3,4,false,p11325,b11325⟩ (.node 1605220173 ⟨3,4,false,p11196,b11196⟩ .empty .empty) (.node 1605238695 ⟨3,4,false,p11502,b11502⟩ .empty .empty))))
theorem b10190 : SubtreeBound4 4 4 false p10190 :=
  checkPartition4_sound d10190 _ _ _ _ (by decide +kernel)
noncomputable def p11599 : PartialMachine 4 := unpackPartial4 1690819596
noncomputable def d11599 : SubtreeDB4 := (.node 23303882088 ⟨3,4,false,p12344,b12344⟩ (.node 14298439383 ⟨3,4,false,p11876,b11876⟩ (.node 8895173760 ⟨3,4,false,p11666,b11666⟩ (.node 7094085219 ⟨3,4,false,p11601,b11601⟩ (.node 5292996678 ⟨3,4,false,p11600,b11600⟩ .empty .empty) .empty) (.node 10696262301 ⟨3,4,false,p11731,b11731⟩ .empty .empty)) (.node 17900616465 ⟨3,4,false,p12262,b12262⟩ (.node 16099527924 ⟨3,4,false,p12069,b12069⟩ .empty .empty) (.node 19701705006 ⟨3,4,false,p12263,b12263⟩ .empty .empty))) (.node 32309324793 ⟨3,4,false,p12748,b12748⟩ (.node 26906059170 ⟨3,4,false,p12650,b12650⟩ (.node 25104970629 ⟨3,4,false,p12553,b12553⟩ .empty .empty) (.node 28707147711 ⟨3,4,false,p12747,b12747⟩ .empty .empty)) (.node 35911501875 ⟨3,4,false,p13054,b13054⟩ (.node 34110413334 ⟨3,4,false,p12893,b12893⟩ .empty .empty) (.node 37712590416 ⟨3,4,false,p13055,b13055⟩ .empty .empty))))
theorem b11599 : SubtreeBound4 4 4 false p11599 :=
  checkPartition4_sound d11599 _ _ _ _ (by decide +kernel)
noncomputable def p13136 : PartialMachine 4 := unpackPartial4 1776585717
noncomputable def d13136 : SubtreeDB4 := (.node 23389648209 ⟨3,4,false,p13625,b13625⟩ (.node 14384205504 ⟨3,4,false,p13445,b13445⟩ (.node 8980939881 ⟨3,4,false,p13443,b13443⟩ (.node 7179851340 ⟨3,4,false,p13282,b13282⟩ (.node 5378762799 ⟨3,4,false,p13137,b13137⟩ .empty .empty) .empty) (.node 10782028422 ⟨3,4,false,p13444,b13444⟩ .empty .empty)) (.node 17986382586 ⟨3,4,false,p13591,b13591⟩ (.node 16185294045 ⟨3,4,false,p13446,b13446⟩ .empty .empty) (.node 19787471127 ⟨3,4,false,p13624,b13624⟩ .empty .empty))) (.node 32395090914 ⟨3,4,false,p14013,b14013⟩ (.node 26991825291 ⟨3,4,false,p14011,b14011⟩ (.node 25190736750 ⟨3,4,false,p13802,b13802⟩ .empty .empty) (.node 28792913832 ⟨3,4,false,p14012,b14012⟩ .empty .empty)) (.node 35997267996 ⟨3,4,false,p14255,b14255⟩ (.node 34196179455 ⟨3,4,false,p14126,b14126⟩ .empty .empty) (.node 37798356537 ⟨3,4,false,p14336,b14336⟩ .empty .empty))))
theorem b13136 : SubtreeBound4 4 4 false p13136 :=
  checkPartition4_sound d13136 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part120
