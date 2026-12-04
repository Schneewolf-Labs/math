import SchneewolfMath.BusyBeaver.BB4.Part079Join000
import SchneewolfMath.BusyBeaver.BB4.Part079Join001
import SchneewolfMath.BusyBeaver.BB4.Part079Join002
import SchneewolfMath.BusyBeaver.BB4.Part079Join003
import SchneewolfMath.BusyBeaver.BB4.Part079Join004
import SchneewolfMath.BusyBeaver.BB4.Part079Join005
import SchneewolfMath.BusyBeaver.BB4.Part079Tree001
import SchneewolfMath.BusyBeaver.BB4.Part079Tree004
import SchneewolfMath.BusyBeaver.BB4.Part079Tree006
import SchneewolfMath.BusyBeaver.BB4.Part079Tree008
import SchneewolfMath.BusyBeaver.BB4.Part079Tree009
import SchneewolfMath.BusyBeaver.BB4.Part079Tree011
import SchneewolfMath.BusyBeaver.BB4.Part079Tree013
import SchneewolfMath.BusyBeaver.BB4.Part079Tree014
import SchneewolfMath.BusyBeaver.BB4.Part079Tree015
import SchneewolfMath.BusyBeaver.BB4.Part079Tree016
import SchneewolfMath.BusyBeaver.BB4.Part079Tree019
import SchneewolfMath.BusyBeaver.BB4.Part079Tree020
import SchneewolfMath.BusyBeaver.BB4.Part079Tree021
import SchneewolfMath.BusyBeaver.BB4.Part079Tree022
import SchneewolfMath.BusyBeaver.BB4.Part079Tree023
import SchneewolfMath.BusyBeaver.BB4.Part079Tree025
import SchneewolfMath.BusyBeaver.BB4.Part079Tree026
import SchneewolfMath.BusyBeaver.BB4.Part079Tree027
import SchneewolfMath.BusyBeaver.BB4.Part079Tree029
import SchneewolfMath.BusyBeaver.BB4.Part079Tree030
import SchneewolfMath.BusyBeaver.BB4.Part079Tree036
import SchneewolfMath.BusyBeaver.BB4.Part079Tree039
import SchneewolfMath.BusyBeaver.BB4.Part079Tree042
import SchneewolfMath.BusyBeaver.BB4.Part079Tree044
import SchneewolfMath.BusyBeaver.BB4.Part079Tree045
import SchneewolfMath.BusyBeaver.BB4.Part079Tree049
import SchneewolfMath.BusyBeaver.BB4.Part079Tree050
import SchneewolfMath.BusyBeaver.BB4.Part079Tree051
import SchneewolfMath.BusyBeaver.BB4.Part079Tree053
import SchneewolfMath.BusyBeaver.BB4.Part079Tree054
import SchneewolfMath.BusyBeaver.BB4.Part079Tree057
import SchneewolfMath.BusyBeaver.BB4.Part079Tree058
import SchneewolfMath.BusyBeaver.BB4.Part079Tree059
import SchneewolfMath.BusyBeaver.BB4.Part079Tree062
import SchneewolfMath.BusyBeaver.BB4.Part079Tree064
import SchneewolfMath.BusyBeaver.BB4.Part079Tree066
import SchneewolfMath.BusyBeaver.BB4.Part079Tree067
import SchneewolfMath.BusyBeaver.BB4.Part079Tree068
import SchneewolfMath.BusyBeaver.BB4.Part079Tree070
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
noncomputable def p1 : PartialMachine 4 := unpackPartial4 3605102684
noncomputable def d1 : SubtreeDB4 := (.node 3654111896 ⟨3,4,false,p634,b634⟩ (.node 3633691391 ⟨3,4,false,p406,b406⟩ (.node 3621439088 ⟨3,4,false,p292,b292⟩ (.node 3617354987 ⟨3,4,false,p147,b147⟩ (.node 3613270886 ⟨3,4,false,p2,b2⟩ .empty .empty) .empty) (.node 3625523189 ⟨3,4,false,p405,b405⟩ .empty .empty)) (.node 3641859593 ⟨3,4,false,p408,b408⟩ (.node 3637775492 ⟨3,4,false,p407,b407⟩ .empty .empty) (.node 3645943694 ⟨3,4,false,p569,b569⟩ .empty .empty))) (.node 3674532401 ⟨3,4,false,p1054,b1054⟩ (.node 3662280098 ⟨3,4,false,p940,b940⟩ (.node 3658195997 ⟨3,4,false,p795,b795⟩ .empty .empty) (.node 3666364199 ⟨3,4,false,p1053,b1053⟩ .empty .empty)) (.node 3682700603 ⟨3,4,false,p1248,b1248⟩ (.node 3678616502 ⟨3,4,false,p1055,b1055⟩ .empty .empty) (.node 3686784704 ⟨3,4,false,p1425,b1425⟩ .empty .empty))))
theorem b1 : SubtreeBound4 4 4 false p1 :=
  checkPartition4_sound d1 _ _ _ _ (by decide +kernel)
noncomputable def p1587 : PartialMachine 4 := unpackPartial4 7207279766
noncomputable def d1587 : SubtreeDB4 := (.node 8236473218 ⟨3,4,false,p2044,b2044⟩ (.node 7807642613 ⟨3,4,false,p1736,b1736⟩ (.node 7550344250 ⟨3,4,false,p1734,b1734⟩ (.node 7464578129 ⟨3,4,false,p1733,b1733⟩ (.node 7378812008 ⟨3,4,false,p1588,b1588⟩ .empty .empty) .empty) (.node 7636110371 ⟨3,4,false,p1735,b1735⟩ .empty .empty)) (.node 7979174855 ⟨3,4,false,p1962,b1962⟩ (.node 7893408734 ⟨3,4,false,p1881,b1881⟩ .empty .empty) (.node 8064940976 ⟨3,4,false,p2043,b2043⟩ .empty .empty))) (.node 8665303823 ⟨3,4,false,p2368,b2368⟩ (.node 8408005460 ⟨3,4,false,p2366,b2366⟩ (.node 8322239339 ⟨3,4,false,p2205,b2205⟩ .empty .empty) (.node 8493771581 ⟨3,4,false,p2367,b2367⟩ .empty .empty)) (.node 8836836065 ⟨3,4,false,p2786,b2786⟩ (.node 8751069944 ⟨3,4,false,p2577,b2577⟩ .empty .empty) (.node 8922602186 ⟨3,4,false,p2899,b2899⟩ .empty .empty))))
theorem b1587 : SubtreeBound4 4 4 false p1587 :=
  checkPartition4_sound d1587 _ _ _ _ (by decide +kernel)
noncomputable def p2980 : PartialMachine 4 := unpackPartial4 9008368307
noncomputable def d2980 : SubtreeDB4 := (.node 10037561759 ⟨3,4,false,p3357,b3357⟩ (.node 9608731154 ⟨3,4,false,p2985,b2985⟩ (.node 9351432791 ⟨3,4,false,p2983,b2983⟩ (.node 9265666670 ⟨3,4,false,p2982,b2982⟩ (.node 9179900549 ⟨3,4,false,p2981,b2981⟩ .empty .empty) .empty) (.node 9437198912 ⟨3,4,false,p2984,b2984⟩ .empty .empty)) (.node 9780263396 ⟨3,4,false,p3227,b3227⟩ (.node 9694497275 ⟨3,4,false,p3098,b3098⟩ .empty .empty) (.node 9866029517 ⟨3,4,false,p3356,b3356⟩ .empty .empty))) (.node 10466392364 ⟨3,4,false,p3649,b3649⟩ (.node 10209094001 ⟨3,4,false,p3647,b3647⟩ (.node 10123327880 ⟨3,4,false,p3470,b3470⟩ .empty .empty) (.node 10294860122 ⟨3,4,false,p3648,b3648⟩ .empty .empty)) (.node 10637924606 ⟨3,4,false,p3875,b3875⟩ (.node 10552158485 ⟨3,4,false,p3746,b3746⟩ .empty .empty) (.node 10723690727 ⟨3,4,false,p3876,b3876⟩ .empty .empty))))
theorem b2980 : SubtreeBound4 4 4 false p2980 :=
  checkPartition4_sound d2980 _ _ _ _ (by decide +kernel)
noncomputable def p3877 : PartialMachine 4 := unpackPartial4 12610545389
noncomputable def d3877 : SubtreeDB4 := (.node 12610545641 ⟨3,4,false,p4302,b4302⟩ (.node 12610545536 ⟨3,4,false,p4090,b4090⟩ (.node 12610545473 ⟨3,4,false,p3880,b3880⟩ (.node 12610545452 ⟨3,4,false,p3879,b3879⟩ (.node 12610545431 ⟨3,4,false,p3878,b3878⟩ .empty .empty) .empty) (.node 12610545494 ⟨3,4,false,p4025,b4025⟩ .empty .empty)) (.node 12610545578 ⟨3,4,false,p4092,b4092⟩ (.node 12610545557 ⟨3,4,false,p4091,b4091⟩ .empty .empty) (.node 12610545599 ⟨3,4,false,p4237,b4237⟩ .empty .empty))) (.node 12610545746 ⟨3,4,false,p4850,b4850⟩ (.node 12610545683 ⟨3,4,false,p4576,b4576⟩ (.node 12610545662 ⟨3,4,false,p4447,b4447⟩ .empty .empty) (.node 12610545704 ⟨3,4,false,p4721,b4721⟩ .empty .empty)) (.node 12610545788 ⟨3,4,false,p4852,b4852⟩ (.node 12610545767 ⟨3,4,false,p4851,b4851⟩ .empty .empty) (.node 12610545809 ⟨3,4,false,p4853,b4853⟩ .empty .empty))))
theorem b3877 : SubtreeBound4 4 4 false p3877 :=
  checkPartition4_sound d3877 _ _ _ _ (by decide +kernel)
noncomputable def p4950 : PartialMachine 4 := unpackPartial4 14411633930
noncomputable def d4950 : SubtreeDB4 := (.node 14411745062 ⟨3,4,false,p5327,b5327⟩ (.node 14411698757 ⟨3,4,false,p5131,b5131⟩ (.node 14411670974 ⟨3,4,false,p4953,b4953⟩ (.node 14411661713 ⟨3,4,false,p4952,b4952⟩ (.node 14411652452 ⟨3,4,false,p4951,b4951⟩ .empty .empty) .empty) (.node 14411680235 ⟨3,4,false,p5082,b5082⟩ .empty .empty)) (.node 14411717279 ⟨3,4,false,p5133,b5133⟩ (.node 14411708018 ⟨3,4,false,p5132,b5132⟩ .empty .empty) (.node 14411726540 ⟨3,4,false,p5278,b5278⟩ .empty .empty))) (.node 14411791367 ⟨3,4,false,p5699,b5699⟩ (.node 14411763584 ⟨3,4,false,p5457,b5457⟩ (.node 14411754323 ⟨3,4,false,p5328,b5328⟩ .empty .empty) (.node 14411772845 ⟨3,4,false,p5586,b5586⟩ .empty .empty)) (.node 14411809889 ⟨3,4,false,p5701,b5701⟩ (.node 14411800628 ⟨3,4,false,p5700,b5700⟩ .empty .empty) (.node 14411819150 ⟨3,4,false,p5702,b5702⟩ .empty .empty))))
theorem b4950 : SubtreeBound4 4 4 false p4950 :=
  checkPartition4_sound d4950 _ _ _ _ (by decide +kernel)
noncomputable def p5799 : PartialMachine 4 := unpackPartial4 16212722471
noncomputable def d5799 : SubtreeDB4 := (.node 16261731683 ⟨3,4,false,p6080,b6080⟩ (.node 16241311178 ⟨3,4,false,p5932,b5932⟩ (.node 16229058875 ⟨3,4,false,p5802,b5802⟩ (.node 16224974774 ⟨3,4,false,p5801,b5801⟩ (.node 16220890673 ⟨3,4,false,p5800,b5800⟩ .empty .empty) .empty) (.node 16233142976 ⟨3,4,false,p5899,b5899⟩ .empty .empty)) (.node 16249479380 ⟨3,4,false,p5934,b5934⟩ (.node 16245395279 ⟨3,4,false,p5933,b5933⟩ .empty .empty) (.node 16253563481 ⟨3,4,false,p6047,b6047⟩ .empty .empty))) (.node 16282152188 ⟨3,4,false,p6564,b6564⟩ (.node 16269899885 ⟨3,4,false,p6370,b6370⟩ (.node 16265815784 ⟨3,4,false,p6225,b6225⟩ .empty .empty) (.node 16273983986 ⟨3,4,false,p6467,b6467⟩ .empty .empty)) (.node 16290320390 ⟨3,4,false,p6566,b6566⟩ (.node 16286236289 ⟨3,4,false,p6565,b6565⟩ .empty .empty) (.node 16294404491 ⟨3,4,false,p6567,b6567⟩ .empty .empty))))
theorem b5799 : SubtreeBound4 4 4 false p5799 :=
  checkPartition4_sound d5799 _ _ _ _ (by decide +kernel)
noncomputable def p6648 : PartialMachine 4 := unpackPartial4 18013811012
noncomputable def d6648 : SubtreeDB4 := (.node 19043004464 ⟨3,4,false,p6705,b6705⟩ (.node 18614173859 ⟨3,4,false,p6653,b6653⟩ (.node 18356875496 ⟨3,4,false,p6651,b6651⟩ (.node 18271109375 ⟨3,4,false,p6650,b6650⟩ (.node 18185343254 ⟨3,4,false,p6649,b6649⟩ .empty .empty) .empty) (.node 18442641617 ⟨3,4,false,p6652,b6652⟩ .empty .empty)) (.node 18785706101 ⟨3,4,false,p6655,b6655⟩ (.node 18699939980 ⟨3,4,false,p6654,b6654⟩ .empty .empty) (.node 18871472222 ⟨3,4,false,p6704,b6704⟩ .empty .empty))) (.node 19471835069 ⟨3,4,false,p6885,b6885⟩ (.node 19214536706 ⟨3,4,false,p6883,b6883⟩ (.node 19128770585 ⟨3,4,false,p6770,b6770⟩ .empty .empty) (.node 19300302827 ⟨3,4,false,p6884,b6884⟩ .empty .empty)) (.node 19643367311 ⟨3,4,false,p6887,b6887⟩ (.node 19557601190 ⟨3,4,false,p6886,b6886⟩ .empty .empty) (.node 19729133432 ⟨3,4,false,p6888,b6888⟩ .empty .empty))))
theorem b6648 : SubtreeBound4 4 4 false p6648 :=
  checkPartition4_sound d6648 _ _ _ _ (by decide +kernel)
noncomputable def p6889 : PartialMachine 4 := unpackPartial4 21615988094
noncomputable def d6889 : SubtreeDB4 := (.node 21616099226 ⟨3,4,false,p7666,b7666⟩ (.node 21616052921 ⟨3,4,false,p7294,b7294⟩ (.node 21616025138 ⟨3,4,false,p7052,b7052⟩ (.node 21616015877 ⟨3,4,false,p7051,b7051⟩ (.node 21616006616 ⟨3,4,false,p6890,b6890⟩ .empty .empty) .empty) (.node 21616034399 ⟨3,4,false,p7197,b7197⟩ .empty .empty)) (.node 21616071443 ⟨3,4,false,p7440,b7440⟩ (.node 21616062182 ⟨3,4,false,p7439,b7439⟩ .empty .empty) (.node 21616080704 ⟨3,4,false,p7601,b7601⟩ .empty .empty))) (.node 21616145531 ⟨3,4,false,p8118,b8118⟩ (.node 21616117748 ⟨3,4,false,p7844,b7844⟩ (.node 21616108487 ⟨3,4,false,p7667,b7667⟩ .empty .empty) (.node 21616127009 ⟨3,4,false,p7989,b7989⟩ .empty .empty)) (.node 21616164053 ⟨3,4,false,p8344,b8344⟩ (.node 21616154792 ⟨3,4,false,p8231,b8231⟩ .empty .empty) (.node 21616173314 ⟨3,4,false,p8505,b8505⟩ .empty .empty))))
theorem b6889 : SubtreeBound4 4 4 false p6889 :=
  checkPartition4_sound d6889 _ _ _ _ (by decide +kernel)
noncomputable def p8698 : PartialMachine 4 := unpackPartial4 23417076635
noncomputable def d8698 : SubtreeDB4 := (.node 23466085847 ⟨3,4,false,p9651,b9651⟩ (.node 23445665342 ⟨3,4,false,p9135,b9135⟩ (.node 23433413039 ⟨3,4,false,p9021,b9021⟩ (.node 23429328938 ⟨3,4,false,p8892,b8892⟩ (.node 23425244837 ⟨3,4,false,p8699,b8699⟩ .empty .empty) .empty) (.node 23437497140 ⟨3,4,false,p9134,b9134⟩ .empty .empty)) (.node 23453833544 ⟨3,4,false,p9377,b9377⟩ (.node 23449749443 ⟨3,4,false,p9280,b9280⟩ .empty .empty) (.node 23457917645 ⟨3,4,false,p9522,b9522⟩ .empty .empty))) (.node 23486506352 ⟨3,4,false,p10039,b10039⟩ (.node 23474254049 ⟨3,4,false,p9925,b9925⟩ (.node 23470169948 ⟨3,4,false,p9812,b9812⟩ .empty .empty) (.node 23478338150 ⟨3,4,false,p10038,b10038⟩ .empty .empty)) (.node 23494674554 ⟨3,4,false,p10345,b10345⟩ (.node 23490590453 ⟨3,4,false,p10216,b10216⟩ .empty .empty) (.node 23498758655 ⟨3,4,false,p10442,b10442⟩ .empty .empty))))
theorem b8698 : SubtreeBound4 4 4 false p8698 :=
  checkPartition4_sound d8698 _ _ _ _ (by decide +kernel)
noncomputable def p10619 : PartialMachine 4 := unpackPartial4 25218165176
noncomputable def d10619 : SubtreeDB4 := (.node 26247358628 ⟨3,4,false,p11252,b11252⟩ (.node 25818528023 ⟨3,4,false,p10784,b10784⟩ (.node 25561229660 ⟨3,4,false,p10782,b10782⟩ (.node 25475463539 ⟨3,4,false,p10781,b10781⟩ (.node 25389697418 ⟨3,4,false,p10620,b10620⟩ .empty .empty) .empty) (.node 25646995781 ⟨3,4,false,p10783,b10783⟩ .empty .empty)) (.node 25990060265 ⟨3,4,false,p11122,b11122⟩ (.node 25904294144 ⟨3,4,false,p10961,b10961⟩ .empty .empty) (.node 26075826386 ⟨3,4,false,p11251,b11251⟩ .empty .empty))) (.node 26676189233 ⟨3,4,false,p11544,b11544⟩ (.node 26418890870 ⟨3,4,false,p11542,b11542⟩ (.node 26333124749 ⟨3,4,false,p11397,b11397⟩ .empty .empty) (.node 26504656991 ⟨3,4,false,p11543,b11543⟩ .empty .empty)) (.node 26847721475 ⟨3,4,false,p11930,b11930⟩ (.node 26761955354 ⟨3,4,false,p11737,b11737⟩ .empty .empty) (.node 26933487596 ⟨3,4,false,p12075,b12075⟩ .empty .empty))))
theorem b10619 : SubtreeBound4 4 4 false p10619 :=
  checkPartition4_sound d10619 _ _ _ _ (by decide +kernel)
noncomputable def p12204 : PartialMachine 4 := unpackPartial4 27019253717
noncomputable def d12204 : SubtreeDB4 := (.node 28048447169 ⟨3,4,false,p12789,b12789⟩ (.node 27619616564 ⟨3,4,false,p12385,b12385⟩ (.node 27362318201 ⟨3,4,false,p12383,b12383⟩ (.node 27276552080 ⟨3,4,false,p12382,b12382⟩ (.node 27190785959 ⟨3,4,false,p12205,b12205⟩ .empty .empty) .empty) (.node 27448084322 ⟨3,4,false,p12384,b12384⟩ .empty .empty)) (.node 27791148806 ⟨3,4,false,p12659,b12659⟩ (.node 27705382685 ⟨3,4,false,p12530,b12530⟩ .empty .empty) (.node 27876914927 ⟨3,4,false,p12788,b12788⟩ .empty .empty))) (.node 28477277774 ⟨3,4,false,p13065,b13065⟩ (.node 28219979411 ⟨3,4,false,p13063,b13063⟩ (.node 28134213290 ⟨3,4,false,p12902,b12902⟩ .empty .empty) (.node 28305745532 ⟨3,4,false,p13064,b13064⟩ .empty .empty)) (.node 28648810016 ⟨3,4,false,p13387,b13387⟩ (.node 28563043895 ⟨3,4,false,p13226,b13226⟩ .empty .empty) (.node 28734576137 ⟨3,4,false,p13532,b13532⟩ .empty .empty))))
theorem b12204 : SubtreeBound4 4 4 false p12204 :=
  checkPartition4_sound d12204 _ _ _ _ (by decide +kernel)
noncomputable def p13533 : PartialMachine 4 := unpackPartial4 30621430799
noncomputable def d13533 : SubtreeDB4 := (.node 30621431051 ⟨3,4,false,p14118,b14118⟩ (.node 30621430946 ⟨3,4,false,p13842,b13842⟩ (.node 30621430883 ⟨3,4,false,p13680,b13680⟩ (.node 30621430862 ⟨3,4,false,p13535,b13535⟩ (.node 30621430841 ⟨3,4,false,p13534,b13534⟩ .empty .empty) .empty) (.node 30621430904 ⟨3,4,false,p13841,b13841⟩ .empty .empty)) (.node 30621430988 ⟨3,4,false,p13844,b13844⟩ (.node 30621430967 ⟨3,4,false,p13843,b13843⟩ .empty .empty) (.node 30621431009 ⟨3,4,false,p14053,b14053⟩ .empty .empty))) (.node 30621431156 ⟨3,4,false,p14618,b14618⟩ (.node 30621431093 ⟨3,4,false,p14424,b14424⟩ (.node 30621431072 ⟨3,4,false,p14263,b14263⟩ .empty .empty) (.node 30621431114 ⟨3,4,false,p14617,b14617⟩ .empty .empty)) (.node 30621431198 ⟨3,4,false,p14620,b14620⟩ (.node 30621431177 ⟨3,4,false,p14619,b14619⟩ .empty .empty) (.node 30621431219 ⟨3,4,false,p14621,b14621⟩ .empty .empty))))
theorem b13533 : SubtreeBound4 4 4 false p13533 :=
  checkPartition4_sound d13533 _ _ _ _ (by decide +kernel)
noncomputable def p14718 : PartialMachine 4 := unpackPartial4 32422519340
noncomputable def d14718 : SubtreeDB4 := (.node 32422630472 ⟨3,4,false,p15287,b15287⟩ (.node 32422584167 ⟨3,4,false,p15027,b15027⟩ (.node 32422556384 ⟨3,4,false,p14865,b14865⟩ (.node 32422547123 ⟨3,4,false,p14864,b14864⟩ (.node 32422537862 ⟨3,4,false,p14719,b14719⟩ .empty .empty) .empty) (.node 32422565645 ⟨3,4,false,p15026,b15026⟩ .empty .empty)) (.node 32422602689 ⟨3,4,false,p15029,b15029⟩ (.node 32422593428 ⟨3,4,false,p15028,b15028⟩ .empty .empty) (.node 32422611950 ⟨3,4,false,p15238,b15238⟩ .empty .empty))) (.node 32422676777 ⟨3,4,false,p15755,b15755⟩ (.node 32422648994 ⟨3,4,false,p15561,b15561⟩ (.node 32422639733 ⟨3,4,false,p15432,b15432⟩ .empty .empty) (.node 32422658255 ⟨3,4,false,p15754,b15754⟩ .empty .empty)) (.node 32422695299 ⟨3,4,false,p15757,b15757⟩ (.node 32422686038 ⟨3,4,false,p15756,b15756⟩ .empty .empty) (.node 32422704560 ⟨3,4,false,p15758,b15758⟩ .empty .empty))))
theorem b14718 : SubtreeBound4 4 4 false p14718 :=
  checkPartition4_sound d14718 _ _ _ _ (by decide +kernel)
noncomputable def p15855 : PartialMachine 4 := unpackPartial4 34223607881
noncomputable def d15855 : SubtreeDB4 := (.node 34272617093 ⟨3,4,false,p16408,b16408⟩ (.node 34252196588 ⟨3,4,false,p16228,b16228⟩ (.node 34239944285 ⟨3,4,false,p16130,b16130⟩ (.node 34235860184 ⟨3,4,false,p16001,b16001⟩ (.node 34231776083 ⟨3,4,false,p15856,b15856⟩ .empty .empty) .empty) (.node 34244028386 ⟨3,4,false,p16227,b16227⟩ .empty .empty)) (.node 34260364790 ⟨3,4,false,p16230,b16230⟩ (.node 34256280689 ⟨3,4,false,p16229,b16229⟩ .empty .empty) (.node 34264448891 ⟨3,4,false,p16375,b16375⟩ .empty .empty))) (.node 34293037598 ⟨3,4,false,p16764,b16764⟩ (.node 34280785295 ⟨3,4,false,p16666,b16666⟩ (.node 34276701194 ⟨3,4,false,p16553,b16553⟩ .empty .empty) (.node 34284869396 ⟨3,4,false,p16763,b16763⟩ .empty .empty)) (.node 34301205800 ⟨3,4,false,p16766,b16766⟩ (.node 34297121699 ⟨3,4,false,p16765,b16765⟩ .empty .empty) (.node 34305289901 ⟨3,4,false,p16767,b16767⟩ .empty .empty))))
theorem b15855 : SubtreeBound4 4 4 false p15855 :=
  checkPartition4_sound d15855 _ _ _ _ (by decide +kernel)
noncomputable def p16848 : PartialMachine 4 := unpackPartial4 36024696422
noncomputable def d16848 : SubtreeDB4 := (.node 37053889874 ⟨3,4,false,p17193,b17193⟩ (.node 36625059269 ⟨3,4,false,p17141,b17141⟩ (.node 36367760906 ⟨3,4,false,p17059,b17059⟩ (.node 36281994785 ⟨3,4,false,p16962,b16962⟩ (.node 36196228664 ⟨3,4,false,p16849,b16849⟩ .empty .empty) .empty) (.node 36453527027 ⟨3,4,false,p17140,b17140⟩ .empty .empty)) (.node 36796591511 ⟨3,4,false,p17143,b17143⟩ (.node 36710825390 ⟨3,4,false,p17142,b17142⟩ .empty .empty) (.node 36882357632 ⟨3,4,false,p17192,b17192⟩ .empty .empty))) (.node 37482720479 ⟨3,4,false,p17693,b17693⟩ (.node 37225422116 ⟨3,4,false,p17547,b17547⟩ (.node 37139655995 ⟨3,4,false,p17370,b17370⟩ .empty .empty) (.node 37311188237 ⟨3,4,false,p17692,b17692⟩ .empty .empty)) (.node 37654252721 ⟨3,4,false,p17695,b17695⟩ (.node 37568486600 ⟨3,4,false,p17694,b17694⟩ .empty .empty) (.node 37740018842 ⟨3,4,false,p17696,b17696⟩ .empty .empty))))
theorem b16848 : SubtreeBound4 4 4 false p16848 :=
  checkPartition4_sound d16848 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part079
