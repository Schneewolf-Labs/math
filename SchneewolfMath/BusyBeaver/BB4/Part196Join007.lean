import SchneewolfMath.BusyBeaver.BB4.Part196Join000
import SchneewolfMath.BusyBeaver.BB4.Part196Join001
import SchneewolfMath.BusyBeaver.BB4.Part196Join002
import SchneewolfMath.BusyBeaver.BB4.Part196Join003
import SchneewolfMath.BusyBeaver.BB4.Part196Join004
import SchneewolfMath.BusyBeaver.BB4.Part196Join005
import SchneewolfMath.BusyBeaver.BB4.Part196Join006
import SchneewolfMath.BusyBeaver.BB4.Part196Tree000
import SchneewolfMath.BusyBeaver.BB4.Part196Tree009
import SchneewolfMath.BusyBeaver.BB4.Part196Tree010
import SchneewolfMath.BusyBeaver.BB4.Part196Tree014
import SchneewolfMath.BusyBeaver.BB4.Part196Tree015
import SchneewolfMath.BusyBeaver.BB4.Part196Tree021
import SchneewolfMath.BusyBeaver.BB4.Part196Tree022
import SchneewolfMath.BusyBeaver.BB4.Part196Tree024
import SchneewolfMath.BusyBeaver.BB4.Part196Tree026
import SchneewolfMath.BusyBeaver.BB4.Part196Tree027
import SchneewolfMath.BusyBeaver.BB4.Part196Tree031
import SchneewolfMath.BusyBeaver.BB4.Part196Tree032
import SchneewolfMath.BusyBeaver.BB4.Part196Tree036
import SchneewolfMath.BusyBeaver.BB4.Part196Tree037
import SchneewolfMath.BusyBeaver.BB4.Part196Tree040
import SchneewolfMath.BusyBeaver.BB4.Part196Tree041
import SchneewolfMath.BusyBeaver.BB4.Part196Tree042
import SchneewolfMath.BusyBeaver.BB4.Part196Tree045
import SchneewolfMath.BusyBeaver.BB4.Part196Tree050
import SchneewolfMath.BusyBeaver.BB4.Part196Tree051
import SchneewolfMath.BusyBeaver.BB4.Part196Tree061
import SchneewolfMath.BusyBeaver.BB4.Part196Tree062
import SchneewolfMath.BusyBeaver.BB4.Part196Tree070
import SchneewolfMath.BusyBeaver.BB4.Part196Tree071
import SchneewolfMath.BusyBeaver.BB4.Part196Tree072
import SchneewolfMath.BusyBeaver.BB4.Part196Tree074
import SchneewolfMath.BusyBeaver.BB4.Part196Tree076
import SchneewolfMath.BusyBeaver.BB4.Part196Tree077
import SchneewolfMath.BusyBeaver.BB4.Part196Tree080
import SchneewolfMath.BusyBeaver.BB4.Part196Tree081
import SchneewolfMath.BusyBeaver.BB4.Part196Tree084
import SchneewolfMath.BusyBeaver.BB4.Part196Tree086
import SchneewolfMath.BusyBeaver.BB4.Part196Tree089
import SchneewolfMath.BusyBeaver.BB4.Part196Tree090
import SchneewolfMath.BusyBeaver.BB4.Part196Tree092
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def p1 : PartialMachine 4 := unpackPartial4 3605102694
noncomputable def d1 : SubtreeDB4 := (.node 3605102946 ⟨3,4,false,p1178,b1178⟩ (.node 3605102841 ⟨3,4,false,p534,b534⟩ (.node 3605102778 ⟨3,4,false,p228,b228⟩ (.node 3605102757 ⟨3,4,false,p3,b3⟩ (.node 3605102736 ⟨3,4,false,p2,b2⟩ .empty .empty) .empty) (.node 3605102799 ⟨3,4,false,p389,b389⟩ .empty .empty)) (.node 3605102883 ⟨3,4,false,p840,b840⟩ (.node 3605102862 ⟨3,4,false,p695,b695⟩ .empty .empty) (.node 3605102904 ⟨3,4,false,p1033,b1033⟩ .empty .empty))) (.node 3605103051 ⟨3,4,false,p1870,b1870⟩ (.node 3605102988 ⟨3,4,false,p1532,b1532⟩ (.node 3605102967 ⟨3,4,false,p1355,b1355⟩ .empty .empty) (.node 3605103009 ⟨3,4,false,p1709,b1709⟩ .empty .empty)) (.node 3605103093 ⟨3,4,false,p2160,b2160⟩ (.node 3605103072 ⟨3,4,false,p2015,b2015⟩ .empty .empty) (.node 3605103114 ⟨3,4,false,p2289,b2289⟩ .empty .empty))))
theorem b1 : SubtreeBound4 4 4 false p1 :=
  checkPartition4_sound d1 _ _ _ _ (by decide +kernel)
noncomputable def p2450 : PartialMachine 4 := unpackPartial4 5406191235
noncomputable def d2450 : SubtreeDB4 := (.node 5406302367 ⟨3,4,false,p3083,b3083⟩ (.node 5406256062 ⟨3,4,false,p2679,b2679⟩ (.node 5406228279 ⟨3,4,false,p2453,b2453⟩ (.node 5406219018 ⟨3,4,false,p2452,b2452⟩ (.node 5406209757 ⟨3,4,false,p2451,b2451⟩ .empty .empty) .empty) (.node 5406237540 ⟨3,4,false,p2598,b2598⟩ .empty .empty)) (.node 5406274584 ⟨3,4,false,p2809,b2809⟩ (.node 5406265323 ⟨3,4,false,p2680,b2680⟩ .empty .empty) (.node 5406283845 ⟨3,4,false,p2970,b2970⟩ .empty .empty))) (.node 5406348672 ⟨3,4,false,p3647,b3647⟩ (.node 5406320889 ⟨3,4,false,p3389,b3389⟩ (.node 5406311628 ⟨3,4,false,p3228,b3228⟩ .empty .empty) (.node 5406330150 ⟨3,4,false,p3534,b3534⟩ .empty .empty)) (.node 5406367194 ⟨3,4,false,p3777,b3777⟩ (.node 5406357933 ⟨3,4,false,p3648,b3648⟩ .empty .empty) (.node 5406376455 ⟨3,4,false,p3778,b3778⟩ .empty .empty))))
theorem b2450 : SubtreeBound4 4 4 false p2450 :=
  checkPartition4_sound d2450 _ _ _ _ (by decide +kernel)
noncomputable def p3923 : PartialMachine 4 := unpackPartial4 7207279776
noncomputable def d3923 : SubtreeDB4 := (.node 7256288988 ⟨3,4,false,p4748,b4748⟩ (.node 7235868483 ⟨3,4,false,p4232,b4232⟩ (.node 7223616180 ⟨3,4,false,p4070,b4070⟩ (.node 7219532079 ⟨3,4,false,p3925,b3925⟩ (.node 7215447978 ⟨3,4,false,p3924,b3924⟩ .empty .empty) .empty) (.node 7227700281 ⟨3,4,false,p4167,b4167⟩ .empty .empty)) (.node 7244036685 ⟨3,4,false,p4538,b4538⟩ (.node 7239952584 ⟨3,4,false,p4425,b4425⟩ .empty .empty) (.node 7248120786 ⟨3,4,false,p4651,b4651⟩ .empty .empty))) (.node 7276709493 ⟨3,4,false,p5344,b5344⟩ (.node 7264457190 ⟨3,4,false,p5150,b5150⟩ (.node 7260373089 ⟨3,4,false,p4957,b4957⟩ .empty .empty) (.node 7268541291 ⟨3,4,false,p5247,b5247⟩ .empty .empty)) (.node 7284877695 ⟨3,4,false,p5490,b5490⟩ (.node 7280793594 ⟨3,4,false,p5489,b5489⟩ .empty .empty) (.node 7288961796 ⟨3,4,false,p5587,b5587⟩ .empty .empty))))
theorem b3923 : SubtreeBound4 4 4 false p3923 :=
  checkPartition4_sound d3923 _ _ _ _ (by decide +kernel)
noncomputable def p5732 : PartialMachine 4 := unpackPartial4 9008368317
noncomputable def d5732 : SubtreeDB4 := (.node 10037561769 ⟨3,4,false,p6173,b6173⟩ (.node 9608731164 ⟨3,4,false,p5737,b5737⟩ (.node 9351432801 ⟨3,4,false,p5735,b5735⟩ (.node 9265666680 ⟨3,4,false,p5734,b5734⟩ (.node 9179900559 ⟨3,4,false,p5733,b5733⟩ .empty .empty) .empty) (.node 9437198922 ⟨3,4,false,p5736,b5736⟩ .empty .empty)) (.node 9780263406 ⟨3,4,false,p6075,b6075⟩ (.node 9694497285 ⟨3,4,false,p5882,b5882⟩ .empty .empty) (.node 9866029527 ⟨3,4,false,p6172,b6172⟩ .empty .empty))) (.node 10466392374 ⟨3,4,false,p6529,b6529⟩ (.node 10209094011 ⟨3,4,false,p6527,b6527⟩ (.node 10123327890 ⟨3,4,false,p6366,b6366⟩ .empty .empty) (.node 10294860132 ⟨3,4,false,p6528,b6528⟩ .empty .empty)) (.node 10637924616 ⟨3,4,false,p6675,b6675⟩ (.node 10552158495 ⟨3,4,false,p6674,b6674⟩ .empty .empty) (.node 10723690737 ⟨3,4,false,p6676,b6676⟩ .empty .empty))))
theorem b5732 : SubtreeBound4 4 4 false p5732 :=
  checkPartition4_sound d5732 _ _ _ _ (by decide +kernel)
noncomputable def p6677 : PartialMachine 4 := unpackPartial4 12610545399
noncomputable def d6677 : SubtreeDB4 := (.node 12610545651 ⟨3,4,false,p7230,b7230⟩ (.node 12610545546 ⟨3,4,false,p6938,b6938⟩ (.node 12610545483 ⟨3,4,false,p6680,b6680⟩ (.node 12610545462 ⟨3,4,false,p6679,b6679⟩ (.node 12610545441 ⟨3,4,false,p6678,b6678⟩ .empty .empty) .empty) (.node 12610545504 ⟨3,4,false,p6825,b6825⟩ .empty .empty)) (.node 12610545588 ⟨3,4,false,p6940,b6940⟩ (.node 12610545567 ⟨3,4,false,p6939,b6939⟩ .empty .empty) (.node 12610545609 ⟨3,4,false,p7133,b7133⟩ .empty .empty))) (.node 12610545756 ⟨3,4,false,p7842,b7842⟩ (.node 12610545693 ⟨3,4,false,p7504,b7504⟩ (.node 12610545672 ⟨3,4,false,p7343,b7343⟩ .empty .empty) (.node 12610545714 ⟨3,4,false,p7649,b7649⟩ .empty .empty)) (.node 12610545798 ⟨3,4,false,p7844,b7844⟩ (.node 12610545777 ⟨3,4,false,p7843,b7843⟩ .empty .empty) (.node 12610545819 ⟨3,4,false,p7845,b7845⟩ .empty .empty))))
theorem b6677 : SubtreeBound4 4 4 false p6677 :=
  checkPartition4_sound d6677 _ _ _ _ (by decide +kernel)
noncomputable def p7942 : PartialMachine 4 := unpackPartial4 14411633940
noncomputable def d7942 : SubtreeDB4 := (.node 14411745072 ⟨3,4,false,p8479,b8479⟩ (.node 14411698767 ⟨3,4,false,p8203,b8203⟩ (.node 14411670984 ⟨3,4,false,p7945,b7945⟩ (.node 14411661723 ⟨3,4,false,p7944,b7944⟩ (.node 14411652462 ⟨3,4,false,p7943,b7943⟩ .empty .empty) .empty) (.node 14411680245 ⟨3,4,false,p8090,b8090⟩ .empty .empty)) (.node 14411717289 ⟨3,4,false,p8205,b8205⟩ (.node 14411708028 ⟨3,4,false,p8204,b8204⟩ .empty .empty) (.node 14411726550 ⟨3,4,false,p8398,b8398⟩ .empty .empty))) (.node 14411791377 ⟨3,4,false,p9059,b9059⟩ (.node 14411763594 ⟨3,4,false,p8737,b8737⟩ (.node 14411754333 ⟨3,4,false,p8608,b8608⟩ .empty .empty) (.node 14411772855 ⟨3,4,false,p8882,b8882⟩ .empty .empty)) (.node 14411809899 ⟨3,4,false,p9061,b9061⟩ (.node 14411800638 ⟨3,4,false,p9060,b9060⟩ .empty .empty) (.node 14411819160 ⟨3,4,false,p9062,b9062⟩ .empty .empty))))
theorem b7942 : SubtreeBound4 4 4 false p7942 :=
  checkPartition4_sound d7942 _ _ _ _ (by decide +kernel)
noncomputable def p9159 : PartialMachine 4 := unpackPartial4 16212722481
noncomputable def d9159 : SubtreeDB4 := (.node 16261731693 ⟨3,4,false,p9488,b9488⟩ (.node 16241311188 ⟨3,4,false,p9340,b9340⟩ (.node 16229058885 ⟨3,4,false,p9162,b9162⟩ (.node 16224974784 ⟨3,4,false,p9161,b9161⟩ (.node 16220890683 ⟨3,4,false,p9160,b9160⟩ .empty .empty) .empty) (.node 16233142986 ⟨3,4,false,p9259,b9259⟩ .empty .empty)) (.node 16249479390 ⟨3,4,false,p9342,b9342⟩ (.node 16245395289 ⟨3,4,false,p9341,b9341⟩ .empty .empty) (.node 16253563491 ⟨3,4,false,p9455,b9455⟩ .empty .empty))) (.node 16282152198 ⟨3,4,false,p10068,b10068⟩ (.node 16269899895 ⟨3,4,false,p9826,b9826⟩ (.node 16265815794 ⟨3,4,false,p9649,b9649⟩ .empty .empty) (.node 16273983996 ⟨3,4,false,p9923,b9923⟩ .empty .empty)) (.node 16290320400 ⟨3,4,false,p10070,b10070⟩ (.node 16286236299 ⟨3,4,false,p10069,b10069⟩ .empty .empty) (.node 16294404501 ⟨3,4,false,p10071,b10071⟩ .empty .empty))))
theorem b9159 : SubtreeBound4 4 4 false p9159 :=
  checkPartition4_sound d9159 _ _ _ _ (by decide +kernel)
noncomputable def p10152 : PartialMachine 4 := unpackPartial4 18013811022
noncomputable def d10152 : SubtreeDB4 := (.node 19043004474 ⟨3,4,false,p10289,b10289⟩ (.node 18614173869 ⟨3,4,false,p10237,b10237⟩ (.node 18356875506 ⟨3,4,false,p10155,b10155⟩ (.node 18271109385 ⟨3,4,false,p10154,b10154⟩ (.node 18185343264 ⟨3,4,false,p10153,b10153⟩ .empty .empty) .empty) (.node 18442641627 ⟨3,4,false,p10236,b10236⟩ .empty .empty)) (.node 18785706111 ⟨3,4,false,p10239,b10239⟩ (.node 18699939990 ⟨3,4,false,p10238,b10238⟩ .empty .empty) (.node 18871472232 ⟨3,4,false,p10288,b10288⟩ .empty .empty))) (.node 19471835079 ⟨3,4,false,p10661,b10661⟩ (.node 19214536716 ⟨3,4,false,p10531,b10531⟩ (.node 19128770595 ⟨3,4,false,p10418,b10418⟩ .empty .empty) (.node 19300302837 ⟨3,4,false,p10660,b10660⟩ .empty .empty)) (.node 19643367321 ⟨3,4,false,p10663,b10663⟩ (.node 19557601200 ⟨3,4,false,p10662,b10662⟩ .empty .empty) (.node 19729133442 ⟨3,4,false,p10664,b10664⟩ .empty .empty))))
theorem b10152 : SubtreeBound4 4 4 false p10152 :=
  checkPartition4_sound d10152 _ _ _ _ (by decide +kernel)
noncomputable def p10665 : PartialMachine 4 := unpackPartial4 21615988104
noncomputable def d10665 : SubtreeDB4 := (.node 21615988356 ⟨3,4,false,p11938,b11938⟩ (.node 21615988251 ⟨3,4,false,p11326,b11326⟩ (.node 21615988188 ⟨3,4,false,p10956,b10956⟩ (.node 21615988167 ⟨3,4,false,p10811,b10811⟩ (.node 21615988146 ⟨3,4,false,p10666,b10666⟩ .empty .empty) .empty) (.node 21615988209 ⟨3,4,false,p11133,b11133⟩ .empty .empty)) (.node 21615988293 ⟨3,4,false,p11504,b11504⟩ (.node 21615988272 ⟨3,4,false,p11327,b11327⟩ .empty .empty) (.node 21615988314 ⟨3,4,false,p11761,b11761⟩ .empty .empty))) (.node 21615988461 ⟨3,4,false,p12630,b12630⟩ (.node 21615988398 ⟨3,4,false,p12276,b12276⟩ (.node 21615988377 ⟨3,4,false,p12051,b12051⟩ .empty .empty) (.node 21615988419 ⟨3,4,false,p12453,b12453⟩ .empty .empty)) (.node 21615988503 ⟨3,4,false,p12776,b12776⟩ (.node 21615988482 ⟨3,4,false,p12631,b12631⟩ .empty .empty) (.node 21615988524 ⟨3,4,false,p13001,b13001⟩ .empty .empty))))
theorem b10665 : SubtreeBound4 4 4 false p10665 :=
  checkPartition4_sound d10665 _ _ _ _ (by decide +kernel)
noncomputable def p13002 : PartialMachine 4 := unpackPartial4 23417076645
noncomputable def d13002 : SubtreeDB4 := (.node 23417187777 ⟨3,4,false,p14531,b14531⟩ (.node 23417141472 ⟨3,4,false,p13743,b13743⟩ (.node 23417113689 ⟨3,4,false,p13389,b13389⟩ (.node 23417104428 ⟨3,4,false,p13244,b13244⟩ (.node 23417095167 ⟨3,4,false,p13003,b13003⟩ .empty .empty) .empty) (.node 23417122950 ⟨3,4,false,p13566,b13566⟩ .empty .empty)) (.node 23417159994 ⟨3,4,false,p14081,b14081⟩ (.node 23417150733 ⟨3,4,false,p13936,b13936⟩ .empty .empty) (.node 23417169255 ⟨3,4,false,p14322,b14322⟩ .empty .empty))) (.node 23417234082 ⟨3,4,false,p15207,b15207⟩ (.node 23417206299 ⟨3,4,false,p14853,b14853⟩ (.node 23417197038 ⟨3,4,false,p14708,b14708⟩ .empty .empty) (.node 23417215560 ⟨3,4,false,p15030,b15030⟩ .empty .empty)) (.node 23417252604 ⟨3,4,false,p15353,b15353⟩ (.node 23417243343 ⟨3,4,false,p15352,b15352⟩ .empty .empty) (.node 23417261865 ⟨3,4,false,p15514,b15514⟩ .empty .empty))))
theorem b13002 : SubtreeBound4 4 4 false p13002 :=
  checkPartition4_sound d13002 _ _ _ _ (by decide +kernel)
noncomputable def p15515 : PartialMachine 4 := unpackPartial4 25218165186
noncomputable def d15515 : SubtreeDB4 := (.node 25267174398 ⟨3,4,false,p16644,b16644⟩ (.node 25246753893 ⟨3,4,false,p16032,b16032⟩ (.node 25234501590 ⟨3,4,false,p15854,b15854⟩ (.node 25230417489 ⟨3,4,false,p15709,b15709⟩ (.node 25226333388 ⟨3,4,false,p15516,b15516⟩ .empty .empty) .empty) (.node 25238585691 ⟨3,4,false,p15951,b15951⟩ .empty .empty)) (.node 25254922095 ⟨3,4,false,p16434,b16434⟩ (.node 25250837994 ⟨3,4,false,p16209,b16209⟩ .empty .empty) (.node 25259006196 ⟨3,4,false,p16547,b16547⟩ .empty .empty))) (.node 25287594903 ⟨3,4,false,p17272,b17272⟩ (.node 25275342600 ⟨3,4,false,p17078,b17078⟩ (.node 25271258499 ⟨3,4,false,p16885,b16885⟩ .empty .empty) (.node 25279426701 ⟨3,4,false,p17175,b17175⟩ .empty .empty)) (.node 25295763105 ⟨3,4,false,p17626,b17626⟩ (.node 25291679004 ⟨3,4,false,p17449,b17449⟩ .empty .empty) (.node 25299847206 ⟨3,4,false,p17627,b17627⟩ .empty .empty))))
theorem b15515 : SubtreeBound4 4 4 false p15515 :=
  checkPartition4_sound d15515 _ _ _ _ (by decide +kernel)
noncomputable def p17628 : PartialMachine 4 := unpackPartial4 27019253727
noncomputable def d17628 : SubtreeDB4 := (.node 28048447179 ⟨3,4,false,p18229,b18229⟩ (.node 27619616574 ⟨3,4,false,p17809,b17809⟩ (.node 27362318211 ⟨3,4,false,p17807,b17807⟩ (.node 27276552090 ⟨3,4,false,p17806,b17806⟩ (.node 27190785969 ⟨3,4,false,p17629,b17629⟩ .empty .empty) .empty) (.node 27448084332 ⟨3,4,false,p17808,b17808⟩ .empty .empty)) (.node 27791148816 ⟨3,4,false,p18099,b18099⟩ (.node 27705382695 ⟨3,4,false,p17954,b17954⟩ .empty .empty) (.node 27876914937 ⟨3,4,false,p18228,b18228⟩ .empty .empty))) (.node 28477277784 ⟨3,4,false,p18569,b18569⟩ (.node 28219979421 ⟨3,4,false,p18567,b18567⟩ (.node 28134213300 ⟨3,4,false,p18406,b18406⟩ .empty .empty) (.node 28305745542 ⟨3,4,false,p18568,b18568⟩ .empty .empty)) (.node 28648810026 ⟨3,4,false,p18891,b18891⟩ (.node 28563043905 ⟨3,4,false,p18730,b18730⟩ .empty .empty) (.node 28734576147 ⟨3,4,false,p19036,b19036⟩ .empty .empty))))
theorem b17628 : SubtreeBound4 4 4 false p17628 :=
  checkPartition4_sound d17628 _ _ _ _ (by decide +kernel)
noncomputable def p19037 : PartialMachine 4 := unpackPartial4 30621430809
noncomputable def d19037 : SubtreeDB4 := (.node 30621431061 ⟨3,4,false,p19622,b19622⟩ (.node 30621430956 ⟨3,4,false,p19346,b19346⟩ (.node 30621430893 ⟨3,4,false,p19168,b19168⟩ (.node 30621430872 ⟨3,4,false,p19039,b19039⟩ (.node 30621430851 ⟨3,4,false,p19038,b19038⟩ .empty .empty) .empty) (.node 30621430914 ⟨3,4,false,p19345,b19345⟩ .empty .empty)) (.node 30621430998 ⟨3,4,false,p19348,b19348⟩ (.node 30621430977 ⟨3,4,false,p19347,b19347⟩ .empty .empty) (.node 30621431019 ⟨3,4,false,p19557,b19557⟩ .empty .empty))) (.node 30621431166 ⟨3,4,false,p20090,b20090⟩ (.node 30621431103 ⟨3,4,false,p19880,b19880⟩ (.node 30621431082 ⟨3,4,false,p19719,b19719⟩ .empty .empty) (.node 30621431124 ⟨3,4,false,p20089,b20089⟩ .empty .empty)) (.node 30621431208 ⟨3,4,false,p20092,b20092⟩ (.node 30621431187 ⟨3,4,false,p20091,b20091⟩ .empty .empty) (.node 30621431229 ⟨3,4,false,p20093,b20093⟩ .empty .empty))))
theorem b19037 : SubtreeBound4 4 4 false p19037 :=
  checkPartition4_sound d19037 _ _ _ _ (by decide +kernel)
noncomputable def p20190 : PartialMachine 4 := unpackPartial4 32422519350
noncomputable def d20190 : SubtreeDB4 := (.node 32422630482 ⟨3,4,false,p20759,b20759⟩ (.node 32422584177 ⟨3,4,false,p20499,b20499⟩ (.node 32422556394 ⟨3,4,false,p20321,b20321⟩ (.node 32422547133 ⟨3,4,false,p20320,b20320⟩ (.node 32422537872 ⟨3,4,false,p20191,b20191⟩ .empty .empty) .empty) (.node 32422565655 ⟨3,4,false,p20498,b20498⟩ .empty .empty)) (.node 32422602699 ⟨3,4,false,p20501,b20501⟩ (.node 32422593438 ⟨3,4,false,p20500,b20500⟩ .empty .empty) (.node 32422611960 ⟨3,4,false,p20710,b20710⟩ .empty .empty))) (.node 32422676787 ⟨3,4,false,p21211,b21211⟩ (.node 32422649004 ⟨3,4,false,p21017,b21017⟩ (.node 32422639743 ⟨3,4,false,p20888,b20888⟩ .empty .empty) (.node 32422658265 ⟨3,4,false,p21210,b21210⟩ .empty .empty)) (.node 32422695309 ⟨3,4,false,p21213,b21213⟩ (.node 32422686048 ⟨3,4,false,p21212,b21212⟩ .empty .empty) (.node 32422704570 ⟨3,4,false,p21214,b21214⟩ .empty .empty))))
theorem b20190 : SubtreeBound4 4 4 false p20190 :=
  checkPartition4_sound d20190 _ _ _ _ (by decide +kernel)
noncomputable def p21311 : PartialMachine 4 := unpackPartial4 34223607891
noncomputable def d21311 : SubtreeDB4 := (.node 34272617103 ⟨3,4,false,p21896,b21896⟩ (.node 34252196598 ⟨3,4,false,p21716,b21716⟩ (.node 34239944295 ⟨3,4,false,p21618,b21618⟩ (.node 34235860194 ⟨3,4,false,p21457,b21457⟩ (.node 34231776093 ⟨3,4,false,p21312,b21312⟩ .empty .empty) .empty) (.node 34244028396 ⟨3,4,false,p21715,b21715⟩ .empty .empty)) (.node 34260364800 ⟨3,4,false,p21718,b21718⟩ (.node 34256280699 ⟨3,4,false,p21717,b21717⟩ .empty .empty) (.node 34264448901 ⟨3,4,false,p21863,b21863⟩ .empty .empty))) (.node 34293037608 ⟨3,4,false,p22316,b22316⟩ (.node 34280785305 ⟨3,4,false,p22218,b22218⟩ (.node 34276701204 ⟨3,4,false,p22073,b22073⟩ .empty .empty) (.node 34284869406 ⟨3,4,false,p22315,b22315⟩ .empty .empty)) (.node 34301205810 ⟨3,4,false,p22318,b22318⟩ (.node 34297121709 ⟨3,4,false,p22317,b22317⟩ .empty .empty) (.node 34305289911 ⟨3,4,false,p22319,b22319⟩ .empty .empty))))
theorem b21311 : SubtreeBound4 4 4 false p21311 :=
  checkPartition4_sound d21311 _ _ _ _ (by decide +kernel)
noncomputable def p22400 : PartialMachine 4 := unpackPartial4 36024696432
noncomputable def d22400 : SubtreeDB4 := (.node 37053889884 ⟨3,4,false,p22745,b22745⟩ (.node 36625059279 ⟨3,4,false,p22693,b22693⟩ (.node 36367760916 ⟨3,4,false,p22611,b22611⟩ (.node 36281994795 ⟨3,4,false,p22514,b22514⟩ (.node 36196228674 ⟨3,4,false,p22401,b22401⟩ .empty .empty) .empty) (.node 36453527037 ⟨3,4,false,p22692,b22692⟩ .empty .empty)) (.node 36796591521 ⟨3,4,false,p22695,b22695⟩ (.node 36710825400 ⟨3,4,false,p22694,b22694⟩ .empty .empty) (.node 36882357642 ⟨3,4,false,p22744,b22744⟩ .empty .empty))) (.node 37482720489 ⟨3,4,false,p23245,b23245⟩ (.node 37225422126 ⟨3,4,false,p23099,b23099⟩ (.node 37139656005 ⟨3,4,false,p22922,b22922⟩ .empty .empty) (.node 37311188247 ⟨3,4,false,p23244,b23244⟩ .empty .empty)) (.node 37654252731 ⟨3,4,false,p23247,b23247⟩ (.node 37568486610 ⟨3,4,false,p23246,b23246⟩ .empty .empty) (.node 37740018852 ⟨3,4,false,p23248,b23248⟩ .empty .empty))))
theorem b22400 : SubtreeBound4 4 4 false p22400 :=
  checkPartition4_sound d22400 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part196
