import SchneewolfMath.BusyBeaver.BB4.Part011Join000
import SchneewolfMath.BusyBeaver.BB4.Part011Join001
import SchneewolfMath.BusyBeaver.BB4.Part011Tree000
import SchneewolfMath.BusyBeaver.BB4.Part011Tree002
import SchneewolfMath.BusyBeaver.BB4.Part011Tree003
import SchneewolfMath.BusyBeaver.BB4.Part011Tree006
import SchneewolfMath.BusyBeaver.BB4.Part011Tree007
import SchneewolfMath.BusyBeaver.BB4.Part011Tree008
import SchneewolfMath.BusyBeaver.BB4.Part011Tree012
import SchneewolfMath.BusyBeaver.BB4.Part011Tree013
import SchneewolfMath.BusyBeaver.BB4.Part011Tree015
import SchneewolfMath.BusyBeaver.BB4.Part011Tree017
import SchneewolfMath.BusyBeaver.BB4.Part011Tree019
import SchneewolfMath.BusyBeaver.BB4.Part011Tree020
import SchneewolfMath.BusyBeaver.BB4.Part011Tree021
import SchneewolfMath.BusyBeaver.BB4.Part011Tree023
import SchneewolfMath.BusyBeaver.BB4.Part011Tree024
import SchneewolfMath.BusyBeaver.BB4.Part011Tree025
import SchneewolfMath.BusyBeaver.BB4.Part011Tree028
import SchneewolfMath.BusyBeaver.BB4.Part011Tree030
import SchneewolfMath.BusyBeaver.BB4.Part011Tree032
import SchneewolfMath.BusyBeaver.BB4.Part011Tree033
import SchneewolfMath.BusyBeaver.BB4.Part011Tree034
import SchneewolfMath.BusyBeaver.BB4.Part011Tree043
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part011
noncomputable def p4 : PartialMachine 4 := unpackPartial4 2381849
noncomputable def d4 : SubtreeDB4 := (.node 1031575301 ⟨3,4,false,p13,b13⟩ (.node 602744696 ⟨3,4,false,p9,b9⟩ (.node 345446333 ⟨3,4,false,p7,b7⟩ (.node 259680212 ⟨3,4,false,p6,b6⟩ (.node 173914091 ⟨3,4,false,p5,b5⟩ .empty .empty) .empty) (.node 431212454 ⟨3,4,false,p8,b8⟩ .empty .empty)) (.node 774276938 ⟨3,4,false,p11,b11⟩ (.node 688510817 ⟨3,4,false,p10,b10⟩ .empty .empty) (.node 860043059 ⟨3,4,false,p12,b12⟩ .empty .empty))) (.node 1460405906 ⟨3,4,false,p17,b17⟩ (.node 1203107543 ⟨3,4,false,p15,b15⟩ (.node 1117341422 ⟨3,4,false,p14,b14⟩ .empty .empty) (.node 1288873664 ⟨3,4,false,p16,b16⟩ .empty .empty)) (.node 1631938148 ⟨3,4,false,p227,b227⟩ (.node 1546172027 ⟨3,4,false,p162,b162⟩ .empty .empty) (.node 1717704269 ⟨3,4,false,p340,b340⟩ .empty .empty))))
theorem b4 : SubtreeBound4 4 4 false p4 :=
  checkPartition4_sound d4 _ _ _ _ (by decide +kernel)
noncomputable def p344 : PartialMachine 4 := unpackPartial4 2428154
noncomputable def d344 : SubtreeDB4 := (.node 1031621606 ⟨3,4,false,p353,b353⟩ (.node 602791001 ⟨3,4,false,p349,b349⟩ (.node 345492638 ⟨3,4,false,p347,b347⟩ (.node 259726517 ⟨3,4,false,p346,b346⟩ (.node 173960396 ⟨3,4,false,p345,b345⟩ .empty .empty) .empty) (.node 431258759 ⟨3,4,false,p348,b348⟩ .empty .empty)) (.node 774323243 ⟨3,4,false,p351,b351⟩ (.node 688557122 ⟨3,4,false,p350,b350⟩ .empty .empty) (.node 860089364 ⟨3,4,false,p352,b352⟩ .empty .empty))) (.node 1460452211 ⟨3,4,false,p437,b437⟩ (.node 1203153848 ⟨3,4,false,p355,b355⟩ (.node 1117387727 ⟨3,4,false,p354,b354⟩ .empty .empty) (.node 1288919969 ⟨3,4,false,p436,b436⟩ .empty .empty)) (.node 1631984453 ⟨3,4,false,p663,b663⟩ (.node 1546218332 ⟨3,4,false,p598,b598⟩ .empty .empty) (.node 1717750574 ⟨3,4,false,p840,b840⟩ .empty .empty))))
theorem b344 : SubtreeBound4 4 4 false p344 :=
  checkPartition4_sound d344 _ _ _ _ (by decide +kernel)
noncomputable def p844 : PartialMachine 4 := unpackPartial4 2474459
noncomputable def d844 : SubtreeDB4 := (.node 1031667911 ⟨3,4,false,p1013,b1013⟩ (.node 602837306 ⟨3,4,false,p849,b849⟩ (.node 345538943 ⟨3,4,false,p847,b847⟩ (.node 259772822 ⟨3,4,false,p846,b846⟩ (.node 174006701 ⟨3,4,false,p845,b845⟩ .empty .empty) .empty) (.node 431305064 ⟨3,4,false,p848,b848⟩ .empty .empty)) (.node 774369548 ⟨3,4,false,p899,b899⟩ (.node 688603427 ⟨3,4,false,p898,b898⟩ .empty .empty) (.node 860135669 ⟨3,4,false,p948,b948⟩ .empty .empty))) (.node 1460498516 ⟨3,4,false,p1017,b1017⟩ (.node 1203200153 ⟨3,4,false,p1015,b1015⟩ (.node 1117434032 ⟨3,4,false,p1014,b1014⟩ .empty .empty) (.node 1288966274 ⟨3,4,false,p1016,b1016⟩ .empty .empty)) (.node 1632030758 ⟨3,4,false,p1291,b1291⟩ (.node 1546264637 ⟨3,4,false,p1162,b1162⟩ .empty .empty) (.node 1717796879 ⟨3,4,false,p1452,b1452⟩ .empty .empty))))
theorem b844 : SubtreeBound4 4 4 false p844 :=
  checkPartition4_sound d844 _ _ _ _ (by decide +kernel)
noncomputable def p1597 : PartialMachine 4 := unpackPartial4 2492981
noncomputable def d1597 : SubtreeDB4 := (.node 2493233 ⟨3,3,false,p1910,b1910⟩ (.node 2493128 ⟨3,3,false,p1714,b1714⟩ (.node 2493065 ⟨3,3,false,p1600,b1600⟩ (.node 2493044 ⟨3,3,false,p1599,b1599⟩ (.node 2493023 ⟨3,3,false,p1598,b1598⟩ .empty .empty) .empty) (.node 2493086 ⟨3,4,false,p1601,b1601⟩ .empty .empty)) (.node 2493170 ⟨3,3,false,p1716,b1716⟩ (.node 2493149 ⟨3,3,false,p1715,b1715⟩ .empty .empty) (.node 2493191 ⟨3,4,false,p1797,b1797⟩ .empty .empty))) (.node 2493338 ⟨3,3,false,p2202,b2202⟩ (.node 2493275 ⟨3,3,false,p1912,b1912⟩ (.node 2493254 ⟨3,3,false,p1911,b1911⟩ .empty .empty) (.node 2493296 ⟨3,4,false,p1993,b1993⟩ .empty .empty)) (.node 2493380 ⟨3,3,false,p2204,b2204⟩ (.node 2493359 ⟨3,3,false,p2203,b2203⟩ .empty .empty) (.node 2493401 ⟨3,4,false,p2285,b2285⟩ .empty .empty))))
theorem b1597 : SubtreeBound4 4 3 false p1597 :=
  checkPartition4_sound d1597 _ _ _ _ (by decide +kernel)
noncomputable def p2446 : PartialMachine 4 := unpackPartial4 2502242
noncomputable def d2446 : SubtreeDB4 := (.node 51511454 ⟨3,3,false,p2583,b2583⟩ (.node 31090949 ⟨3,3,false,p2515,b2515⟩ (.node 18838646 ⟨3,3,false,p2449,b2449⟩ (.node 14754545 ⟨3,3,false,p2448,b2448⟩ (.node 10670444 ⟨3,3,false,p2447,b2447⟩ .empty .empty) .empty) (.node 22922747 ⟨3,4,false,p2450,b2450⟩ .empty .empty)) (.node 39259151 ⟨3,3,false,p2517,b2517⟩ (.node 35175050 ⟨3,3,false,p2516,b2516⟩ .empty .empty) (.node 43343252 ⟨3,4,false,p2518,b2518⟩ .empty .empty))) (.node 71931959 ⟨3,3,false,p2731,b2731⟩ (.node 59679656 ⟨3,3,false,p2585,b2585⟩ (.node 55595555 ⟨3,3,false,p2584,b2584⟩ .empty .empty) (.node 63763757 ⟨3,4,false,p2586,b2586⟩ .empty .empty)) (.node 80100161 ⟨3,3,false,p2813,b2813⟩ (.node 76016060 ⟨3,3,false,p2812,b2812⟩ .empty .empty) (.node 84184262 ⟨3,4,false,p2894,b2894⟩ .empty .empty))))
theorem b2446 : SubtreeBound4 4 3 false p2446 :=
  checkPartition4_sound d2446 _ _ _ _ (by decide +kernel)
noncomputable def p3039 : PartialMachine 4 := unpackPartial4 2511503
noncomputable def d3039 : SubtreeDB4 := (.node 2511755 ⟨3,3,false,p3336,b3336⟩ (.node 2511650 ⟨3,3,false,p3140,b3140⟩ (.node 2511587 ⟨3,3,false,p3042,b3042⟩ (.node 2511566 ⟨3,3,false,p3041,b3041⟩ (.node 2511545 ⟨3,3,false,p3040,b3040⟩ .empty .empty) .empty) (.node 2511608 ⟨3,4,false,p3043,b3043⟩ .empty .empty)) (.node 2511692 ⟨3,3,false,p3142,b3142⟩ (.node 2511671 ⟨3,3,false,p3141,b3141⟩ .empty .empty) (.node 2511713 ⟨3,4,false,p3223,b3223⟩ .empty .empty))) (.node 2511860 ⟨3,3,false,p3660,b3660⟩ (.node 2511797 ⟨3,3,false,p3418,b3418⟩ (.node 2511776 ⟨3,3,false,p3417,b3417⟩ .empty .empty) (.node 2511818 ⟨3,4,false,p3499,b3499⟩ .empty .empty)) (.node 2511902 ⟨3,3,false,p3662,b3662⟩ (.node 2511881 ⟨3,3,false,p3661,b3661⟩ .empty .empty) (.node 2511923 ⟨3,4,false,p3743,b3743⟩ .empty .empty))))
theorem b3039 : SubtreeBound4 4 3 false p3039 :=
  checkPartition4_sound d3039 _ _ _ _ (by decide +kernel)
noncomputable def p3904 : PartialMachine 4 := unpackPartial4 2520764
noncomputable def d3904 : SubtreeDB4 := (.node 1031714216 ⟨3,4,false,p4265,b4265⟩ (.node 602883611 ⟨3,4,false,p4117,b4117⟩ (.node 345585248 ⟨3,4,false,p3971,b3971⟩ (.node 259819127 ⟨3,4,false,p3970,b3970⟩ (.node 174053006 ⟨3,4,false,p3905,b3905⟩ .empty .empty) .empty) (.node 431351369 ⟨3,4,false,p4036,b4036⟩ .empty .empty)) (.node 774415853 ⟨3,4,false,p4263,b4263⟩ (.node 688649732 ⟨3,4,false,p4118,b4118⟩ .empty .empty) (.node 860181974 ⟨3,4,false,p4264,b4264⟩ .empty .empty))) (.node 1460544821 ⟨3,4,false,p4829,b4829⟩ (.node 1203246458 ⟨3,4,false,p4555,b4555⟩ (.node 1117480337 ⟨3,4,false,p4394,b4394⟩ .empty .empty) (.node 1289012579 ⟨3,4,false,p4716,b4716⟩ .empty .empty)) (.node 1632077063 ⟨3,4,false,p5167,b5167⟩ (.node 1546310942 ⟨3,4,false,p5006,b5006⟩ .empty .empty) (.node 1717843184 ⟨3,4,false,p5360,b5360⟩ .empty .empty))))
theorem b3904 : SubtreeBound4 4 4 false p3904 :=
  checkPartition4_sound d3904 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part011
