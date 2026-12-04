import SchneewolfMath.BusyBeaver.BB4.Part047Join000
import SchneewolfMath.BusyBeaver.BB4.Part047Join001
import SchneewolfMath.BusyBeaver.BB4.Part047Tree000
import SchneewolfMath.BusyBeaver.BB4.Part047Tree001
import SchneewolfMath.BusyBeaver.BB4.Part047Tree002
import SchneewolfMath.BusyBeaver.BB4.Part047Tree003
import SchneewolfMath.BusyBeaver.BB4.Part047Tree004
import SchneewolfMath.BusyBeaver.BB4.Part047Tree005
import SchneewolfMath.BusyBeaver.BB4.Part047Tree006
import SchneewolfMath.BusyBeaver.BB4.Part047Tree007
import SchneewolfMath.BusyBeaver.BB4.Part047Tree009
import SchneewolfMath.BusyBeaver.BB4.Part047Tree012
import SchneewolfMath.BusyBeaver.BB4.Part047Tree013
import SchneewolfMath.BusyBeaver.BB4.Part047Tree014
import SchneewolfMath.BusyBeaver.BB4.Part047Tree015
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part047
noncomputable def p3 : PartialMachine 4 := unpackPartial4 172082
noncomputable def d3 : SubtreeDB4 := (.node 2505854 ⟨3,3,false,p460,b460⟩ (.node 1533449 ⟨3,3,false,p120,b120⟩ (.node 950006 ⟨3,3,false,p6,b6⟩ (.node 755525 ⟨3,3,false,p5,b5⟩ (.node 561044 ⟨3,3,false,p4,b4⟩ .empty .empty) .empty) (.node 1144487 ⟨3,4,false,p7,b7⟩ .empty .empty)) (.node 1922411 ⟨3,3,false,p202,b202⟩ (.node 1727930 ⟨3,3,false,p121,b121⟩ .empty .empty) (.node 2116892 ⟨3,4,false,p283,b283⟩ .empty .empty))) (.node 3478259 ⟨3,3,false,p704,b704⟩ (.node 2894816 ⟨3,3,false,p542,b542⟩ (.node 2700335 ⟨3,3,false,p461,b461⟩ .empty .empty) (.node 3089297 ⟨3,4,false,p543,b543⟩ .empty .empty)) (.node 3867221 ⟨3,3,false,p706,b706⟩ (.node 3672740 ⟨3,3,false,p705,b705⟩ .empty .empty) (.node 4061702 ⟨3,4,false,p787,b787⟩ .empty .empty))))
theorem b3 : SubtreeBound4 4 3 false p3 :=
  checkPartition4_sound d3 _ _ _ _ (by decide +kernel)
noncomputable def p982 : PartialMachine 4 := unpackPartial4 172187
noncomputable def d982 : SubtreeDB4 := (.node 49181399 ⟨3,3,false,p1311,b1311⟩ (.node 28760894 ⟨3,3,false,p1147,b1147⟩ (.node 16508591 ⟨3,3,false,p985,b985⟩ (.node 12424490 ⟨3,3,false,p984,b984⟩ (.node 8340389 ⟨3,3,false,p983,b983⟩ .empty .empty) .empty) (.node 20592692 ⟨3,4,false,p1066,b1066⟩ .empty .empty)) (.node 36929096 ⟨3,3,false,p1149,b1149⟩ (.node 32844995 ⟨3,3,false,p1148,b1148⟩ .empty .empty) (.node 41013197 ⟨3,4,false,p1230,b1230⟩ .empty .empty))) (.node 69601904 ⟨3,3,false,p1539,b1539⟩ (.node 57349601 ⟨3,3,false,p1313,b1313⟩ (.node 53265500 ⟨3,3,false,p1312,b1312⟩ .empty .empty) (.node 61433702 ⟨3,4,false,p1394,b1394⟩ .empty .empty)) (.node 77770106 ⟨3,3,false,p1541,b1541⟩ (.node 73686005 ⟨3,3,false,p1540,b1540⟩ .empty .empty) (.node 81854207 ⟨3,4,false,p1622,b1622⟩ .empty .empty))))
theorem b982 : SubtreeBound4 4 3 false p982 :=
  checkPartition4_sound d982 _ _ _ _ (by decide +kernel)
noncomputable def p1737 : PartialMachine 4 := unpackPartial4 172292
noncomputable def d1737 : SubtreeDB4 := (.node 2506064 ⟨3,3,false,p2322,b2322⟩ (.node 1533659 ⟨3,3,false,p1950,b1950⟩ (.node 950216 ⟨3,3,false,p1820,b1820⟩ (.node 755735 ⟨3,3,false,p1819,b1819⟩ (.node 561254 ⟨3,3,false,p1738,b1738⟩ .empty .empty) .empty) (.node 1144697 ⟨3,4,false,p1821,b1821⟩ .empty .empty)) (.node 1922621 ⟨3,3,false,p2032,b2032⟩ (.node 1728140 ⟨3,3,false,p1951,b1951⟩ .empty .empty) (.node 2117102 ⟨3,4,false,p2113,b2113⟩ .empty .empty))) (.node 3478469 ⟨3,3,false,p2662,b2662⟩ (.node 2895026 ⟨3,3,false,p2484,b2484⟩ (.node 2700545 ⟨3,3,false,p2403,b2403⟩ .empty .empty) (.node 3089507 ⟨3,4,false,p2485,b2485⟩ .empty .empty)) (.node 3867431 ⟨3,3,false,p2824,b2824⟩ (.node 3672950 ⟨3,3,false,p2743,b2743⟩ .empty .empty) (.node 4061912 ⟨3,4,false,p2905,b2905⟩ .empty .empty))))
theorem b1737 : SubtreeBound4 4 3 false p1737 :=
  checkPartition4_sound d1737 _ _ _ _ (by decide +kernel)
noncomputable def p3100 : PartialMachine 4 := unpackPartial4 172397
noncomputable def d3100 : SubtreeDB4 := (.node 49181609 ⟨3,3,false,p3621,b3621⟩ (.node 28761104 ⟨3,3,false,p3409,b3409⟩ (.node 16508801 ⟨3,3,false,p3183,b3183⟩ (.node 12424700 ⟨3,3,false,p3182,b3182⟩ (.node 8340599 ⟨3,3,false,p3101,b3101⟩ .empty .empty) .empty) (.node 20592902 ⟨3,4,false,p3264,b3264⟩ .empty .empty)) (.node 36929306 ⟨3,3,false,p3411,b3411⟩ (.node 32845205 ⟨3,3,false,p3410,b3410⟩ .empty .empty) (.node 41013407 ⟨3,4,false,p3492,b3492⟩ .empty .empty))) (.node 69602114 ⟨3,3,false,p3881,b3881⟩ (.node 57349811 ⟨3,3,false,p3623,b3623⟩ (.node 53265710 ⟨3,3,false,p3622,b3622⟩ .empty .empty) (.node 61433912 ⟨3,4,false,p3704,b3704⟩ .empty .empty)) (.node 77770316 ⟨3,3,false,p3883,b3883⟩ (.node 73686215 ⟨3,3,false,p3882,b3882⟩ .empty .empty) (.node 81854417 ⟨3,4,false,p3964,b3964⟩ .empty .empty))))
theorem b3100 : SubtreeBound4 4 3 false p3100 :=
  checkPartition4_sound d3100 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part047
