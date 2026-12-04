import SchneewolfMath.BusyBeaver.BB4.Part147Join000
import SchneewolfMath.BusyBeaver.BB4.Part147Join001
import SchneewolfMath.BusyBeaver.BB4.Part147Tree000
import SchneewolfMath.BusyBeaver.BB4.Part147Tree001
import SchneewolfMath.BusyBeaver.BB4.Part147Tree002
import SchneewolfMath.BusyBeaver.BB4.Part147Tree003
import SchneewolfMath.BusyBeaver.BB4.Part147Tree004
import SchneewolfMath.BusyBeaver.BB4.Part147Tree005
import SchneewolfMath.BusyBeaver.BB4.Part147Tree006
import SchneewolfMath.BusyBeaver.BB4.Part147Tree008
import SchneewolfMath.BusyBeaver.BB4.Part147Tree010
import SchneewolfMath.BusyBeaver.BB4.Part147Tree011
import SchneewolfMath.BusyBeaver.BB4.Part147Tree013
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part147
noncomputable def p3 : PartialMachine 4 := unpackPartial4 42522
noncomputable def d3 : SubtreeDB4 := (.node 2376294 ⟨3,3,false,p380,b380⟩ (.node 1403889 ⟨3,3,false,p200,b200⟩ (.node 820446 ⟨3,3,false,p86,b86⟩ (.node 625965 ⟨3,3,false,p5,b5⟩ (.node 431484 ⟨3,3,false,p4,b4⟩ .empty .empty) .empty) (.node 1014927 ⟨3,4,false,p87,b87⟩ .empty .empty)) (.node 1792851 ⟨3,3,false,p282,b282⟩ (.node 1598370 ⟨3,3,false,p201,b201⟩ .empty .empty) (.node 1987332 ⟨3,4,false,p283,b283⟩ .empty .empty))) (.node 3348699 ⟨3,3,false,p720,b720⟩ (.node 2765256 ⟨3,3,false,p542,b542⟩ (.node 2570775 ⟨3,3,false,p461,b461⟩ .empty .empty) (.node 2959737 ⟨3,4,false,p543,b543⟩ .empty .empty)) (.node 3737661 ⟨3,3,false,p722,b722⟩ (.node 3543180 ⟨3,3,false,p721,b721⟩ .empty .empty) (.node 3932142 ⟨3,4,false,p723,b723⟩ .empty .empty))))
theorem b3 : SubtreeBound4 4 3 false p3 :=
  checkPartition4_sound d3 _ _ _ _ (by decide +kernel)
noncomputable def p838 : PartialMachine 4 := unpackPartial4 88827
noncomputable def d838 : SubtreeDB4 := (.node 2422599 ⟨3,3,false,p943,b943⟩ (.node 1450194 ⟨3,3,false,p891,b891⟩ (.node 866751 ⟨3,3,false,p841,b841⟩ (.node 672270 ⟨3,3,false,p840,b840⟩ (.node 477789 ⟨3,3,false,p839,b839⟩ .empty .empty) .empty) (.node 1061232 ⟨3,4,false,p842,b842⟩ .empty .empty)) (.node 1839156 ⟨3,3,false,p893,b893⟩ (.node 1644675 ⟨3,3,false,p892,b892⟩ .empty .empty) (.node 2033637 ⟨3,4,false,p894,b894⟩ .empty .empty))) (.node 3395004 ⟨3,3,false,p1155,b1155⟩ (.node 2811561 ⟨3,3,false,p1025,b1025⟩ (.node 2617080 ⟨3,3,false,p944,b944⟩ .empty .empty) (.node 3006042 ⟨3,4,false,p1026,b1026⟩ .empty .empty)) (.node 3783966 ⟨3,3,false,p1157,b1157⟩ (.node 3589485 ⟨3,3,false,p1156,b1156⟩ .empty .empty) (.node 3978447 ⟨3,4,false,p1158,b1158⟩ .empty .empty))))
theorem b838 : SubtreeBound4 4 3 false p838 :=
  checkPartition4_sound d838 _ _ _ _ (by decide +kernel)
noncomputable def p1257 : PartialMachine 4 := unpackPartial4 135132
noncomputable def d1257 : SubtreeDB4 := (.node 2468904 ⟨3,3,false,p1858,b1858⟩ (.node 1496499 ⟨3,3,false,p1502,b1502⟩ (.node 913056 ⟨3,3,false,p1340,b1340⟩ (.node 718575 ⟨3,3,false,p1259,b1259⟩ (.node 524094 ⟨3,3,false,p1258,b1258⟩ .empty .empty) .empty) (.node 1107537 ⟨3,4,false,p1341,b1341⟩ .empty .empty)) (.node 1885461 ⟨3,3,false,p1584,b1584⟩ (.node 1690980 ⟨3,3,false,p1583,b1583⟩ .empty .empty) (.node 2079942 ⟨3,4,false,p1665,b1665⟩ .empty .empty))) (.node 3441309 ⟨3,3,false,p2182,b2182⟩ (.node 2857866 ⟨3,3,false,p2020,b2020⟩ (.node 2663385 ⟨3,3,false,p1939,b1939⟩ .empty .empty) (.node 3052347 ⟨3,4,false,p2021,b2021⟩ .empty .empty)) (.node 3830271 ⟨3,3,false,p2344,b2344⟩ (.node 3635790 ⟨3,3,false,p2263,b2263⟩ .empty .empty) (.node 4024752 ⟨3,4,false,p2425,b2425⟩ .empty .empty))))
theorem b1257 : SubtreeBound4 4 3 false p1257 :=
  checkPartition4_sound d1257 _ _ _ _ (by decide +kernel)
noncomputable def p2604 : PartialMachine 4 := unpackPartial4 181437
noncomputable def d2604 : SubtreeDB4 := (.node 2515209 ⟨3,3,false,p2917,b2917⟩ (.node 1542804 ⟨3,3,false,p2833,b2833⟩ (.node 959361 ⟨3,3,false,p2607,b2607⟩ (.node 764880 ⟨3,3,false,p2606,b2606⟩ (.node 570399 ⟨3,3,false,p2605,b2605⟩ .empty .empty) .empty) (.node 1153842 ⟨3,4,false,p2688,b2688⟩ .empty .empty)) (.node 1931766 ⟨3,3,false,p2835,b2835⟩ (.node 1737285 ⟨3,3,false,p2834,b2834⟩ .empty .empty) (.node 2126247 ⟨3,4,false,p2836,b2836⟩ .empty .empty))) (.node 3487614 ⟨3,3,false,p3273,b3273⟩ (.node 2904171 ⟨3,3,false,p2999,b2999⟩ (.node 2709690 ⟨3,3,false,p2918,b2918⟩ .empty .empty) (.node 3098652 ⟨3,4,false,p3080,b3080⟩ .empty .empty)) (.node 3876576 ⟨3,3,false,p3275,b3275⟩ (.node 3682095 ⟨3,3,false,p3274,b3274⟩ .empty .empty) (.node 4071057 ⟨3,4,false,p3276,b3276⟩ .empty .empty))))
theorem b2604 : SubtreeBound4 4 3 false p2604 :=
  checkPartition4_sound d2604 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part147
