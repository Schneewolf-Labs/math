import SchneewolfMath.BusyBeaver.BB4.Part016Join000
import SchneewolfMath.BusyBeaver.BB4.Part016Join001
import SchneewolfMath.BusyBeaver.BB4.Part016Tree000
import SchneewolfMath.BusyBeaver.BB4.Part016Tree001
import SchneewolfMath.BusyBeaver.BB4.Part016Tree002
import SchneewolfMath.BusyBeaver.BB4.Part016Tree003
import SchneewolfMath.BusyBeaver.BB4.Part016Tree004
import SchneewolfMath.BusyBeaver.BB4.Part016Tree005
import SchneewolfMath.BusyBeaver.BB4.Part016Tree006
import SchneewolfMath.BusyBeaver.BB4.Part016Tree007
import SchneewolfMath.BusyBeaver.BB4.Part016Tree008
import SchneewolfMath.BusyBeaver.BB4.Part016Tree009
import SchneewolfMath.BusyBeaver.BB4.Part016Tree012
import SchneewolfMath.BusyBeaver.BB4.Part016Tree014
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part016
noncomputable def p4 : PartialMachine 4 := unpackPartial4 23922935
noncomputable def d4 : SubtreeDB4 := (.node 1053116387 ⟨3,4,false,p13,b13⟩ (.node 624285782 ⟨3,4,false,p9,b9⟩ (.node 366987419 ⟨3,4,false,p7,b7⟩ (.node 281221298 ⟨3,4,false,p6,b6⟩ (.node 195455177 ⟨3,4,false,p5,b5⟩ .empty .empty) .empty) (.node 452753540 ⟨3,4,false,p8,b8⟩ .empty .empty)) (.node 795818024 ⟨3,4,false,p11,b11⟩ (.node 710051903 ⟨3,4,false,p10,b10⟩ .empty .empty) (.node 881584145 ⟨3,4,false,p12,b12⟩ .empty .empty))) (.node 1481946992 ⟨3,4,false,p241,b241⟩ (.node 1224648629 ⟨3,4,false,p79,b79⟩ (.node 1138882508 ⟨3,4,false,p78,b78⟩ .empty .empty) (.node 1310414750 ⟨3,4,false,p240,b240⟩ .empty .empty)) (.node 1653479234 ⟨3,4,false,p307,b307⟩ (.node 1567713113 ⟨3,4,false,p306,b306⟩ .empty .empty) (.node 1739245355 ⟨3,4,false,p356,b356⟩ .empty .empty))))
theorem b4 : SubtreeBound4 4 4 false p4 :=
  checkPartition4_sound d4 _ _ _ _ (by decide +kernel)
noncomputable def p360 : PartialMachine 4 := unpackPartial4 44343440
noncomputable def d360 : SubtreeDB4 := (.node 1073536892 ⟨3,4,false,p369,b369⟩ (.node 644706287 ⟨3,4,false,p365,b365⟩ (.node 387407924 ⟨3,4,false,p363,b363⟩ (.node 301641803 ⟨3,4,false,p362,b362⟩ (.node 215875682 ⟨3,4,false,p361,b361⟩ .empty .empty) .empty) (.node 473174045 ⟨3,4,false,p364,b364⟩ .empty .empty)) (.node 816238529 ⟨3,4,false,p367,b367⟩ (.node 730472408 ⟨3,4,false,p366,b366⟩ .empty .empty) (.node 902004650 ⟨3,4,false,p368,b368⟩ .empty .empty))) (.node 1502367497 ⟨3,4,false,p533,b533⟩ (.node 1245069134 ⟨3,4,false,p419,b419⟩ (.node 1159303013 ⟨3,4,false,p418,b418⟩ .empty .empty) (.node 1330835255 ⟨3,4,false,p532,b532⟩ .empty .empty)) (.node 1673899739 ⟨3,4,false,p535,b535⟩ (.node 1588133618 ⟨3,4,false,p534,b534⟩ .empty .empty) (.node 1759665860 ⟨3,4,false,p536,b536⟩ .empty .empty))))
theorem b360 : SubtreeBound4 4 4 false p360 :=
  checkPartition4_sound d360 _ _ _ _ (by decide +kernel)
noncomputable def p537 : PartialMachine 4 := unpackPartial4 52511642
noncomputable def d537 : SubtreeDB4 := (.node 52622774 ⟨3,3,false,p658,b658⟩ (.node 52576469 ⟨3,3,false,p606,b606⟩ (.node 52548686 ⟨3,3,false,p540,b540⟩ (.node 52539425 ⟨3,3,false,p539,b539⟩ (.node 52530164 ⟨3,3,false,p538,b538⟩ .empty .empty) .empty) (.node 52557947 ⟨3,4,false,p541,b541⟩ .empty .empty)) (.node 52594991 ⟨3,3,false,p608,b608⟩ (.node 52585730 ⟨3,3,false,p607,b607⟩ .empty .empty) (.node 52604252 ⟨3,4,false,p609,b609⟩ .empty .empty))) (.node 52669079 ⟨3,3,false,p790,b790⟩ (.node 52641296 ⟨3,3,false,p660,b660⟩ (.node 52632035 ⟨3,3,false,p659,b659⟩ .empty .empty) (.node 52650557 ⟨3,4,false,p661,b661⟩ .empty .empty)) (.node 52687601 ⟨3,3,false,p872,b872⟩ (.node 52678340 ⟨3,3,false,p871,b871⟩ .empty .empty) (.node 52696862 ⟨3,4,false,p953,b953⟩ .empty .empty))))
theorem b537 : SubtreeBound4 4 3 false p537 :=
  checkPartition4_sound d537 _ _ _ _ (by decide +kernel)
noncomputable def p1131 : PartialMachine 4 := unpackPartial4 60679844
noncomputable def d1131 : SubtreeDB4 := (.node 60790976 ⟨3,3,false,p1444,b1444⟩ (.node 60744671 ⟨3,3,false,p1328,b1328⟩ (.node 60716888 ⟨3,3,false,p1214,b1214⟩ (.node 60707627 ⟨3,3,false,p1213,b1213⟩ (.node 60698366 ⟨3,3,false,p1132,b1132⟩ .empty .empty) .empty) (.node 60726149 ⟨3,4,false,p1215,b1215⟩ .empty .empty)) (.node 60763193 ⟨3,3,false,p1330,b1330⟩ (.node 60753932 ⟨3,3,false,p1329,b1329⟩ .empty .empty) (.node 60772454 ⟨3,4,false,p1331,b1331⟩ .empty .empty))) (.node 60837281 ⟨3,3,false,p1672,b1672⟩ (.node 60809498 ⟨3,3,false,p1526,b1526⟩ (.node 60800237 ⟨3,3,false,p1525,b1525⟩ .empty .empty) (.node 60818759 ⟨3,4,false,p1527,b1527⟩ .empty .empty)) (.node 60855803 ⟨3,3,false,p1754,b1754⟩ (.node 60846542 ⟨3,3,false,p1753,b1753⟩ .empty .empty) (.node 60865064 ⟨3,4,false,p1755,b1755⟩ .empty .empty))))
theorem b1131 : SubtreeBound4 4 3 false p1131 :=
  checkPartition4_sound d1131 _ _ _ _ (by decide +kernel)
noncomputable def p1948 : PartialMachine 4 := unpackPartial4 64763945
noncomputable def d1948 : SubtreeDB4 := (.node 1093957397 ⟨3,4,false,p2165,b2165⟩ (.node 665126792 ⟨3,4,false,p1953,b1953⟩ (.node 407828429 ⟨3,4,false,p1951,b1951⟩ (.node 322062308 ⟨3,4,false,p1950,b1950⟩ (.node 236296187 ⟨3,4,false,p1949,b1949⟩ .empty .empty) .empty) (.node 493594550 ⟨3,4,false,p1952,b1952⟩ .empty .empty)) (.node 836659034 ⟨3,4,false,p2099,b2099⟩ (.node 750892913 ⟨3,4,false,p2034,b2034⟩ .empty .empty) (.node 922425155 ⟨3,4,false,p2100,b2100⟩ .empty .empty))) (.node 1522788002 ⟨3,4,false,p2457,b2457⟩ (.node 1265489639 ⟨3,4,false,p2279,b2279⟩ (.node 1179723518 ⟨3,4,false,p2278,b2278⟩ .empty .empty) (.node 1351255760 ⟨3,4,false,p2456,b2456⟩ .empty .empty)) (.node 1694320244 ⟨3,4,false,p2811,b2811⟩ (.node 1608554123 ⟨3,4,false,p2650,b2650⟩ .empty .empty) (.node 1780086365 ⟨3,4,false,p2940,b2940⟩ .empty .empty))))
theorem b1948 : SubtreeBound4 4 4 false p1948 :=
  checkPartition4_sound d1948 _ _ _ _ (by decide +kernel)
noncomputable def p3072 : PartialMachine 4 := unpackPartial4 85184450
noncomputable def d3072 : SubtreeDB4 := (.node 1114377902 ⟨3,4,false,p3209,b3209⟩ (.node 685547297 ⟨3,4,false,p3205,b3205⟩ (.node 428248934 ⟨3,4,false,p3155,b3155⟩ (.node 342482813 ⟨3,4,false,p3122,b3122⟩ (.node 256716692 ⟨3,4,false,p3073,b3073⟩ .empty .empty) .empty) (.node 514015055 ⟨3,4,false,p3156,b3156⟩ .empty .empty)) (.node 857079539 ⟨3,4,false,p3207,b3207⟩ (.node 771313418 ⟨3,4,false,p3206,b3206⟩ .empty .empty) (.node 942845660 ⟨3,4,false,p3208,b3208⟩ .empty .empty))) (.node 1543208507 ⟨3,4,false,p3693,b3693⟩ (.node 1285910144 ⟨3,4,false,p3451,b3451⟩ (.node 1200144023 ⟨3,4,false,p3354,b3354⟩ .empty .empty) (.node 1371676265 ⟨3,4,false,p3580,b3580⟩ .empty .empty)) (.node 1714740749 ⟨3,4,false,p3695,b3695⟩ (.node 1628974628 ⟨3,4,false,p3694,b3694⟩ .empty .empty) (.node 1800506870 ⟨3,4,false,p3696,b3696⟩ .empty .empty))))
theorem b3072 : SubtreeBound4 4 4 false p3072 :=
  checkPartition4_sound d3072 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part016
