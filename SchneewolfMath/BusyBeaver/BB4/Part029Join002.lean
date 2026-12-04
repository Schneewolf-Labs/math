import SchneewolfMath.BusyBeaver.BB4.Part029Join000
import SchneewolfMath.BusyBeaver.BB4.Part029Join001
import SchneewolfMath.BusyBeaver.BB4.Part029Tree000
import SchneewolfMath.BusyBeaver.BB4.Part029Tree001
import SchneewolfMath.BusyBeaver.BB4.Part029Tree002
import SchneewolfMath.BusyBeaver.BB4.Part029Tree003
import SchneewolfMath.BusyBeaver.BB4.Part029Tree004
import SchneewolfMath.BusyBeaver.BB4.Part029Tree007
import SchneewolfMath.BusyBeaver.BB4.Part029Tree008
import SchneewolfMath.BusyBeaver.BB4.Part029Tree010
import SchneewolfMath.BusyBeaver.BB4.Part029Tree011
import SchneewolfMath.BusyBeaver.BB4.Part029Tree012
import SchneewolfMath.BusyBeaver.BB4.Part029Tree014
import SchneewolfMath.BusyBeaver.BB4.Part029Tree015
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part029
noncomputable def p4 : PartialMachine 4 := unpackPartial4 2384054
noncomputable def d4 : SubtreeDB4 := (.node 1031577506 ⟨3,4,false,p13,b13⟩ (.node 602746901 ⟨3,4,false,p9,b9⟩ (.node 345448538 ⟨3,4,false,p7,b7⟩ (.node 259682417 ⟨3,4,false,p6,b6⟩ (.node 173916296 ⟨3,4,false,p5,b5⟩ .empty .empty) .empty) (.node 431214659 ⟨3,4,false,p8,b8⟩ .empty .empty)) (.node 774279143 ⟨3,4,false,p11,b11⟩ (.node 688513022 ⟨3,4,false,p10,b10⟩ .empty .empty) (.node 860045264 ⟨3,4,false,p12,b12⟩ .empty .empty))) (.node 1460408111 ⟨3,4,false,p49,b49⟩ (.node 1203109748 ⟨3,4,false,p47,b47⟩ (.node 1117343627 ⟨3,4,false,p14,b14⟩ .empty .empty) (.node 1288875869 ⟨3,4,false,p48,b48⟩ .empty .empty)) (.node 1631940353 ⟨3,4,false,p51,b51⟩ (.node 1546174232 ⟨3,4,false,p50,b50⟩ .empty .empty) (.node 1717706474 ⟨3,4,false,p196,b196⟩ .empty .empty))))
theorem b4 : SubtreeBound4 4 4 false p4 :=
  checkPartition4_sound d4 _ _ _ _ (by decide +kernel)
noncomputable def p200 : PartialMachine 4 := unpackPartial4 2430359
noncomputable def d200 : SubtreeDB4 := (.node 1031623811 ⟨3,4,false,p209,b209⟩ (.node 602793206 ⟨3,4,false,p205,b205⟩ (.node 345494843 ⟨3,4,false,p203,b203⟩ (.node 259728722 ⟨3,4,false,p202,b202⟩ (.node 173962601 ⟨3,4,false,p201,b201⟩ .empty .empty) .empty) (.node 431260964 ⟨3,4,false,p204,b204⟩ .empty .empty)) (.node 774325448 ⟨3,4,false,p207,b207⟩ (.node 688559327 ⟨3,4,false,p206,b206⟩ .empty .empty) (.node 860091569 ⟨3,4,false,p208,b208⟩ .empty .empty))) (.node 1460454416 ⟨3,4,false,p341,b341⟩ (.node 1203156053 ⟨3,4,false,p275,b275⟩ (.node 1117389932 ⟨3,4,false,p210,b210⟩ .empty .empty) (.node 1288922174 ⟨3,4,false,p340,b340⟩ .empty .empty)) (.node 1631986658 ⟨3,4,false,p343,b343⟩ (.node 1546220537 ⟨3,4,false,p342,b342⟩ .empty .empty) (.node 1717752779 ⟨3,4,false,p536,b536⟩ .empty .empty))))
theorem b200 : SubtreeBound4 4 4 false p200 :=
  checkPartition4_sound d200 _ _ _ _ (by decide +kernel)
noncomputable def p538 : PartialMachine 4 := unpackPartial4 2458142
noncomputable def d538 : SubtreeDB4 := (.node 51467354 ⟨3,3,false,p627,b627⟩ (.node 31046849 ⟨3,3,false,p575,b575⟩ (.node 18794546 ⟨3,3,false,p541,b541⟩ (.node 14710445 ⟨3,3,false,p540,b540⟩ (.node 10626344 ⟨3,3,false,p539,b539⟩ .empty .empty) .empty) (.node 22878647 ⟨3,4,false,p542,b542⟩ .empty .empty)) (.node 39215051 ⟨3,3,false,p577,b577⟩ (.node 35130950 ⟨3,3,false,p576,b576⟩ .empty .empty) (.node 43299152 ⟨3,4,false,p578,b578⟩ .empty .empty))) (.node 71887859 ⟨3,3,false,p727,b727⟩ (.node 59635556 ⟨3,3,false,p629,b629⟩ (.node 55551455 ⟨3,3,false,p628,b628⟩ .empty .empty) (.node 63719657 ⟨3,4,false,p630,b630⟩ .empty .empty)) (.node 80056061 ⟨3,3,false,p729,b729⟩ (.node 75971960 ⟨3,3,false,p728,b728⟩ .empty .empty) (.node 84140162 ⟨3,4,false,p810,b810⟩ .empty .empty))))
theorem b538 : SubtreeBound4 4 3 false p538 :=
  checkPartition4_sound d538 _ _ _ _ (by decide +kernel)
noncomputable def p940 : PartialMachine 4 := unpackPartial4 2476664
noncomputable def d940 : SubtreeDB4 := (.node 1031670116 ⟨3,4,false,p1141,b1141⟩ (.node 602839511 ⟨3,4,false,p1009,b1009⟩ (.node 345541148 ⟨3,4,false,p1007,b1007⟩ (.node 259775027 ⟨3,4,false,p1006,b1006⟩ (.node 174008906 ⟨3,4,false,p941,b941⟩ .empty .empty) .empty) (.node 431307269 ⟨3,4,false,p1008,b1008⟩ .empty .empty)) (.node 774371753 ⟨3,4,false,p1059,b1059⟩ (.node 688605632 ⟨3,4,false,p1058,b1058⟩ .empty .empty) (.node 860137874 ⟨3,4,false,p1092,b1092⟩ .empty .empty))) (.node 1460500721 ⟨3,4,false,p1257,b1257⟩ (.node 1203202358 ⟨3,4,false,p1255,b1255⟩ (.node 1117436237 ⟨3,4,false,p1142,b1142⟩ .empty .empty) (.node 1288968479 ⟨3,4,false,p1256,b1256⟩ .empty .empty)) (.node 1632032963 ⟨3,4,false,p1483,b1483⟩ (.node 1546266842 ⟨3,4,false,p1354,b1354⟩ .empty .empty) (.node 1717799084 ⟨3,4,false,p1612,b1612⟩ .empty .empty))))
theorem b940 : SubtreeBound4 4 4 false p940 :=
  checkPartition4_sound d940 _ _ _ _ (by decide +kernel)
noncomputable def p1711 : PartialMachine 4 := unpackPartial4 2513708
noncomputable def d1711 : SubtreeDB4 := (.node 2513960 ⟨3,3,false,p2216,b2216⟩ (.node 2513855 ⟨3,3,false,p2020,b2020⟩ (.node 2513792 ⟨3,3,false,p1874,b1874⟩ (.node 2513771 ⟨3,3,false,p1793,b1793⟩ (.node 2513750 ⟨3,3,false,p1712,b1712⟩ .empty .empty) .empty) (.node 2513813 ⟨3,4,false,p1875,b1875⟩ .empty .empty)) (.node 2513897 ⟨3,3,false,p2022,b2022⟩ (.node 2513876 ⟨3,3,false,p2021,b2021⟩ .empty .empty) (.node 2513918 ⟨3,4,false,p2103,b2103⟩ .empty .empty))) (.node 2514065 ⟨3,3,false,p2668,b2668⟩ (.node 2514002 ⟨3,3,false,p2378,b2378⟩ (.node 2513981 ⟨3,3,false,p2297,b2297⟩ .empty .empty) (.node 2514023 ⟨3,4,false,p2459,b2459⟩ .empty .empty)) (.node 2514107 ⟨3,3,false,p2670,b2670⟩ (.node 2514086 ⟨3,3,false,p2669,b2669⟩ .empty .empty) (.node 2514128 ⟨3,4,false,p2751,b2751⟩ .empty .empty))))
theorem b1711 : SubtreeBound4 4 3 false p1711 :=
  checkPartition4_sound d1711 _ _ _ _ (by decide +kernel)
noncomputable def p2896 : PartialMachine 4 := unpackPartial4 2522969
noncomputable def d2896 : SubtreeDB4 := (.node 1031716421 ⟨3,4,false,p3097,b3097⟩ (.node 602885816 ⟨3,4,false,p3093,b3093⟩ (.node 345587453 ⟨3,4,false,p2979,b2979⟩ (.node 259821332 ⟨3,4,false,p2978,b2978⟩ (.node 174055211 ⟨3,4,false,p2897,b2897⟩ .empty .empty) .empty) (.node 431353574 ⟨3,4,false,p3028,b3028⟩ .empty .empty)) (.node 774418058 ⟨3,4,false,p3095,b3095⟩ (.node 688651937 ⟨3,4,false,p3094,b3094⟩ .empty .empty) (.node 860184179 ⟨3,4,false,p3096,b3096⟩ .empty .empty))) (.node 1460547026 ⟨3,4,false,p3741,b3741⟩ (.node 1203248663 ⟨3,4,false,p3419,b3419⟩ (.node 1117482542 ⟨3,4,false,p3274,b3274⟩ .empty .empty) (.node 1289014784 ⟨3,4,false,p3596,b3596⟩ .empty .empty)) (.node 1632079268 ⟨3,4,false,p3743,b3743⟩ (.node 1546313147 ⟨3,4,false,p3742,b3742⟩ .empty .empty) (.node 1717845389 ⟨3,4,false,p3952,b3952⟩ .empty .empty))))
theorem b2896 : SubtreeBound4 4 4 false p2896 :=
  checkPartition4_sound d2896 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part029
