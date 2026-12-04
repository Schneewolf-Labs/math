import SchneewolfMath.BusyBeaver.BB4.Part054Join000
import SchneewolfMath.BusyBeaver.BB4.Part054Join001
import SchneewolfMath.BusyBeaver.BB4.Part054Tree000
import SchneewolfMath.BusyBeaver.BB4.Part054Tree001
import SchneewolfMath.BusyBeaver.BB4.Part054Tree002
import SchneewolfMath.BusyBeaver.BB4.Part054Tree003
import SchneewolfMath.BusyBeaver.BB4.Part054Tree004
import SchneewolfMath.BusyBeaver.BB4.Part054Tree007
import SchneewolfMath.BusyBeaver.BB4.Part054Tree008
import SchneewolfMath.BusyBeaver.BB4.Part054Tree010
import SchneewolfMath.BusyBeaver.BB4.Part054Tree011
import SchneewolfMath.BusyBeaver.BB4.Part054Tree012
import SchneewolfMath.BusyBeaver.BB4.Part054Tree014
import SchneewolfMath.BusyBeaver.BB4.Part054Tree015
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part054
noncomputable def p4 : PartialMachine 4 := unpackPartial4 1367654
noncomputable def d4 : SubtreeDB4 := (.node 1030561106 ⟨3,4,false,p13,b13⟩ (.node 601730501 ⟨3,4,false,p9,b9⟩ (.node 344432138 ⟨3,4,false,p7,b7⟩ (.node 258666017 ⟨3,4,false,p6,b6⟩ (.node 172899896 ⟨3,4,false,p5,b5⟩ .empty .empty) .empty) (.node 430198259 ⟨3,4,false,p8,b8⟩ .empty .empty)) (.node 773262743 ⟨3,4,false,p11,b11⟩ (.node 687496622 ⟨3,4,false,p10,b10⟩ .empty .empty) (.node 859028864 ⟨3,4,false,p12,b12⟩ .empty .empty))) (.node 1459391711 ⟨3,4,false,p49,b49⟩ (.node 1202093348 ⟨3,4,false,p47,b47⟩ (.node 1116327227 ⟨3,4,false,p46,b46⟩ .empty .empty) (.node 1287859469 ⟨3,4,false,p48,b48⟩ .empty .empty)) (.node 1630923953 ⟨3,4,false,p195,b195⟩ (.node 1545157832 ⟨3,4,false,p50,b50⟩ .empty .empty) (.node 1716690074 ⟨3,4,false,p196,b196⟩ .empty .empty))))
theorem b4 : SubtreeBound4 4 4 false p4 :=
  checkPartition4_sound d4 _ _ _ _ (by decide +kernel)
noncomputable def p200 : PartialMachine 4 := unpackPartial4 1367759
noncomputable def d200 : SubtreeDB4 := (.node 1030561211 ⟨3,4,false,p209,b209⟩ (.node 601730606 ⟨3,4,false,p205,b205⟩ (.node 344432243 ⟨3,4,false,p203,b203⟩ (.node 258666122 ⟨3,4,false,p202,b202⟩ (.node 172900001 ⟨3,4,false,p201,b201⟩ .empty .empty) .empty) (.node 430198364 ⟨3,4,false,p204,b204⟩ .empty .empty)) (.node 773262848 ⟨3,4,false,p207,b207⟩ (.node 687496727 ⟨3,4,false,p206,b206⟩ .empty .empty) (.node 859028969 ⟨3,4,false,p208,b208⟩ .empty .empty))) (.node 1459391816 ⟨3,4,false,p341,b341⟩ (.node 1202093453 ⟨3,4,false,p339,b339⟩ (.node 1116327332 ⟨3,4,false,p274,b274⟩ .empty .empty) (.node 1287859574 ⟨3,4,false,p340,b340⟩ .empty .empty)) (.node 1630924058 ⟨3,4,false,p535,b535⟩ (.node 1545157937 ⟨3,4,false,p342,b342⟩ .empty .empty) (.node 1716690179 ⟨3,4,false,p536,b536⟩ .empty .empty))))
theorem b200 : SubtreeBound4 4 4 false p200 :=
  checkPartition4_sound d200 _ _ _ _ (by decide +kernel)
noncomputable def p537 : PartialMachine 4 := unpackPartial4 1367801
noncomputable def d537 : SubtreeDB4 := (.node 1478933 ⟨3,3,false,p626,b626⟩ (.node 1432628 ⟨3,3,false,p574,b574⟩ (.node 1404845 ⟨3,3,false,p540,b540⟩ (.node 1395584 ⟨3,3,false,p539,b539⟩ (.node 1386323 ⟨3,3,false,p538,b538⟩ .empty .empty) .empty) (.node 1414106 ⟨3,4,false,p541,b541⟩ .empty .empty)) (.node 1451150 ⟨3,3,false,p576,b576⟩ (.node 1441889 ⟨3,3,false,p575,b575⟩ .empty .empty) (.node 1460411 ⟨3,4,false,p577,b577⟩ .empty .empty))) (.node 1525238 ⟨3,3,false,p726,b726⟩ (.node 1497455 ⟨3,3,false,p628,b628⟩ (.node 1488194 ⟨3,3,false,p627,b627⟩ .empty .empty) (.node 1506716 ⟨3,4,false,p629,b629⟩ .empty .empty)) (.node 1543760 ⟨3,3,false,p808,b808⟩ (.node 1534499 ⟨3,3,false,p727,b727⟩ .empty .empty) (.node 1553021 ⟨3,4,false,p809,b809⟩ .empty .empty))))
theorem b537 : SubtreeBound4 4 3 false p537 :=
  checkPartition4_sound d537 _ _ _ _ (by decide +kernel)
noncomputable def p940 : PartialMachine 4 := unpackPartial4 1367864
noncomputable def d940 : SubtreeDB4 := (.node 1030561316 ⟨3,4,false,p1141,b1141⟩ (.node 601730711 ⟨3,4,false,p1009,b1009⟩ (.node 344432348 ⟨3,4,false,p943,b943⟩ (.node 258666227 ⟨3,4,false,p942,b942⟩ (.node 172900106 ⟨3,4,false,p941,b941⟩ .empty .empty) .empty) (.node 430198469 ⟨3,4,false,p1008,b1008⟩ .empty .empty)) (.node 773262953 ⟨3,4,false,p1043,b1043⟩ (.node 687496832 ⟨3,4,false,p1010,b1010⟩ .empty .empty) (.node 859029074 ⟨3,4,false,p1092,b1092⟩ .empty .empty))) (.node 1459391921 ⟨3,4,false,p1257,b1257⟩ (.node 1202093558 ⟨3,4,false,p1255,b1255⟩ (.node 1116327437 ⟨3,4,false,p1254,b1254⟩ .empty .empty) (.node 1287859679 ⟨3,4,false,p1256,b1256⟩ .empty .empty)) (.node 1630924163 ⟨3,4,false,p1515,b1515⟩ (.node 1545158042 ⟨3,4,false,p1386,b1386⟩ .empty .empty) (.node 1716690284 ⟨3,4,false,p1612,b1612⟩ .empty .empty))))
theorem b940 : SubtreeBound4 4 4 false p940 :=
  checkPartition4_sound d940 _ _ _ _ (by decide +kernel)
noncomputable def p1710 : PartialMachine 4 := unpackPartial4 1367927
noncomputable def d1710 : SubtreeDB4 := (.node 50377139 ⟨3,3,false,p2215,b2215⟩ (.node 29956634 ⟨3,3,false,p2019,b2019⟩ (.node 17704331 ⟨3,3,false,p1793,b1793⟩ (.node 13620230 ⟨3,3,false,p1792,b1792⟩ (.node 9536129 ⟨3,3,false,p1711,b1711⟩ .empty .empty) .empty) (.node 21788432 ⟨3,4,false,p1874,b1874⟩ .empty .empty)) (.node 38124836 ⟨3,3,false,p2101,b2101⟩ (.node 34040735 ⟨3,3,false,p2020,b2020⟩ .empty .empty) (.node 42208937 ⟨3,4,false,p2102,b2102⟩ .empty .empty))) (.node 70797644 ⟨3,3,false,p2667,b2667⟩ (.node 58545341 ⟨3,3,false,p2377,b2377⟩ (.node 54461240 ⟨3,3,false,p2296,b2296⟩ .empty .empty) (.node 62629442 ⟨3,4,false,p2458,b2458⟩ .empty .empty)) (.node 78965846 ⟨3,3,false,p2749,b2749⟩ (.node 74881745 ⟨3,3,false,p2668,b2668⟩ .empty .empty) (.node 83049947 ⟨3,4,false,p2750,b2750⟩ .empty .empty))))
theorem b1710 : SubtreeBound4 4 3 false p1710 :=
  checkPartition4_sound d1710 _ _ _ _ (by decide +kernel)
noncomputable def p2896 : PartialMachine 4 := unpackPartial4 1367969
noncomputable def d2896 : SubtreeDB4 := (.node 1030561421 ⟨3,4,false,p3097,b3097⟩ (.node 601730816 ⟨3,4,false,p3093,b3093⟩ (.node 344432453 ⟨3,4,false,p2947,b2947⟩ (.node 258666332 ⟨3,4,false,p2898,b2898⟩ (.node 172900211 ⟨3,4,false,p2897,b2897⟩ .empty .empty) .empty) (.node 430198574 ⟨3,4,false,p3028,b3028⟩ .empty .empty)) (.node 773263058 ⟨3,4,false,p3095,b3095⟩ (.node 687496937 ⟨3,4,false,p3094,b3094⟩ .empty .empty) (.node 859029179 ⟨3,4,false,p3096,b3096⟩ .empty .empty))) (.node 1459392026 ⟨3,4,false,p3741,b3741⟩ (.node 1202093663 ⟨3,4,false,p3419,b3419⟩ (.node 1116327542 ⟨3,4,false,p3242,b3242⟩ .empty .empty) (.node 1287859784 ⟨3,4,false,p3596,b3596⟩ .empty .empty)) (.node 1630924268 ⟨3,4,false,p3951,b3951⟩ (.node 1545158147 ⟨3,4,false,p3742,b3742⟩ .empty .empty) (.node 1716690389 ⟨3,4,false,p3952,b3952⟩ .empty .empty))))
theorem b2896 : SubtreeBound4 4 4 false p2896 :=
  checkPartition4_sound d2896 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part054
