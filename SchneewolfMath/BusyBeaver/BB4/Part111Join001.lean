import SchneewolfMath.BusyBeaver.BB4.Part111Tree009
import SchneewolfMath.BusyBeaver.BB4.Part111Tree010
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part111
noncomputable def p2330 : PartialMachine 4 := unpackPartial4 1135187379
noncomputable def d2330 : SubtreeDB4 := (.node 1135298511 ⟨2,4,false,p2371,b2371⟩ (.node 1135252206 ⟨2,4,false,p2335,b2335⟩ (.node 1135224423 ⟨2,4,false,p2333,b2333⟩ (.node 1135215162 ⟨2,4,false,p2332,b2332⟩ (.node 1135205901 ⟨2,4,false,p2331,b2331⟩ .empty .empty) .empty) (.node 1135233684 ⟨2,4,false,p2334,b2334⟩ .empty .empty)) (.node 1135270728 ⟨2,4,false,p2353,b2353⟩ (.node 1135261467 ⟨2,4,false,p2352,b2352⟩ .empty .empty) (.node 1135279989 ⟨2,4,false,p2354,b2354⟩ .empty .empty))) (.node 1135344816 ⟨2,4,false,p2407,b2407⟩ (.node 1135317033 ⟨2,4,false,p2389,b2389⟩ (.node 1135307772 ⟨2,4,false,p2388,b2388⟩ .empty .empty) (.node 1135326294 ⟨2,4,false,p2406,b2406⟩ .empty .empty)) (.node 1135363338 ⟨2,4,false,p2425,b2425⟩ (.node 1135354077 ⟨2,4,false,p2424,b2424⟩ .empty .empty) (.node 1135372599 ⟨2,4,false,p2426,b2426⟩ .empty .empty))))
theorem b2330 : SubtreeBound4 3 4 false p2330 :=
  checkPartition4_sound d2330 _ _ _ _ (by decide +kernel)
noncomputable def p2444 : PartialMachine 4 := unpackPartial4 1306719621
noncomputable def d2444 : SubtreeDB4 := (.node 22919782113 ⟨2,4,false,p2485,b2485⟩ (.node 13914339408 ⟨2,4,false,p2449,b2449⟩ (.node 8511073785 ⟨2,4,false,p2447,b2447⟩ (.node 6709985244 ⟨2,4,false,p2446,b2446⟩ (.node 4908896703 ⟨2,4,false,p2445,b2445⟩ .empty .empty) .empty) (.node 10312162326 ⟨2,4,false,p2448,b2448⟩ .empty .empty)) (.node 17516516490 ⟨2,4,false,p2483,b2483⟩ (.node 15715427949 ⟨2,4,false,p2466,b2466⟩ .empty .empty) (.node 19317605031 ⟨2,4,false,p2484,b2484⟩ .empty .empty))) (.node 31925224818 ⟨2,4,false,p2505,b2505⟩ (.node 26521959195 ⟨2,4,false,p2503,b2503⟩ (.node 24720870654 ⟨2,4,false,p2502,b2502⟩ .empty .empty) (.node 28323047736 ⟨2,4,false,p2504,b2504⟩ .empty .empty)) (.node 35527401900 ⟨2,4,false,p2539,b2539⟩ (.node 33726313359 ⟨2,4,false,p2522,b2522⟩ .empty .empty) (.node 37328490441 ⟨2,4,false,p2540,b2540⟩ .empty .empty))))
theorem b2444 : SubtreeBound4 3 4 false p2444 :=
  checkPartition4_sound d2444 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part111
