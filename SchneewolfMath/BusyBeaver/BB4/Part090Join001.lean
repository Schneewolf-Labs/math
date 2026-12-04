import SchneewolfMath.BusyBeaver.BB4.Part090Tree009
import SchneewolfMath.BusyBeaver.BB4.Part090Tree010
import SchneewolfMath.BusyBeaver.BB4.Part090Tree011
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part090
noncomputable def p2346 : PartialMachine 4 := unpackPartial4 1118850282
noncomputable def d2346 : SubtreeDB4 := (.node 1118961414 ⟨2,4,false,p2419,b2419⟩ (.node 1118915109 ⟨2,4,false,p2383,b2383⟩ (.node 1118887326 ⟨2,4,false,p2365,b2365⟩ (.node 1118878065 ⟨2,4,false,p2364,b2364⟩ (.node 1118868804 ⟨2,4,false,p2347,b2347⟩ .empty .empty) .empty) (.node 1118896587 ⟨2,4,false,p2366,b2366⟩ .empty .empty)) (.node 1118933631 ⟨2,4,false,p2385,b2385⟩ (.node 1118924370 ⟨2,4,false,p2384,b2384⟩ .empty .empty) (.node 1118942892 ⟨2,4,false,p2402,b2402⟩ .empty .empty))) (.node 1119007719 ⟨2,4,false,p2487,b2487⟩ (.node 1118979936 ⟨2,4,false,p2453,b2453⟩ (.node 1118970675 ⟨2,4,false,p2436,b2436⟩ .empty .empty) (.node 1118989197 ⟨2,4,false,p2470,b2470⟩ .empty .empty)) (.node 1119026241 ⟨2,4,false,p2489,b2489⟩ (.node 1119016980 ⟨2,4,false,p2488,b2488⟩ .empty .empty) (.node 1119035502 ⟨2,4,false,p2506,b2506⟩ .empty .empty))))
theorem b2346 : SubtreeBound4 3 4 false p2346 :=
  checkPartition4_sound d2346 _ _ _ _ (by decide +kernel)
noncomputable def p2523 : PartialMachine 4 := unpackPartial4 1204616403
noncomputable def d2523 : SubtreeDB4 := (.node 1253625615 ⟨2,4,false,p2596,b2596⟩ (.node 1233205110 ⟨2,4,false,p2560,b2560⟩ (.node 1220952807 ⟨2,4,false,p2542,b2542⟩ (.node 1216868706 ⟨2,4,false,p2541,b2541⟩ (.node 1212784605 ⟨2,4,false,p2524,b2524⟩ .empty .empty) .empty) (.node 1225036908 ⟨2,4,false,p2543,b2543⟩ .empty .empty)) (.node 1241373312 ⟨2,4,false,p2578,b2578⟩ (.node 1237289211 ⟨2,4,false,p2561,b2561⟩ .empty .empty) (.node 1245457413 ⟨2,4,false,p2579,b2579⟩ .empty .empty))) (.node 1274046120 ⟨2,4,false,p2664,b2664⟩ (.node 1261793817 ⟨2,4,false,p2630,b2630⟩ (.node 1257709716 ⟨2,4,false,p2613,b2613⟩ .empty .empty) (.node 1265877918 ⟨2,4,false,p2647,b2647⟩ .empty .empty)) (.node 1282214322 ⟨2,4,false,p2682,b2682⟩ (.node 1278130221 ⟨2,4,false,p2665,b2665⟩ .empty .empty) (.node 1286298423 ⟨2,4,false,p2683,b2683⟩ .empty .empty))))
theorem b2523 : SubtreeBound4 3 4 false p2523 :=
  checkPartition4_sound d2523 _ _ _ _ (by decide +kernel)
noncomputable def p2700 : PartialMachine 4 := unpackPartial4 1290382524
noncomputable def d2700 : SubtreeDB4 := (.node 22903445016 ⟨2,4,false,p2741,b2741⟩ (.node 13898002311 ⟨2,4,false,p2705,b2705⟩ (.node 8494736688 ⟨2,4,false,p2703,b2703⟩ (.node 6693648147 ⟨2,4,false,p2702,b2702⟩ (.node 4892559606 ⟨2,4,false,p2701,b2701⟩ .empty .empty) .empty) (.node 10295825229 ⟨2,4,false,p2704,b2704⟩ .empty .empty)) (.node 17500179393 ⟨2,4,false,p2723,b2723⟩ (.node 15699090852 ⟨2,4,false,p2706,b2706⟩ .empty .empty) (.node 19301267934 ⟨2,4,false,p2740,b2740⟩ .empty .empty))) (.node 31908887721 ⟨2,4,false,p2793,b2793⟩ (.node 26505622098 ⟨2,4,false,p2775,b2775⟩ (.node 24704533557 ⟨2,4,false,p2758,b2758⟩ .empty .empty) (.node 28306710639 ⟨2,4,false,p2792,b2792⟩ .empty .empty)) (.node 35511064803 ⟨2,4,false,p2811,b2811⟩ (.node 33709976262 ⟨2,4,false,p2794,b2794⟩ .empty .empty) (.node 37312153344 ⟨2,4,false,p2828,b2828⟩ .empty .empty))))
theorem b2700 : SubtreeBound4 3 4 false p2700 :=
  checkPartition4_sound d2700 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part090
