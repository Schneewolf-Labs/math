import SchneewolfMath.BusyBeaver.BB4.Part039Tree009
import SchneewolfMath.BusyBeaver.BB4.Part039Tree010
import SchneewolfMath.BusyBeaver.BB4.Part039Tree011
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part039
noncomputable def p2379 : PartialMachine 4 := unpackPartial4 1204657658
noncomputable def d2379 : SubtreeDB4 := (.node 1253666870 ⟨2,4,false,p2436,b2436⟩ (.node 1233246365 ⟨2,4,false,p2400,b2400⟩ (.node 1220994062 ⟨2,4,false,p2382,b2382⟩ (.node 1216909961 ⟨2,4,false,p2381,b2381⟩ (.node 1212825860 ⟨2,4,false,p2380,b2380⟩ .empty .empty) .empty) (.node 1225078163 ⟨2,4,false,p2383,b2383⟩ .empty .empty)) (.node 1241414567 ⟨2,4,false,p2418,b2418⟩ (.node 1237330466 ⟨2,4,false,p2417,b2417⟩ .empty .empty) (.node 1245498668 ⟨2,4,false,p2419,b2419⟩ .empty .empty))) (.node 1274087375 ⟨2,4,false,p2472,b2472⟩ (.node 1261835072 ⟨2,4,false,p2438,b2438⟩ (.node 1257750971 ⟨2,4,false,p2437,b2437⟩ .empty .empty) (.node 1265919173 ⟨2,4,false,p2455,b2455⟩ .empty .empty)) (.node 1282255577 ⟨2,4,false,p2506,b2506⟩ (.node 1278171476 ⟨2,4,false,p2489,b2489⟩ .empty .empty) (.node 1286339678 ⟨2,4,false,p2507,b2507⟩ .empty .empty))))
theorem b2379 : SubtreeBound4 3 4 false p2379 :=
  checkPartition4_sound d2379 _ _ _ _ (by decide +kernel)
noncomputable def p2524 : PartialMachine 4 := unpackPartial4 1290423779
noncomputable def d2524 : SubtreeDB4 := (.node 22903486271 ⟨2,4,false,p2565,b2565⟩ (.node 13898043566 ⟨2,4,false,p2529,b2529⟩ (.node 8494777943 ⟨2,4,false,p2527,b2527⟩ (.node 6693689402 ⟨2,4,false,p2526,b2526⟩ (.node 4892600861 ⟨2,4,false,p2525,b2525⟩ .empty .empty) .empty) (.node 10295866484 ⟨2,4,false,p2528,b2528⟩ .empty .empty)) (.node 17500220648 ⟨2,4,false,p2547,b2547⟩ (.node 15699132107 ⟨2,4,false,p2546,b2546⟩ .empty .empty) (.node 19301309189 ⟨2,4,false,p2564,b2564⟩ .empty .empty))) (.node 31908928976 ⟨2,4,false,p2585,b2585⟩ (.node 26505663353 ⟨2,4,false,p2567,b2567⟩ (.node 24704574812 ⟨2,4,false,p2566,b2566⟩ .empty .empty) (.node 28306751894 ⟨2,4,false,p2584,b2584⟩ .empty .empty)) (.node 35511106058 ⟨2,4,false,p2619,b2619⟩ (.node 33710017517 ⟨2,4,false,p2602,b2602⟩ .empty .empty) (.node 37312194599 ⟨2,4,false,p2636,b2636⟩ .empty .empty))))
theorem b2524 : SubtreeBound4 3 4 false p2524 :=
  checkPartition4_sound d2524 _ _ _ _ (by decide +kernel)
noncomputable def p2638 : PartialMachine 4 := unpackPartial4 1547722142
noncomputable def d2638 : SubtreeDB4 := (.node 1547722394 ⟨2,4,false,p2711,b2711⟩ (.node 1547722289 ⟨2,4,false,p2675,b2675⟩ (.node 1547722226 ⟨2,4,false,p2641,b2641⟩ (.node 1547722205 ⟨2,4,false,p2640,b2640⟩ (.node 1547722184 ⟨2,4,false,p2639,b2639⟩ .empty .empty) .empty) (.node 1547722247 ⟨2,4,false,p2658,b2658⟩ .empty .empty)) (.node 1547722331 ⟨2,4,false,p2677,b2677⟩ (.node 1547722310 ⟨2,4,false,p2676,b2676⟩ .empty .empty) (.node 1547722352 ⟨2,4,false,p2694,b2694⟩ .empty .empty))) (.node 1547722499 ⟨2,4,false,p2779,b2779⟩ (.node 1547722436 ⟨2,4,false,p2745,b2745⟩ (.node 1547722415 ⟨2,4,false,p2728,b2728⟩ .empty .empty) (.node 1547722457 ⟨2,4,false,p2762,b2762⟩ .empty .empty)) (.node 1547722541 ⟨2,4,false,p2797,b2797⟩ (.node 1547722520 ⟨2,4,false,p2780,b2780⟩ .empty .empty) (.node 1547722562 ⟨2,4,false,p2814,b2814⟩ .empty .empty))))
theorem b2638 : SubtreeBound4 3 4 false p2638 :=
  checkPartition4_sound d2638 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part039
