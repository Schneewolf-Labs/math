import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c0M : Machine 4 := unpackMachine4 394245217
noncomputable def c0t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf002303bc0ec3c4cf100c303003c7cf1
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c0t⟩
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  decide +kernel
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 8266245217
noncomputable def c1t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc0030c00c300e000c000f13000b0003
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c1t⟩
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 2) c1t.values = true := by
  decide +kernel
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 9546245217
noncomputable def c2t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f00033000c3003300083002000c00031003c4300e
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c2t⟩
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 2) c2t.values = true := by
  decide +kernel
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 14666293217
noncomputable def c3tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1540df2700b75007c9c0bdd401f27015068000da000000000601506800018000014df0600055007c9c0
noncomputable def c3tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1be0ca040078114de00000000ca06f75237c9c0bdd40df2700055237c9c02dd48df27015068008dd0
noncomputable def c3tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 787324848576) c3tlll c3tllr
noncomputable def c3tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2aa0000f8d4b7bef93ba9bdefbe4eea4002ef93ba9016e3e4eea4b7b8f93ba9bdee3e4eea405bef93ba9
noncomputable def c3tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa0df14380550000302000a000143aea8011be352aa0006f8d6ea8001be352aa0046f8d4000229be3d
noncomputable def c3tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3206193102389) c3tlrl c3tlrr
noncomputable def c3tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 687422377) c3tll c3tlr
noncomputable def c3trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16e8df1538b7b837c54ebdee0df153af7b807c54e000b4df143805b807c54e2dee01f153805b837c54e
noncomputable def c3trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2dd4006e1caf7500038720154006e1caf7bd37c54ebdee8df153805bd37c54e2def4df1538b750003872
noncomputable def c3trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789103232334) c3trll c3trlr
noncomputable def c3trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbaa00001a3ef75229b8722a8c000100c055229b8720154046e1c8b75011b872bdd4046e1c8b75229b872
noncomputable def c3trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbaa00451bbeea800086ef2aa00451bbeea800006ef0154002286c0028114c2b2aa00001bbcaa800086ef
noncomputable def c3trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 36276119) c3trrl c3trrr
noncomputable def c3tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3261222467698) c3trl c3trr
noncomputable def c3t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 708297998) c3tl c3tr
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x14df11be037c00f88a6c08d801b022800200018000), (unpackWindows 10 3 5 0x2f7b96f7016f7540aa85eea2dd402a80028000), c3t⟩
theorem c3tlll_closed : every (GhostNGram.checkLocal c3M c3S 2) c3tlll.values = true := by
  decide +kernel
theorem c3tllr_closed : every (GhostNGram.checkLocal c3M c3S 2) c3tllr.values = true := by
  decide +kernel
theorem c3tll_closed : every (GhostNGram.checkLocal c3M c3S 2) c3tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 787324848576) c3tlll c3tllr (by decide +kernel) c3tlll_closed c3tllr_closed
theorem c3tlrl_closed : every (GhostNGram.checkLocal c3M c3S 2) c3tlrl.values = true := by
  decide +kernel
theorem c3tlrr_closed : every (GhostNGram.checkLocal c3M c3S 2) c3tlrr.values = true := by
  decide +kernel
theorem c3tlr_closed : every (GhostNGram.checkLocal c3M c3S 2) c3tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3206193102389) c3tlrl c3tlrr (by decide +kernel) c3tlrl_closed c3tlrr_closed
theorem c3tl_closed : every (GhostNGram.checkLocal c3M c3S 2) c3tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 687422377) c3tll c3tlr (by decide +kernel) c3tll_closed c3tlr_closed
theorem c3trll_closed : every (GhostNGram.checkLocal c3M c3S 2) c3trll.values = true := by
  decide +kernel
theorem c3trlr_closed : every (GhostNGram.checkLocal c3M c3S 2) c3trlr.values = true := by
  decide +kernel
theorem c3trl_closed : every (GhostNGram.checkLocal c3M c3S 2) c3trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789103232334) c3trll c3trlr (by decide +kernel) c3trll_closed c3trlr_closed
theorem c3trrl_closed : every (GhostNGram.checkLocal c3M c3S 2) c3trrl.values = true := by
  decide +kernel
theorem c3trrr_closed : every (GhostNGram.checkLocal c3M c3S 2) c3trrr.values = true := by
  decide +kernel
theorem c3trr_closed : every (GhostNGram.checkLocal c3M c3S 2) c3trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 36276119) c3trrl c3trrr (by decide +kernel) c3trrl_closed c3trrr_closed
theorem c3tr_closed : every (GhostNGram.checkLocal c3M c3S 2) c3tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3261222467698) c3trl c3trr (by decide +kernel) c3trl_closed c3trr_closed
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 2) c3t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 708297998) c3tl c3tr (by decide +kernel) c3tl_closed c3tr_closed
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 14666301217
noncomputable def c4tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x27380003d350000000ca04000533a2812ce0000f4d4b068008cd00000000060270680001809c1a00032800078114cd8
noncomputable def c4tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2ce60cea706739807a9c101660cea704059807a9c19ce000674d40580119d3500008a674f4b39807a9c1
noncomputable def c4tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 770946735413) c4tll c4tlr
noncomputable def c4trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16604661a8b39801986a9ce600661a8b39800386a000a8cea7040550000302000a000143a739800386a
noncomputable def c4trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1600451b9e73800006e72ce00021b9c0550008a1b2a8c000100e738000068f00008a59e5c0028114b2b
noncomputable def c4tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 707369066) c4trl c4trr
noncomputable def c4t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2695498017217) c4tl c4tr
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x8a6408c8019022800200018000), (unpackWindows 9 3 5 0x4e732ce602ce7381670016002a80028000), c4t⟩
theorem c4tll_closed : every (GhostNGram.checkLocal c4M c4S 2) c4tll.values = true := by
  decide +kernel
theorem c4tlr_closed : every (GhostNGram.checkLocal c4M c4S 2) c4tlr.values = true := by
  decide +kernel
theorem c4tl_closed : every (GhostNGram.checkLocal c4M c4S 2) c4tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 770946735413) c4tll c4tlr (by decide +kernel) c4tll_closed c4tlr_closed
theorem c4trl_closed : every (GhostNGram.checkLocal c4M c4S 2) c4trl.values = true := by
  decide +kernel
theorem c4trr_closed : every (GhostNGram.checkLocal c4M c4S 2) c4trr.values = true := by
  decide +kernel
theorem c4tr_closed : every (GhostNGram.checkLocal c4M c4S 2) c4tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 707369066) c4trl c4trr (by decide +kernel) c4trl_closed c4trr_closed
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 2) c4t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2695498017217) c4tl c4tr (by decide +kernel) c4tl_closed c4tr_closed
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 14666309217
noncomputable def c5tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf038000300c08c3020c03800cd300083c30000c03030003c4cc02
noncomputable def c5tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc030c003fc0c0cc3030030ccc030f00c0c033000c3003c300c0303
noncomputable def c5t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196611) c5tl c5tr
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c5t⟩
theorem c5tl_closed : every (GhostNGram.checkLocal c5M c5S 2) c5tl.values = true := by
  decide +kernel
theorem c5tr_closed : every (GhostNGram.checkLocal c5M c5S 2) c5tr.values = true := by
  decide +kernel
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 2) c5t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196611) c5tl c5tr (by decide +kernel) c5tl_closed c5tr_closed
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 14666373217
noncomputable def c6tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2a9c04415594e50008b425395884ad28002c2bb50e01540000c08002800050e000b2aed4380002215db50000000ca040005763281001a0442b20000000018000010aec6000004abb180001b094ab200004a55db5
noncomputable def c6tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x5395886216dcab4310c4b5394006216c055621293b2a9d0c424ac002c25292b72ac0c4312c002811092b0154002206dcab0000c2300008849a5c055221576e01552955db8aa3000040300012949a5caa7031092b
noncomputable def c6t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732093031766) c6tl c6tr
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x4abb8577886000c4a55442b094b1094310062004400040000), (unpackWindows 5 3 5 0x154e539402a80028000), c6t⟩
theorem c6tl_closed : every (GhostNGram.checkLocal c6M c6S 2) c6tl.values = true := by
  decide +kernel
theorem c6tr_closed : every (GhostNGram.checkLocal c6M c6S 2) c6tr.values = true := by
  decide +kernel
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 2) c6t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732093031766) c6tl c6tr (by decide +kernel) c6tl_closed c6tr_closed
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 14666381217
noncomputable def c7tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f100c0c30f0c30f1
noncomputable def c7tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30023ff7ffd00083fdc3f4cfdf3f73fd
noncomputable def c7tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c7tll c7tlr
noncomputable def c7trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcef3383cecf3b0cec038c0e0338cce
noncomputable def c7trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ff03f30ffc03000f003300c03f
noncomputable def c7tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c7trl c7trr
noncomputable def c7t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c7tl c7tr
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c7t⟩
theorem c7tll_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tll.values = true := by
  decide +kernel
theorem c7tlr_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tlr.values = true := by
  decide +kernel
theorem c7tl_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c7tll c7tlr (by decide +kernel) c7tll_closed c7tlr_closed
theorem c7trl_closed : every (GhostNGram.checkLocal c7M c7S 1) c7trl.values = true := by
  decide +kernel
theorem c7trr_closed : every (GhostNGram.checkLocal c7M c7S 1) c7trr.values = true := by
  decide +kernel
theorem c7tr_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c7trl c7trr (by decide +kernel) c7trl_closed c7trr_closed
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c7tl c7tr (by decide +kernel) c7tl_closed c7tr_closed
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 14666397217
noncomputable def c8tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf000333c08300e0f03800fd300083c30000c03030003c4cc02
noncomputable def c8tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303c3000ff0f0333c0c03c33300c3c030c00c0c03c300c0f03
noncomputable def c8t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49155) c8tl c8tr
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c8t⟩
theorem c8tl_closed : every (GhostNGram.checkLocal c8M c8S 2) c8tl.values = true := by
  decide +kernel
theorem c8tr_closed : every (GhostNGram.checkLocal c8M c8S 2) c8tr.values = true := by
  decide +kernel
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 2) c8t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49155) c8tl c8tr (by decide +kernel) c8tl_closed c8tr_closed
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 21066245217
noncomputable def c9tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5521d0b3601554742cd8002800050e000ae835438002c20d50e0000000ca0400041a3281000000006000003a0d180000108346000550000302
noncomputable def c9tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1540021c6caa3000040300008741a5c0003a106972aad4a3a508aab21d09422aac043a508aab228e9422aacea3a508aab51d0942
noncomputable def c9tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22877899574) c9tll c9tlr
noncomputable def c9trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x55a48a3a90d5693a94a3b55a54a528ed569010ea4355a487528ed56951d4a3b000b47420ad5690008a3b55a404528ed5692294a3b
noncomputable def c9trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1554a3a16caab529474b01548a3a16c0553a8e85b2aad4751d2caab229474b55a54a3a90caab011474b2aac8751d2caab3a9474b
noncomputable def c9tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1471356136003) c9trl c9trr
noncomputable def c9t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672196651) c9tl c9tr
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x529475288a528ea21d40228e8428e821d0a51cea39147010e841ae8340040000), (unpackWindows 4 3 5 0x2aac02a80028000), c9t⟩
theorem c9tll_closed : every (GhostNGram.checkLocal c9M c9S 2) c9tll.values = true := by
  decide +kernel
theorem c9tlr_closed : every (GhostNGram.checkLocal c9M c9S 2) c9tlr.values = true := by
  decide +kernel
theorem c9tl_closed : every (GhostNGram.checkLocal c9M c9S 2) c9tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22877899574) c9tll c9tlr (by decide +kernel) c9tll_closed c9tlr_closed
theorem c9trl_closed : every (GhostNGram.checkLocal c9M c9S 2) c9trl.values = true := by
  decide +kernel
theorem c9trr_closed : every (GhostNGram.checkLocal c9M c9S 2) c9trr.values = true := by
  decide +kernel
theorem c9tr_closed : every (GhostNGram.checkLocal c9M c9S 2) c9tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1471356136003) c9trl c9trr (by decide +kernel) c9trl_closed c9trr_closed
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 2) c9t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672196651) c9tl c9tr (by decide +kernel) c9tl_closed c9tr_closed
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 22346245217
noncomputable def c10t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc0030c00c300e000c000f13000b0003
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c10t⟩
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 2) c10t.values = true := by
  decide +kernel
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 714253537
noncomputable def c11tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc70f10fc73f1c3c003c00c0c3003c00f1
noncomputable def c11tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333038ccef33b00203370cd000b00e
noncomputable def c11t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c11tl c11tr
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c11t⟩
theorem c11tl_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tl.values = true := by
  decide +kernel
theorem c11tr_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tr.values = true := by
  decide +kernel
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c11tl c11tr (by decide +kernel) c11tl_closed c11tr_closed
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 21194277217
noncomputable def c12tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1c3c00f100c0c3003c30f1
noncomputable def c12tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333bcce00cf00ec334002c008c0e
noncomputable def c12t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c12tl c12tr
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c12t⟩
theorem c12tl_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tl.values = true := by
  decide +kernel
theorem c12tr_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tr.values = true := by
  decide +kernel
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c12tl c12tr (by decide +kernel) c12tl_closed c12tr_closed
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 1994293217
noncomputable def c13tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3c73cf1333c40cf1c33c7ccf1003c4c330f0cc00330000c03030c0cc300f1
noncomputable def c13tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30033c003cf30e0cc3b330efcc38c0c2f030b00cdff3c400cd30008300e
noncomputable def c13t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c13tl c13tr
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c13t⟩
theorem c13tl_closed : every (GhostNGram.checkLocal c13M c13S 2) c13tl.values = true := by
  decide +kernel
theorem c13tr_closed : every (GhostNGram.checkLocal c13M c13S 2) c13tr.values = true := by
  decide +kernel
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 2) c13t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c13tl c13tr (by decide +kernel) c13tl_closed c13tr_closed
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 3274293217
noncomputable def c14tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15260000281645401eaa62ea96aaeeb0caa5aabbac24c2807aa9800000000600a64800018051920000600055007aa98
noncomputable def c14tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2e555776f264c88f55ca955d55776f262a30003d2554983d55c558530003d252a8c000f4940028f55ca9
noncomputable def c14tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c14tll c14tlr
noncomputable def c14trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x191c807a556932200014395750f5593a017201e955991500003025498000e3a64c2800030201540000c08002800050e
noncomputable def c14trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbaa401e995e2a30000483caa4000183d85300004838e54000e5aaeabeaae576caafaab95d8aa30000483
noncomputable def c14tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 795911141738) c14trl c14trr
noncomputable def c14t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2445268605897) c14tl c14tr
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x7a1eabaab80018000), (unpackWindows 19 3 5 0xc8e405ce557baaf954aea9499154991ca8b952aea645402aa2a31546614d26140028000), c14t⟩
theorem c14tll_closed : every (GhostNGram.checkLocal c14M c14S 2) c14tll.values = true := by
  decide +kernel
theorem c14tlr_closed : every (GhostNGram.checkLocal c14M c14S 2) c14tlr.values = true := by
  decide +kernel
theorem c14tl_closed : every (GhostNGram.checkLocal c14M c14S 2) c14tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c14tll c14tlr (by decide +kernel) c14tll_closed c14tlr_closed
theorem c14trl_closed : every (GhostNGram.checkLocal c14M c14S 2) c14trl.values = true := by
  decide +kernel
theorem c14trr_closed : every (GhostNGram.checkLocal c14M c14S 2) c14trr.values = true := by
  decide +kernel
theorem c14tr_closed : every (GhostNGram.checkLocal c14M c14S 2) c14tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 795911141738) c14trl c14trr (by decide +kernel) c14trl_closed c14trr_closed
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 2) c14t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2445268605897) c14tl c14tr (by decide +kernel) c14tl_closed c14tr_closed
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 4554293217
noncomputable def c15tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcf10f3c73cf1333c40cf1c33c7ccf1003c4c330f0cc00330000c03030c0cc300f1
noncomputable def c15tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00cf000ffcc3b330e3cc3800330c038c0c2f030800020033700cd30008330e
noncomputable def c15t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c15tl c15tr
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c15t⟩
theorem c15tl_closed : every (GhostNGram.checkLocal c15M c15S 2) c15tl.values = true := by
  decide +kernel
theorem c15tr_closed : every (GhostNGram.checkLocal c15M c15S 2) c15tr.values = true := by
  decide +kernel
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 2) c15t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c15tl c15tr (by decide +kernel) c15tl_closed c15tr_closed
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 5834293217
noncomputable def c16tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3c73cf1333c40cf1c33c7ccf1003c4c330f0cc00330000c03030c0cc300f1
noncomputable def c16tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00cf000ffcc3b330e3cc3800330c038c0c2f030b00cdff3c400cd30008330e
noncomputable def c16t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c16tl c16tr
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c16t⟩
theorem c16tl_closed : every (GhostNGram.checkLocal c16M c16S 2) c16tl.values = true := by
  decide +kernel
theorem c16tr_closed : every (GhostNGram.checkLocal c16M c16S 2) c16tr.values = true := by
  decide +kernel
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 2) c16t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c16tl c16tr (by decide +kernel) c16tl_closed c16tr_closed
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 8394293217
noncomputable def c17tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1c0cc0c330f0cc03030000c0c030f00c00330
noncomputable def c17tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33c70cf1333c7f0f10c3c730f13c3c40cf1
noncomputable def c17tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c17tll c17tlr
noncomputable def c17trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0c23000bc0023030800cdcf3c4fcf1ff3c700cd
noncomputable def c17trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc003ff30ec00cf330e3c03bf00e0cc38f30e
noncomputable def c17tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c17trl c17trr
noncomputable def c17t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c17tl c17tr
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c17t⟩
theorem c17tll_closed : every (GhostNGram.checkLocal c17M c17S 2) c17tll.values = true := by
  decide +kernel
theorem c17tlr_closed : every (GhostNGram.checkLocal c17M c17S 2) c17tlr.values = true := by
  decide +kernel
theorem c17tl_closed : every (GhostNGram.checkLocal c17M c17S 2) c17tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c17tll c17tlr (by decide +kernel) c17tll_closed c17tlr_closed
theorem c17trl_closed : every (GhostNGram.checkLocal c17M c17S 2) c17trl.values = true := by
  decide +kernel
theorem c17trr_closed : every (GhostNGram.checkLocal c17M c17S 2) c17trr.values = true := by
  decide +kernel
theorem c17tr_closed : every (GhostNGram.checkLocal c17M c17S 2) c17tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c17trl c17trr (by decide +kernel) c17trl_closed c17trr_closed
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 2) c17t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c17tl c17tr (by decide +kernel) c17tl_closed c17tr_closed
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 10954293217
noncomputable def c18tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3c73cf1333c40cf1c33c7ccf1003c4c330f0cc00330000c03030c0cc300f1
noncomputable def c18tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00cf000f3cc38330eccc3bf30ef030bc0023030b00cdff3c400cd30008300e
noncomputable def c18t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c18tl c18tr
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c18t⟩
theorem c18tl_closed : every (GhostNGram.checkLocal c18M c18S 2) c18tl.values = true := by
  decide +kernel
theorem c18tr_closed : every (GhostNGram.checkLocal c18M c18S 2) c18tr.values = true := by
  decide +kernel
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 2) c18t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c18tl c18tr (by decide +kernel) c18tl_closed c18tr_closed
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 14794293217
noncomputable def c19tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3c73cf1333c40cf1c33c7ccf1003c4c330f0cc00330000c03030c0cc300f1
noncomputable def c19tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30033c00fcf30e0cc3b330efcc38c0c2f030b00cdff3c400cd30008300e
noncomputable def c19t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c19tl c19tr
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c19t⟩
theorem c19tl_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tl.values = true := by
  decide +kernel
theorem c19tr_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tr.values = true := by
  decide +kernel
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 2) c19t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c19tl c19tr (by decide +kernel) c19tl_closed c19tr_closed
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 17354293217
noncomputable def c20tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x27355a368b8539b68da2e1ae6d2368b89cd548da2e14e6d2368b82cd568da2e14e680748986b9a01d2261a648000180000000006014648000180015401d2260b3552368b8
noncomputable def c20tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x735d1b46cd405500003029a9c3a46cd5cd70e91b359a9d1b46cd4059c6d19a92ce71b466a5cd30003a250000000ca04aa30003a25000a3a466a6739c6d19a9
noncomputable def c20tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1848675363000) c20tll c20tlr
noncomputable def c20trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x14e68e9175a6b9a3a45d69ae680037522cd4000dd494e680037529cd43a45d6a739d2365462ce768d951805980745466b9a0000c08002800050e2ce748d951a739da36546
noncomputable def c20trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9a9d68d9b1dcd75a366c7735c01d1b1e6a752366c7735d48d9b1e6a7000068f735c0001a3caa30000483539b1b45d69ae6c6d175a734c000120e6a700746c7
noncomputable def c20tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2694360930138) c20trl c20trr
noncomputable def c20t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1436263908098) c20tl c20tr
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x168da91b00748da23a440018000), (unpackWindows 14 3 5 0x273996730166e6ba6a735cd539b39a8b3500aa734c55180028000), c20t⟩
theorem c20tll_closed : every (GhostNGram.checkLocal c20M c20S 2) c20tll.values = true := by
  decide +kernel
theorem c20tlr_closed : every (GhostNGram.checkLocal c20M c20S 2) c20tlr.values = true := by
  decide +kernel
theorem c20tl_closed : every (GhostNGram.checkLocal c20M c20S 2) c20tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1848675363000) c20tll c20tlr (by decide +kernel) c20tll_closed c20tlr_closed
theorem c20trl_closed : every (GhostNGram.checkLocal c20M c20S 2) c20trl.values = true := by
  decide +kernel
theorem c20trr_closed : every (GhostNGram.checkLocal c20M c20S 2) c20trr.values = true := by
  decide +kernel
theorem c20tr_closed : every (GhostNGram.checkLocal c20M c20S 2) c20tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2694360930138) c20trl c20trr (by decide +kernel) c20trl_closed c20trr_closed
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 2) c20t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1436263908098) c20tl c20tr (by decide +kernel) c20tl_closed c20tr_closed
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 21194293217
noncomputable def c21tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1f0cc0c0f0f03c30330000c0303000cc0c330
noncomputable def c21tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f1cf3c4fcf1ff3c7ccf1033c70cf1333c43cf1
noncomputable def c21tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c21tll c21tlr
noncomputable def c21trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c00e30008c0c2f030b00cd3cfc7f3f1003370002
noncomputable def c21trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003ffc3380033c00cff30e0cc3b330e3cc38f0ce
noncomputable def c21tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c21trl c21trr
noncomputable def c21t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c21tl c21tr
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c21t⟩
theorem c21tll_closed : every (GhostNGram.checkLocal c21M c21S 2) c21tll.values = true := by
  decide +kernel
theorem c21tlr_closed : every (GhostNGram.checkLocal c21M c21S 2) c21tlr.values = true := by
  decide +kernel
theorem c21tl_closed : every (GhostNGram.checkLocal c21M c21S 2) c21tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c21tll c21tlr (by decide +kernel) c21tll_closed c21tlr_closed
theorem c21trl_closed : every (GhostNGram.checkLocal c21M c21S 2) c21trl.values = true := by
  decide +kernel
theorem c21trr_closed : every (GhostNGram.checkLocal c21M c21S 2) c21trr.values = true := by
  decide +kernel
theorem c21tr_closed : every (GhostNGram.checkLocal c21M c21S 2) c21tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c21trl c21trr (by decide +kernel) c21trl_closed c21trr_closed
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 2) c21t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c21tl c21tr (by decide +kernel) c21tl_closed c21tr_closed
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 22474293217
noncomputable def c22tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf1333c7ccf1033c4c0f1f03c70cf1003c4c330f0cc00330000c03030c0cc300f1
noncomputable def c22tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3003ffcc3b0033ccc3b300e0cc38f30ef0308c0023030800cd3f3c7fcf1c0334300e
noncomputable def c22t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212209) c22tl c22tr
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c22t⟩
theorem c22tl_closed : every (GhostNGram.checkLocal c22M c22S 2) c22tl.values = true := by
  decide +kernel
theorem c22tr_closed : every (GhostNGram.checkLocal c22M c22S 2) c22tr.values = true := by
  decide +kernel
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 2) c22t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212209) c22tl c22tr (by decide +kernel) c22tl_closed c22tr_closed
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 23754293217
noncomputable def c23tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3c73cf1333c40cf1c33c7ccf1003c4c330f0cc00330000c03030c0cc300f1
noncomputable def c23tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30033c00fcf30e0cc3b330efcc38c0c2f030b00cdff3c400cd30008300e
noncomputable def c23t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c23tl c23tr
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c23t⟩
theorem c23tl_closed : every (GhostNGram.checkLocal c23M c23S 2) c23tl.values = true := by
  decide +kernel
theorem c23tr_closed : every (GhostNGram.checkLocal c23M c23S 2) c23tr.values = true := by
  decide +kernel
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 2) c23t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c23tl c23tr (by decide +kernel) c23tl_closed c23tr_closed
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 1994301217
noncomputable def c24t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03cc0e00cccc2c337002f30b0f1fcc40f1ccc403030c03313cc40cd
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c24t⟩
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  decide +kernel
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 3274301217
noncomputable def c25tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13cc7f3103c433100c0c3000c7331
noncomputable def c25tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3038033c0cccc2c337002300bcc2
noncomputable def c25t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c25tl c25tr
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c25t⟩
theorem c25tl_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tl.values = true := by
  decide +kernel
theorem c25tr_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tr.values = true := by
  decide +kernel
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c25tl c25tr (by decide +kernel) c25tl_closed c25tr_closed
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 4554301217
noncomputable def c26tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7f3103c733100c0c300cc4f31
noncomputable def c26tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cc0e00cccc2c334002c00bcc2
noncomputable def c26t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c26tl c26tr
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c26t⟩
theorem c26tl_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tl.values = true := by
  decide +kernel
theorem c26tr_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tr.values = true := by
  decide +kernel
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 1) c26t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c26tl c26tr (by decide +kernel) c26tl_closed c26tr_closed
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 5834301217
noncomputable def c27t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03cc0e00cccc2c337002f30b0f1fcc40f1ccc403030c03313cc40cd
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c27t⟩
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 1) c27t.values = true := by
  decide +kernel
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 9674301217
noncomputable def c28tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4f31fcc40f1f0c433100c0c3030c7331
noncomputable def c28tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3038033c0cccc2c337002f00bcc2
noncomputable def c28t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c28tl c28tr
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c28t⟩
theorem c28tl_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tl.values = true := by
  decide +kernel
theorem c28tr_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tr.values = true := by
  decide +kernel
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c28tl c28tr (by decide +kernel) c28tl_closed c28tr_closed
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 10954301217
noncomputable def c29tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdfcc40f1c3c733100c0c300cc4f31
noncomputable def c29tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3038033c0cccc2c008c02f00bcc2
noncomputable def c29t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c29tl c29tr
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c29t⟩
theorem c29tl_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tl.values = true := by
  decide +kernel
theorem c29tr_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tr.values = true := by
  decide +kernel
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c29tl c29tr (by decide +kernel) c29tl_closed c29tr_closed
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 14794301217
noncomputable def c30t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcc0e00cccc2c337002f30b0f1fcc40f1ccc403030c03313cc40cd
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c30t⟩
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 1) c30t.values = true := by
  decide +kernel
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 16074301217
noncomputable def c31tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13cc7f3103c433100c0c3030c7331
noncomputable def c31tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3038033c0cccc2c337002f00bcc2
noncomputable def c31t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c31tl c31tr
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c31t⟩
theorem c31tl_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tl.values = true := by
  decide +kernel
theorem c31tr_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tr.values = true := by
  decide +kernel
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c31tl c31tr (by decide +kernel) c31tl_closed c31tr_closed
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 17354301217
noncomputable def c32tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdfcc40f1c3c733100c0c300cc4f31
noncomputable def c32tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fc033c0cfcc2c008c023308c0e
noncomputable def c32t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c32tl c32tr
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c32t⟩
theorem c32tl_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tl.values = true := by
  decide +kernel
theorem c32tr_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tr.values = true := by
  decide +kernel
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c32tl c32tr (by decide +kernel) c32tl_closed c32tr_closed
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 22474301217
noncomputable def c33tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1fcc40f1c3c733100c0c300cc4f31
noncomputable def c33tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f303bc0e00cccc203370cdc00bcc2
noncomputable def c33t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c33tl c33tr
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c33t⟩
theorem c33tl_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tl.values = true := by
  decide +kernel
theorem c33tr_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tr.values = true := by
  decide +kernel
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c33tl c33tr (by decide +kernel) c33tl_closed c33tr_closed
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 23754301217
noncomputable def c34t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcc0e00cccc2c337002f30b0f1fcc40f1ccc403030c03313cc40cd
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c34t⟩
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  decide +kernel
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 714309237
noncomputable def c35tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc334cf1f3c40cd30300f100c303030c30f1
noncomputable def c35tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3f03803303cff020c0b3023c08c0e
noncomputable def c35t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c35tl c35tr
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c35t⟩
theorem c35tl_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tl.values = true := by
  decide +kernel
theorem c35tr_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tr.values = true := by
  decide +kernel
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c35tl c35tr (by decide +kernel) c35tl_closed c35tr_closed
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 714309257
noncomputable def c36tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002c3c40cdc33703100c0c3030300f1
noncomputable def c36tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303ccc0e0c0b3023c08033
noncomputable def c36t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c36tl c36tr
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c36t⟩
theorem c36tl_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tl.values = true := by
  decide +kernel
theorem c36tr_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tr.values = true := by
  decide +kernel
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c36tl c36tr (by decide +kernel) c36tl_closed c36tr_closed
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 714309277
noncomputable def c37t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f300cc0f33c08302cc08c0ec3370f10334c0c00c0c3003c7002
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c37t⟩
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  decide +kernel
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 714309297
noncomputable def c38t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303ccc0ecc08f0200cf00203370cd03c403030c0c0cc3c4302
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c38t⟩
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  decide +kernel
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 714309337
noncomputable def c39tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f10c3c730f1303c400f1c03c7c0f1c0030303000030c030000c30030f00c0300c
noncomputable def c39tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300f3c00cc00f33c038300ecc03bf00e30c080302c0c08c0020033700cdf000bc302
noncomputable def c39t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c39tl c39tr
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c39t⟩
theorem c39tl_closed : every (GhostNGram.checkLocal c39M c39S 2) c39tl.values = true := by
  decide +kernel
theorem c39tr_closed : every (GhostNGram.checkLocal c39M c39S 2) c39tr.values = true := by
  decide +kernel
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 2) c39t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c39tl c39tr (by decide +kernel) c39tl_closed c39tr_closed
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 714309357
noncomputable def c40tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xb00d03370cd03c70f100c0c30303000d
noncomputable def c40tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303ccf023008302cc08c0e
noncomputable def c40t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c40tl c40tr
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c40t⟩
theorem c40tl_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tl.values = true := by
  decide +kernel
theorem c40tr_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tr.values = true := by
  decide +kernel
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c40tl c40tr (by decide +kernel) c40tl_closed c40tr_closed
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 714309377
noncomputable def c41tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300203370cd00080f100c0c3030330f1
noncomputable def c41tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc03303cf00ecc08f020038c0e
noncomputable def c41t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c41tl c41tr
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c41t⟩
theorem c41tl_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tl.values = true := by
  decide +kernel
theorem c41tr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tr.values = true := by
  decide +kernel
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c41tl c41tr (by decide +kernel) c41tl_closed c41tr_closed
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 714309457
noncomputable def c42tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002c3c40cdc337c3100c0c3030f00f1
noncomputable def c42tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303cff020c0b3023c08c0e
noncomputable def c42t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c42tl c42tr
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c42t⟩
theorem c42tl_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tl.values = true := by
  decide +kernel
theorem c42tr_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tr.values = true := by
  decide +kernel
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c42tl c42tr (by decide +kernel) c42tl_closed c42tr_closed
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 714309477
noncomputable def c43tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0203370cdc0080f100c0c3030f30f1
noncomputable def c43tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303ccc0ecc08f02fc08033
noncomputable def c43t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c43tl c43tr
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c43t⟩
theorem c43tl_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tl.values = true := by
  decide +kernel
theorem c43tr_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tr.values = true := by
  decide +kernel
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c43tl c43tr (by decide +kernel) c43tl_closed c43tr_closed
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 714309537
noncomputable def c44tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300fcf0fc0303c003f303f0000c0303000fc0c3f0
noncomputable def c44tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff10ffc73ff13ffc4cff1c03c40ff1c3fc7cff1
noncomputable def c44tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c44tll c44tlr
noncomputable def c44trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300e30c0bc302c00380302c033400023000b0302
noncomputable def c44trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f3000cf0033003ccf3cef033833ceccf3bf3ce
noncomputable def c44tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c44trl c44trr
noncomputable def c44t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c44tl c44tr
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c44t⟩
theorem c44tll_closed : every (GhostNGram.checkLocal c44M c44S 2) c44tll.values = true := by
  decide +kernel
theorem c44tlr_closed : every (GhostNGram.checkLocal c44M c44S 2) c44tlr.values = true := by
  decide +kernel
theorem c44tl_closed : every (GhostNGram.checkLocal c44M c44S 2) c44tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c44tll c44tlr (by decide +kernel) c44tll_closed c44tlr_closed
theorem c44trl_closed : every (GhostNGram.checkLocal c44M c44S 2) c44trl.values = true := by
  decide +kernel
theorem c44trr_closed : every (GhostNGram.checkLocal c44M c44S 2) c44trr.values = true := by
  decide +kernel
theorem c44tr_closed : every (GhostNGram.checkLocal c44M c44S 2) c44tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c44trl c44trr (by decide +kernel) c44trl_closed c44trr_closed
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 2) c44t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c44tl c44tr (by decide +kernel) c44tl_closed c44tr_closed
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 714309557
noncomputable def c45t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f300cc0f33c08302cc08c0ec3370f10334c3c00c0c3003c7002
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c45t⟩
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  decide +kernel
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 714309577
noncomputable def c46tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300203370cd00080f100c0c3030f30f1
noncomputable def c46tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3c33803303ccc0ecc08f0200380ce
noncomputable def c46t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c46tl c46tr
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c46t⟩
theorem c46tl_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tl.values = true := by
  decide +kernel
theorem c46tr_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tr.values = true := by
  decide +kernel
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c46tl c46tr (by decide +kernel) c46tl_closed c46tr_closed
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 1994317217
noncomputable def c47tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03fc0cf000c0c3003c3cf0
noncomputable def c47tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f343cdcf340cdc3c43f1cfc70cd
noncomputable def c47tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c47tll c47tlr
noncomputable def c47tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3cf330c3c3333f38033cccc3cec338cce303b002003b00e033b3ce
noncomputable def c47t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c47tl c47tr
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c47t⟩
theorem c47tll_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tll.values = true := by
  decide +kernel
theorem c47tlr_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tlr.values = true := by
  decide +kernel
theorem c47tl_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c47tll c47tlr (by decide +kernel) c47tll_closed c47tlr_closed
theorem c47tr_closed : every (GhostNGram.checkLocal c47M c47S 1) c47tr.values = true := by
  decide +kernel
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c47tl c47tr (by decide +kernel) c47tl_closed c47tr_closed
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 3274317217
noncomputable def c48tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x2cf34fcdc3343f103343cd03c4ff0ffc0cf000c0c30f3c30f1
noncomputable def c48tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330f3ccc30f0cccfce00cf3330f3b0ce3338c0e003b00e033b3ce
noncomputable def c48t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c48tl c48tr
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c48t⟩
theorem c48tl_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tl.values = true := by
  decide +kernel
theorem c48tr_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tr.values = true := by
  decide +kernel
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 1) c48t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c48tl c48tr (by decide +kernel) c48tl_closed c48tr_closed
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 4554317217
noncomputable def c49tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30023f340020f340cdc3373cd03c4ff0ffc0cf000c0c30f3c30f1
noncomputable def c49tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0c3cf33003f30f0ccc3ce00ccc0e0f0800e033b333
noncomputable def c49t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c49tl c49tr
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c49t⟩
theorem c49tl_closed : every (GhostNGram.checkLocal c49M c49S 1) c49tl.values = true := by
  decide +kernel
theorem c49tr_closed : every (GhostNGram.checkLocal c49M c49S 1) c49tr.values = true := by
  decide +kernel
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 1) c49t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c49tl c49tr (by decide +kernel) c49tl_closed c49tr_closed
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 10954317217
noncomputable def c50tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff0ccfc0f3f00ffc330f0000c030300c3c033f0
noncomputable def c50tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3703cd30f3700cd003c700f10033403cd
noncomputable def c50tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c50tll c50tlr
noncomputable def c50trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00cccc020c0380c0233f343fcd3000b0c02
noncomputable def c50trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c3c3f3303c3f0f33c0cccc33303ccccf33
noncomputable def c50tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 819) c50trl c50trr
noncomputable def c50t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200653) c50tl c50tr
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xccc00), c50t⟩
theorem c50tll_closed : every (GhostNGram.checkLocal c50M c50S 2) c50tll.values = true := by
  decide +kernel
theorem c50tlr_closed : every (GhostNGram.checkLocal c50M c50S 2) c50tlr.values = true := by
  decide +kernel
theorem c50tl_closed : every (GhostNGram.checkLocal c50M c50S 2) c50tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c50tll c50tlr (by decide +kernel) c50tll_closed c50tlr_closed
theorem c50trl_closed : every (GhostNGram.checkLocal c50M c50S 2) c50trl.values = true := by
  decide +kernel
theorem c50trr_closed : every (GhostNGram.checkLocal c50M c50S 2) c50trr.values = true := by
  decide +kernel
theorem c50tr_closed : every (GhostNGram.checkLocal c50M c50S 2) c50tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 819) c50trl c50trr (by decide +kernel) c50trl_closed c50trr_closed
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 2) c50t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200653) c50tl c50tr (by decide +kernel) c50tl_closed c50tr_closed
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 16074317217
noncomputable def c51tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1ffc00f1c3c7cf000c0c3033c0ff0
noncomputable def c51tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2cf34fcdff370cd3fc7ff103343cd
noncomputable def c51tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c51tll c51tlr
noncomputable def c51trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cec33bcce0f3bc0e003b00e30380ce
noncomputable def c51trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfcf3300cc333cccff33
noncomputable def c51tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c51trl c51trr
noncomputable def c51t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c51tl c51tr
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c51t⟩
theorem c51tll_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tll.values = true := by
  decide +kernel
theorem c51tlr_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tlr.values = true := by
  decide +kernel
theorem c51tl_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c51tll c51tlr (by decide +kernel) c51tll_closed c51tlr_closed
theorem c51trl_closed : every (GhostNGram.checkLocal c51M c51S 1) c51trl.values = true := by
  decide +kernel
theorem c51trr_closed : every (GhostNGram.checkLocal c51M c51S 1) c51trr.values = true := by
  decide +kernel
theorem c51tr_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c51trl c51trr (by decide +kernel) c51trl_closed c51trr_closed
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c51tl c51tr (by decide +kernel) c51tl_closed c51tr_closed
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 17354317217
noncomputable def c52tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdffc00f1c3c7cf000c0c3033c0ff0
noncomputable def c52tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f08c0233080020f373cd3f37002
noncomputable def c52tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c52tll c52tlr
noncomputable def c52trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f3b3ce3f3b0cec038c0e0338cce
noncomputable def c52trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff33fc3ff03f0ccf3333ccc33f
noncomputable def c52tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c52trl c52trr
noncomputable def c52t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c52tl c52tr
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c52t⟩
theorem c52tll_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tll.values = true := by
  decide +kernel
theorem c52tlr_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tlr.values = true := by
  decide +kernel
theorem c52tl_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c52tll c52tlr (by decide +kernel) c52tll_closed c52tlr_closed
theorem c52trl_closed : every (GhostNGram.checkLocal c52M c52S 1) c52trl.values = true := by
  decide +kernel
theorem c52trr_closed : every (GhostNGram.checkLocal c52M c52S 1) c52trr.values = true := by
  decide +kernel
theorem c52tr_closed : every (GhostNGram.checkLocal c52M c52S 1) c52tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c52trl c52trr (by decide +kernel) c52trl_closed c52trr_closed
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 1) c52t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c52tl c52tr (by decide +kernel) c52tl_closed c52tr_closed
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169
