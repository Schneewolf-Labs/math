import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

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

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c53M : Machine 4 := unpackMachine4 21194317217
noncomputable def c53tllll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 14 0xa5c19f6e70845c19f6e700024c9f3e480024a993e48002419f3e480024f9f3e480026495323061092492a2885092492a28000120f0600000000006000c24000060000152492a2814440033e48
noncomputable def c53tlllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 13 0x84bcfb77e90649dcbb7e9084be4b97688649e4b9768860be4b9768860bcfb77e9084a1249728060b52497280845cf9f6e70845cc9f6e700a5cf9f6e7060a1249728084b52497280
noncomputable def c53tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 712102604400) c53tllll c53tlllr
noncomputable def c53tllrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 14 0x1469bc58f0040f1bc58f001468fc58f0060bdfbf7e9084bdfbf7e9040f0fc58f0084bddbf7e90649ddbf7e9060bddbf7e9060bdbbf7e9084bdcbb7e90649dbbf7e9084bdbbf7e90649dfbf7e90
noncomputable def c53tllrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 13 0xa9924250000c9f24250002495181500000030a0100007830a011418003242556d5bbf7f2856d5dbf7f2840f1fc58f0040f1dc58f001469fc58f0056d5cbb7f2856d5fbf7f28
noncomputable def c53tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 1402806308608) c53tllrl c53tllrr
noncomputable def c53tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 6648017682064) c53tlll c53tllr
noncomputable def c53tlrll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 14 0x850a4b95aa164c24b944b564c24b95aa156c9dbf949d56c9fbf949d610a4b95aa1842a2c756698508fb7485d0a2a2c756690014fb7485d0a2819f3845842819f38456108fb7485d56c9cbb949d
noncomputable def c53tlrlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 13 0x6109fbf48bd8509fbf48bd8509dbf48bd64c1dbf48bd6109dbf48bd64c1fbf48bd64c1bbf48bd6109bbf48bd6109cbb48bd850a4b944b564c1cbb48bd8509cbb48bd8509bbf48bd
noncomputable def c53tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 6668552848565) c53tlrll c53tlrlr
noncomputable def c53tlrrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 14 0x8508000140e001520f140e0014000140e0a280000c0284280000c026108000140e610a4955b095a822c756f164c24955b0940adfbf48d540addbf48d514adfbf48d550822c756f1850a4955b09
noncomputable def c53tlrrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 13 0x8508a99847e64c019f847e64c0a99847e6108003847e8508003847e6108a99847e610a4955066850a495506660b524940560a29fa4343e84a1249405684b5249405664c0003847e
noncomputable def c53tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 698395931710) c53tlrrl c53tlrrr
noncomputable def c53tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 1421059508437) c53tlrl c53tlrr
noncomputable def c53tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 262087717) c53tll c53tlr
noncomputable def c53trlll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 14 0x40f1dbf80921469fbf809240f1bbf809240f0fb780921469bbf80921469dbf80928508f9f847e64c0f9f847e6108f9f847e6108c9f847e850819f847e64c0c9f847e8508c9f847e1468fb78092
noncomputable def c53trllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 13 0x60b524940e684b524940e660a124940e66108f9f84de8508f9f84de84a124940e66108c9f84de8508c9f84de850819f84de64c019f84de610819f84de64c0c9f84de64c0f9f84de
noncomputable def c53trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 4463003664530) c53trlll c53trllr
noncomputable def c53trlrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 14 0x6109dbf84fe8509dbf84fe8509bbf84fe64c1bbf84fe6109bbf84fe64c1dbf84fe6109cbb84fe8508fb784fe64c1cbb84fe64c0fb784fe610a4b950ee850a4b950ee6108fb784fe8509cbb84fe
noncomputable def c53trlrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 13 0x40acfc5651e14adbc5651e56c9fbf611656c9bbf611656c9dbf611614acfc5651e56c8f9f611656c8fb7611656c819f61166109fbf84fe8509fbf84fe56c8c9f611656c9cbb6116
noncomputable def c53trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 6924019926270) c53trlrl c53trlrr
noncomputable def c53trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 6924103405806) c53trll c53trlr
noncomputable def c53trrll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 14 0x1ba41e170a28192221b0000c921203141800012030000a8c12030000f9212035081fa479265081ba479265a81ba4792614adfc5651e14addc5651e40addc5651e40adfc5651e5a81fa47926
noncomputable def c53trrlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 13 0x40addca6acb14adfca6acb56c9fa44ec356c9ca24ec356c9da44ec314addca6acb8429fa492af5081fa492af8508f9c2e2b0014f9c2e2b6108f9c2e2b0a29fa492af5a81fa492af
noncomputable def c53trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 9081734701595) c53trrll c53trrlr
noncomputable def c53trrrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 14 0x3501dbf8aff7901dbf8aff3501bbf8aff3501cbb8aff7901cbb8aff7901bbf8aff3500fb78aff3500f9f8adf7900f9f8adf3500c9f8adf350019f8adf790019f8adf7900c9f8adf7900fb78aff
noncomputable def c53trrrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 13 0x6109fa45f0b8509fa45f0b8509da45f0b64c1da45f0b6109da45f0b64c1fa45f0b64c1ba45f0b6109ba45f0b6109ca25f0b7901fbf8aff64c1ca25f0b8509ca25f0b8509ba45f0b
noncomputable def c53trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 3642664913663) c53trrrl c53trrrr
noncomputable def c53trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 4444750768843) c53trrl c53trrr
noncomputable def c53tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 4444683330846) c53trl c53trr
noncomputable def c53t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 6667963958398) c53tl c53tr
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 21 2 7 0x12497f15dc56f14fc57efddbf6efdcbb92e4fb77e91ba43e7cc9f067ca99925520f000c000), (unpackWindows 19 2 7 0x2142610903c56c993084b582d40ac52b84a18285a81420146a10a0a285060014000), c53t⟩
theorem c53tllll_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tllll.values = true := by
  decide +kernel
theorem c53tlllr_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tlllr.values = true := by
  decide +kernel
theorem c53tlll_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 712102604400) c53tllll c53tlllr (by decide +kernel) c53tllll_closed c53tlllr_closed
theorem c53tllrl_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tllrl.values = true := by
  decide +kernel
theorem c53tllrr_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tllrr.values = true := by
  decide +kernel
theorem c53tllr_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 1402806308608) c53tllrl c53tllrr (by decide +kernel) c53tllrl_closed c53tllrr_closed
theorem c53tll_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 6648017682064) c53tlll c53tllr (by decide +kernel) c53tlll_closed c53tllr_closed
theorem c53tlrll_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tlrll.values = true := by
  decide +kernel
theorem c53tlrlr_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tlrlr.values = true := by
  decide +kernel
theorem c53tlrl_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 6668552848565) c53tlrll c53tlrlr (by decide +kernel) c53tlrll_closed c53tlrlr_closed
theorem c53tlrrl_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tlrrl.values = true := by
  decide +kernel
theorem c53tlrrr_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tlrrr.values = true := by
  decide +kernel
theorem c53tlrr_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 698395931710) c53tlrrl c53tlrrr (by decide +kernel) c53tlrrl_closed c53tlrrr_closed
theorem c53tlr_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 1421059508437) c53tlrl c53tlrr (by decide +kernel) c53tlrl_closed c53tlrr_closed
theorem c53tl_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 262087717) c53tll c53tlr (by decide +kernel) c53tll_closed c53tlr_closed
theorem c53trlll_closed : every (GhostNGram.checkLocal c53M c53S 1) c53trlll.values = true := by
  decide +kernel
theorem c53trllr_closed : every (GhostNGram.checkLocal c53M c53S 1) c53trllr.values = true := by
  decide +kernel
theorem c53trll_closed : every (GhostNGram.checkLocal c53M c53S 1) c53trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 4463003664530) c53trlll c53trllr (by decide +kernel) c53trlll_closed c53trllr_closed
theorem c53trlrl_closed : every (GhostNGram.checkLocal c53M c53S 1) c53trlrl.values = true := by
  decide +kernel
theorem c53trlrr_closed : every (GhostNGram.checkLocal c53M c53S 1) c53trlrr.values = true := by
  decide +kernel
theorem c53trlr_closed : every (GhostNGram.checkLocal c53M c53S 1) c53trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 6924019926270) c53trlrl c53trlrr (by decide +kernel) c53trlrl_closed c53trlrr_closed
theorem c53trl_closed : every (GhostNGram.checkLocal c53M c53S 1) c53trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 6924103405806) c53trll c53trlr (by decide +kernel) c53trll_closed c53trlr_closed
theorem c53trrll_closed : every (GhostNGram.checkLocal c53M c53S 1) c53trrll.values = true := by
  decide +kernel
theorem c53trrlr_closed : every (GhostNGram.checkLocal c53M c53S 1) c53trrlr.values = true := by
  decide +kernel
theorem c53trrl_closed : every (GhostNGram.checkLocal c53M c53S 1) c53trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 9081734701595) c53trrll c53trrlr (by decide +kernel) c53trrll_closed c53trrlr_closed
theorem c53trrrl_closed : every (GhostNGram.checkLocal c53M c53S 1) c53trrrl.values = true := by
  decide +kernel
theorem c53trrrr_closed : every (GhostNGram.checkLocal c53M c53S 1) c53trrrr.values = true := by
  decide +kernel
theorem c53trrr_closed : every (GhostNGram.checkLocal c53M c53S 1) c53trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 3642664913663) c53trrrl c53trrrr (by decide +kernel) c53trrrl_closed c53trrrr_closed
theorem c53trr_closed : every (GhostNGram.checkLocal c53M c53S 1) c53trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 4444750768843) c53trrl c53trrr (by decide +kernel) c53trrl_closed c53trrr_closed
theorem c53tr_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 4444683330846) c53trl c53trr (by decide +kernel) c53trl_closed c53trr_closed
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 6667963958398) c53tl c53tr (by decide +kernel) c53tl_closed c53tr_closed
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 22474317217
noncomputable def c54tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3c03cf0cf3c0fcf0cc3c0f0f0000c030300c3c3f0f0
noncomputable def c54tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f13ffc3fff0003c43ff0ccfc0f3f0fcfc33ff0
noncomputable def c54tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13296) c54tllll c54tlllr
noncomputable def c54tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc73cf13f3c7fcf1333c7ccf1f03c40cf1c33c43cf1
noncomputable def c54tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccdf3fc400cdc03370ff130fc7c3f103fc4cff1
noncomputable def c54tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197617) c54tllrl c54tllrr
noncomputable def c54tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c54tlll c54tllr
noncomputable def c54tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0f3403cdc0f34c3cdcf334fccd33337cccd0f337fccd
noncomputable def c54tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fcd33f37cfcd0ff340fcdccf34f3cdfcf370fcd
noncomputable def c54tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c54tlrll c54tlrlr
noncomputable def c54tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3308c0c2f03080cc23000800c2fff340002c000b00c2
noncomputable def c54tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfc203f0b0fc233f08c3c2f330803c2c0f0bc3c2
noncomputable def c54tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52418) c54tlrrl c54tlrrr
noncomputable def c54tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c54tlrl c54tlrr
noncomputable def c54tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199885) c54tll c54tlr
noncomputable def c54trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc38c30e0cc3b330ecc038030ec0038c00e0c03b030e
noncomputable def c54trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300ce3fc3bff0e003383f0e03c3b0f0e33c3b3f0e
noncomputable def c54trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258830) c54trlll c54trllr
noncomputable def c54trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f3b3cce00f3b03cec3338ccce0c33b30ce033383cce
noncomputable def c54trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333cff380033c00cccfceccf380fcec3f383fce
noncomputable def c54trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c54trlrl c54trlrr
noncomputable def c54trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c54trll c54trlr
noncomputable def c54trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3ccc0f33c3ccccf33cccccf33330ccfc3330cccff333
noncomputable def c54trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33f00cff033f30cfc003fcfcccff33ffccf003f
noncomputable def c54trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16179) c54trrll c54trrlr
noncomputable def c54trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f3f33cffcf3f0fcfc0f3fcccfcf33ffccff0f3f
noncomputable def c54trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fff00fff03ff03ffc0cffffcfc00ffc03ff0cff
noncomputable def c54trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65343) c54trrrl c54trrrr
noncomputable def c54trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13119) c54trrl c54trrr
noncomputable def c54tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197427) c54trl c54trr
noncomputable def c54t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c54tl c54tr
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c54t⟩
theorem c54tllll_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tllll.values = true := by
  decide +kernel
theorem c54tlllr_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tlllr.values = true := by
  decide +kernel
theorem c54tlll_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13296) c54tllll c54tlllr (by decide +kernel) c54tllll_closed c54tlllr_closed
theorem c54tllrl_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tllrl.values = true := by
  decide +kernel
theorem c54tllrr_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tllrr.values = true := by
  decide +kernel
theorem c54tllr_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197617) c54tllrl c54tllrr (by decide +kernel) c54tllrl_closed c54tllrr_closed
theorem c54tll_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c54tlll c54tllr (by decide +kernel) c54tlll_closed c54tllr_closed
theorem c54tlrll_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tlrll.values = true := by
  decide +kernel
theorem c54tlrlr_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tlrlr.values = true := by
  decide +kernel
theorem c54tlrl_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c54tlrll c54tlrlr (by decide +kernel) c54tlrll_closed c54tlrlr_closed
theorem c54tlrrl_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tlrrl.values = true := by
  decide +kernel
theorem c54tlrrr_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tlrrr.values = true := by
  decide +kernel
theorem c54tlrr_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52418) c54tlrrl c54tlrrr (by decide +kernel) c54tlrrl_closed c54tlrrr_closed
theorem c54tlr_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c54tlrl c54tlrr (by decide +kernel) c54tlrl_closed c54tlrr_closed
theorem c54tl_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199885) c54tll c54tlr (by decide +kernel) c54tll_closed c54tlr_closed
theorem c54trlll_closed : every (GhostNGram.checkLocal c54M c54S 2) c54trlll.values = true := by
  decide +kernel
theorem c54trllr_closed : every (GhostNGram.checkLocal c54M c54S 2) c54trllr.values = true := by
  decide +kernel
theorem c54trll_closed : every (GhostNGram.checkLocal c54M c54S 2) c54trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258830) c54trlll c54trllr (by decide +kernel) c54trlll_closed c54trllr_closed
theorem c54trlrl_closed : every (GhostNGram.checkLocal c54M c54S 2) c54trlrl.values = true := by
  decide +kernel
theorem c54trlrr_closed : every (GhostNGram.checkLocal c54M c54S 2) c54trlrr.values = true := by
  decide +kernel
theorem c54trlr_closed : every (GhostNGram.checkLocal c54M c54S 2) c54trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c54trlrl c54trlrr (by decide +kernel) c54trlrl_closed c54trlrr_closed
theorem c54trl_closed : every (GhostNGram.checkLocal c54M c54S 2) c54trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c54trll c54trlr (by decide +kernel) c54trll_closed c54trlr_closed
theorem c54trrll_closed : every (GhostNGram.checkLocal c54M c54S 2) c54trrll.values = true := by
  decide +kernel
theorem c54trrlr_closed : every (GhostNGram.checkLocal c54M c54S 2) c54trrlr.values = true := by
  decide +kernel
theorem c54trrl_closed : every (GhostNGram.checkLocal c54M c54S 2) c54trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16179) c54trrll c54trrlr (by decide +kernel) c54trrll_closed c54trrlr_closed
theorem c54trrrl_closed : every (GhostNGram.checkLocal c54M c54S 2) c54trrrl.values = true := by
  decide +kernel
theorem c54trrrr_closed : every (GhostNGram.checkLocal c54M c54S 2) c54trrrr.values = true := by
  decide +kernel
theorem c54trrr_closed : every (GhostNGram.checkLocal c54M c54S 2) c54trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65343) c54trrrl c54trrrr (by decide +kernel) c54trrrl_closed c54trrrr_closed
theorem c54trr_closed : every (GhostNGram.checkLocal c54M c54S 2) c54trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13119) c54trrl c54trrr (by decide +kernel) c54trrl_closed c54trrr_closed
theorem c54tr_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197427) c54trl c54trr (by decide +kernel) c54trl_closed c54trr_closed
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 2) c54t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c54tl c54tr (by decide +kernel) c54tl_closed c54tr_closed
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 23754317217
noncomputable def c55tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff0ccfc0f3f00ffc330f0000c030300c3c033f0
noncomputable def c55tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3703cd30f3700cd003c700f10033403cd
noncomputable def c55tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c55tll c55tlr
noncomputable def c55trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00ccccc20c0380cc233f343fcd3000b0cc2
noncomputable def c55trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3cfc3f3303cff0f33c0cccc33303ccccf33
noncomputable def c55tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 819) c55trl c55trr
noncomputable def c55t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200653) c55tl c55tr
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xccc00), c55t⟩
theorem c55tll_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tll.values = true := by
  decide +kernel
theorem c55tlr_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tlr.values = true := by
  decide +kernel
theorem c55tl_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c55tll c55tlr (by decide +kernel) c55tll_closed c55tlr_closed
theorem c55trl_closed : every (GhostNGram.checkLocal c55M c55S 2) c55trl.values = true := by
  decide +kernel
theorem c55trr_closed : every (GhostNGram.checkLocal c55M c55S 2) c55trr.values = true := by
  decide +kernel
theorem c55tr_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 819) c55trl c55trr (by decide +kernel) c55trl_closed c55trr_closed
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 2) c55t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200653) c55tl c55tr (by decide +kernel) c55tl_closed c55tr_closed
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 714333537
noncomputable def c56tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f0c3c03f30fccfc0ff000c0c300fc3ff0
noncomputable def c56tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc7ffc0ff33fc3ff00f1
noncomputable def c56tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c56tll c56tlr
noncomputable def c56trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc038002c00800ecff4ffd03f70fd0ff7ffd
noncomputable def c56trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf38fceff3bcce033b0ce33383ce
noncomputable def c56tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c56trl c56trr
noncomputable def c56t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c56tl c56tr
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c56t⟩
theorem c56tll_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tll.values = true := by
  decide +kernel
theorem c56tlr_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tlr.values = true := by
  decide +kernel
theorem c56tl_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c56tll c56tlr (by decide +kernel) c56tll_closed c56tlr_closed
theorem c56trl_closed : every (GhostNGram.checkLocal c56M c56S 1) c56trl.values = true := by
  decide +kernel
theorem c56trr_closed : every (GhostNGram.checkLocal c56M c56S 1) c56trr.values = true := by
  decide +kernel
theorem c56tr_closed : every (GhostNGram.checkLocal c56M c56S 1) c56tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c56trl c56trr (by decide +kernel) c56trl_closed c56trr_closed
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c56tl c56tr (by decide +kernel) c56tl_closed c56tr_closed
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 714373217
noncomputable def c57tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfff10ffc73ff133fc40ff1c3fc7cff1003c4c3f0f0fc003f0000c03030c0fc300f1
noncomputable def c57tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf00333cf3833ceccf3bf3ce3033b000e0c0380002003f700fd3000bc0ce
noncomputable def c57t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c57tl c57tr
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c57t⟩
theorem c57tl_closed : every (GhostNGram.checkLocal c57M c57S 2) c57tl.values = true := by
  decide +kernel
theorem c57tr_closed : every (GhostNGram.checkLocal c57M c57S 2) c57tr.values = true := by
  decide +kernel
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 2) c57t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c57tl c57tr (by decide +kernel) c57tl_closed c57tr_closed
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 714381217
noncomputable def c58tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc70f100c0c3003c43f1
noncomputable def c58tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccccef33b00ec3f4002c008c0e
noncomputable def c58t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c58tl c58tr
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c58t⟩
theorem c58tl_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tl.values = true := by
  decide +kernel
theorem c58tr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tr.values = true := by
  decide +kernel
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c58tl c58tr (by decide +kernel) c58tl_closed c58tr_closed
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 3274389217
noncomputable def c59tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30080fdc3f700203c70f100c0c3000c403d
noncomputable def c59tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33f033003c0cf3f08c0ec3083c2cf08033
noncomputable def c59t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c59tl c59tr
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c59t⟩
theorem c59tl_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tl.values = true := by
  decide +kernel
theorem c59tr_closed : every (GhostNGram.checkLocal c59M c59S 1) c59tr.values = true := by
  decide +kernel
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c59tl c59tr (by decide +kernel) c59tl_closed c59tr_closed
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 4554389217
noncomputable def c60t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33c033033c00ecf08fc2303b002c3f4002c3c403030c00f103f43c2
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c60t⟩
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  decide +kernel
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 5834389217
noncomputable def c61t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cf003c0cf303b3c23f08033c0080fdc3f40f100c0c30c3c43c2
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c61t⟩
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  decide +kernel
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 8394389217
noncomputable def c62tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c4c330f0cc000f10c0c00330000c0c030f00c30330
noncomputable def c62tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3c7ccf10f3c73cf1033c70cf1cc3c4f0f1fc3c4ccf1
noncomputable def c62tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c62tll c62tlr
noncomputable def c62trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0f0803c2c0f08c3c2f0008c0c2003f700fd3000bc0c2
noncomputable def c62trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc033f0033c003c00cfccc38f30e3c03bf00e0cc3bf30e
noncomputable def c62tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c62trl c62trr
noncomputable def c62t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c62tl c62tr
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c62t⟩
theorem c62tll_closed : every (GhostNGram.checkLocal c62M c62S 2) c62tll.values = true := by
  decide +kernel
theorem c62tlr_closed : every (GhostNGram.checkLocal c62M c62S 2) c62tlr.values = true := by
  decide +kernel
theorem c62tl_closed : every (GhostNGram.checkLocal c62M c62S 2) c62tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c62tll c62tlr (by decide +kernel) c62tll_closed c62tlr_closed
theorem c62trl_closed : every (GhostNGram.checkLocal c62M c62S 2) c62trl.values = true := by
  decide +kernel
theorem c62trr_closed : every (GhostNGram.checkLocal c62M c62S 2) c62trr.values = true := by
  decide +kernel
theorem c62tr_closed : every (GhostNGram.checkLocal c62M c62S 2) c62tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c62trl c62trr (by decide +kernel) c62trl_closed c62trr_closed
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 2) c62t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c62tl c62tr (by decide +kernel) c62tl_closed c62tr_closed
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 9674389217
noncomputable def c63tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fdc00b0f1fcc40f103f4331ccc4c3100c0c30f0c4f31
noncomputable def c63tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf00cf033c03cfc2ff083c2330bcc2cf08c0e
noncomputable def c63t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c63tl c63tr
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c63t⟩
theorem c63tl_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tl.values = true := by
  decide +kernel
theorem c63tr_closed : every (GhostNGram.checkLocal c63M c63S 1) c63tr.values = true := by
  decide +kernel
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 1) c63t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c63tl c63tr (by decide +kernel) c63tl_closed c63tr_closed
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 12234389217
noncomputable def c64tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30023ff40020ff40fdc3f73fd03c4ff0ffc0cf000c0c30f3c30f1
noncomputable def c64tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfc33c3cf3ccc333cccc0cfcf380ce0f3800ecf08fc23038033
noncomputable def c64t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c64tl c64tr
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c64t⟩
theorem c64tl_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tl.values = true := by
  decide +kernel
theorem c64tr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tr.values = true := by
  decide +kernel
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c64tl c64tr (by decide +kernel) c64tl_closed c64tr_closed
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 16074389217
noncomputable def c65tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300203f70fd000b0f100c0c3003c4c3d
noncomputable def c65tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc33803303fcc0ecf08fc200380ce
noncomputable def c65t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c65tl c65tr
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c65t⟩
theorem c65tl_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tl.values = true := by
  decide +kernel
theorem c65tr_closed : every (GhostNGram.checkLocal c65M c65S 1) c65tr.values = true := by
  decide +kernel
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c65tl c65tr (by decide +kernel) c65tl_closed c65tr_closed
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 17354389217
noncomputable def c66t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff303b3c23f08033c0080fdc3f40f100c0c30c3c43c2
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c66t⟩
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  decide +kernel
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 18634389217
noncomputable def c67tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf08fc2c00bcfd00083c2c3f70f103f7c3000c0c3003c4cfd
noncomputable def c67tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ffc33ff3803330fc3cecf380ce0038c0ec338fce
noncomputable def c67t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c67tl c67tr
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c67t⟩
theorem c67tl_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tl.values = true := by
  decide +kernel
theorem c67tr_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tr.values = true := by
  decide +kernel
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c67tl c67tr (by decide +kernel) c67tl_closed c67tr_closed
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 21194389217
noncomputable def c68tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc40f1c3c43f1cfc0ff000c0c300fc3ff0
noncomputable def c68tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30023ff7ffd00083fdffc40fdc3f73fd
noncomputable def c68tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c68tll c68tlr
noncomputable def c68trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcce30380cec33800ecf08fc2ff0b00e
noncomputable def c68trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffffce0f3b3ce3f38033
noncomputable def c68tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c68trl c68trr
noncomputable def c68t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c68tl c68tr
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c68t⟩
theorem c68tll_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tll.values = true := by
  decide +kernel
theorem c68tlr_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tlr.values = true := by
  decide +kernel
theorem c68tl_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c68tll c68tlr (by decide +kernel) c68tll_closed c68tlr_closed
theorem c68trl_closed : every (GhostNGram.checkLocal c68M c68S 1) c68trl.values = true := by
  decide +kernel
theorem c68trr_closed : every (GhostNGram.checkLocal c68M c68S 1) c68trr.values = true := by
  decide +kernel
theorem c68tr_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c68trl c68trr (by decide +kernel) c68trl_closed c68trr_closed
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c68tl c68tr (by decide +kernel) c68tl_closed c68tr_closed
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 22474389217
noncomputable def c69tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd0008ff1ffc40fdc3c43f100c0c3003c73f1
noncomputable def c69tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fcccef338033ff0b00e0f0b3c23f08c0e
noncomputable def c69t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c69tl c69tr
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c69t⟩
theorem c69tl_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tl.values = true := by
  decide +kernel
theorem c69tr_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tr.values = true := by
  decide +kernel
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c69tl c69tr (by decide +kernel) c69tl_closed c69tr_closed
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 23754389217
noncomputable def c70t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff303b3c23f08033c0080fdc3f40f100c0c30c3c43c2
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c70t⟩
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  decide +kernel
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 714397237
noncomputable def c71t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcc033c008c0e0fcc0fd03c70f1333003030c300cf3330fd
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c71t⟩
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  decide +kernel
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 714397257
noncomputable def c72tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f40f1c3c703d3333ccc00c0c30f033031
noncomputable def c72tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3c0cccf33008c0e00cfcf3
noncomputable def c72t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c72tl c72tr
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c72t⟩
theorem c72tl_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tl.values = true := by
  decide +kernel
theorem c72tr_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tr.values = true := by
  decide +kernel
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c72tl c72tr (by decide +kernel) c72tl_closed c72tr_closed
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 714397277
noncomputable def c73tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70f103f7ccc00c0c3033300f1
noncomputable def c73tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcc033c00b00e30383f3
noncomputable def c73t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c73tl c73tr
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c73t⟩
theorem c73tl_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tl.values = true := by
  decide +kernel
theorem c73tr_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tr.values = true := by
  decide +kernel
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c73tl c73tr (by decide +kernel) c73tl_closed c73tr_closed
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 714397477
noncomputable def c74t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcc033303bc0e0fcf0fdc3c40fdf3f003030c0cfc03c7002
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c74t⟩
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  decide +kernel
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 714397537
noncomputable def c75tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaa980038ec62a6000e3b0004c7358bc015401c73318c50071ccc00019ac72900028e39aa8000000006014648000180000158e46014c60e39aa8
noncomputable def c75tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2800050e5318000143aea64735bb101540000c098c50000302628c000f694aa64735bb100011c8ca0400047357952a8c000f6958a64735bb1
noncomputable def c75tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c75tll c75tlr
noncomputable def c75trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x14c65639556532f58e555aea64735646531838e55594cb8e39556ba98000d918aa64735646000b58e5438aa600036466298000d9198a64735646
noncomputable def c75trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x631401ee66d8a3000048300019abd20c055007b99b63159ac599997566b1666631401c5999975007166601559ac5998aa30000483
noncomputable def c75tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817478246) c75trl c75trr
noncomputable def c75t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 686003470) c75tl c75tr
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x158e471cc735cd6201c40018000), (unpackWindows 12 3 5 0x532ea632ea6314c2a98cba98c500aa628c55180028000), c75t⟩
theorem c75tll_closed : every (GhostNGram.checkLocal c75M c75S 2) c75tll.values = true := by
  decide +kernel
theorem c75tlr_closed : every (GhostNGram.checkLocal c75M c75S 2) c75tlr.values = true := by
  decide +kernel
theorem c75tl_closed : every (GhostNGram.checkLocal c75M c75S 2) c75tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c75tll c75tlr (by decide +kernel) c75tll_closed c75tlr_closed
theorem c75trl_closed : every (GhostNGram.checkLocal c75M c75S 2) c75trl.values = true := by
  decide +kernel
theorem c75trr_closed : every (GhostNGram.checkLocal c75M c75S 2) c75trr.values = true := by
  decide +kernel
theorem c75tr_closed : every (GhostNGram.checkLocal c75M c75S 2) c75tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817478246) c75trl c75trr (by decide +kernel) c75trl_closed c75trr_closed
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 2) c75t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 686003470) c75tl c75tr (by decide +kernel) c75tl_closed c75tr_closed
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 714397577
noncomputable def c76tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0080fdc3f4002f3f00f100c0c3033f30f1
noncomputable def c76tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc0330fcf3f30f3b3ce30380cec338fce
noncomputable def c76t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c76tl c76tr
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c76t⟩
theorem c76tl_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tl.values = true := by
  decide +kernel
theorem c76tr_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tr.values = true := by
  decide +kernel
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c76tl c76tr (by decide +kernel) c76tl_closed c76tr_closed
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 1034245217
noncomputable def c77t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccccef33b00e000b0023038ff10fc73f103c403003c30f0c3c7ff1
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c77t⟩
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  decide +kernel
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 8842245217
noncomputable def c78t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003cc0e030b0c2f038cf1f3c40f100c3030c3c7002
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c78t⟩
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  decide +kernel
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 15242293217
noncomputable def c79tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3c73cf1333c40cf1c33c7ccf1003c4c330f0cc00330000c03030c0cc300f1
noncomputable def c79tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30033c00fcf30e0cc3b330efcc38c0c2f030b00cdff3c400cd30008300e
noncomputable def c79t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c79tl c79tr
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c79t⟩
theorem c79tl_closed : every (GhostNGram.checkLocal c79M c79S 2) c79tl.values = true := by
  decide +kernel
theorem c79tr_closed : every (GhostNGram.checkLocal c79M c79S 2) c79tr.values = true := by
  decide +kernel
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 2) c79t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c79tl c79tr (by decide +kernel) c79tl_closed c79tr_closed
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 15242301217
noncomputable def c80tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdfcc40f1c3c733100c0c300cc4f31
noncomputable def c80tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f303803300fccc2c0080c2c30bcc2
noncomputable def c80t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c80tl c80tr
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c80t⟩
theorem c80tl_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tl.values = true := by
  decide +kernel
theorem c80tr_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tr.values = true := by
  decide +kernel
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c80tl c80tr (by decide +kernel) c80tl_closed c80tr_closed
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 15242373217
noncomputable def c81tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff1f0fc000f1c03c703f0000c0303000fc0c3f0
noncomputable def c81tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03f7fff1003f73ff133fc7cff10ffc4fff1
noncomputable def c81tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200689) c81tll c81tlr
noncomputable def c81trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3033b000e0c038c0c23000800c2c030bc0c2
noncomputable def c81trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00ff0033000fff3ce0cf3b33ce3cf380033
noncomputable def c81tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245966) c81trl c81trr
noncomputable def c81t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c81tl c81tr
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c81t⟩
theorem c81tll_closed : every (GhostNGram.checkLocal c81M c81S 2) c81tll.values = true := by
  decide +kernel
theorem c81tlr_closed : every (GhostNGram.checkLocal c81M c81S 2) c81tlr.values = true := by
  decide +kernel
theorem c81tl_closed : every (GhostNGram.checkLocal c81M c81S 2) c81tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200689) c81tll c81tlr (by decide +kernel) c81tll_closed c81tlr_closed
theorem c81trl_closed : every (GhostNGram.checkLocal c81M c81S 2) c81trl.values = true := by
  decide +kernel
theorem c81trr_closed : every (GhostNGram.checkLocal c81M c81S 2) c81trr.values = true := by
  decide +kernel
theorem c81tr_closed : every (GhostNGram.checkLocal c81M c81S 2) c81tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245966) c81trl c81trr (by decide +kernel) c81trl_closed c81trr_closed
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 2) c81t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c81tl c81tr (by decide +kernel) c81tl_closed c81tr_closed
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 15242381217
noncomputable def c82tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f4ff1ffc40fdc3c43f100c0c3003c73f1
noncomputable def c82tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333bcce00cf00ec0080c2c308c0e
noncomputable def c82t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c82tl c82tr
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c82t⟩
theorem c82tl_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tl.values = true := by
  decide +kernel
theorem c82tr_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tr.values = true := by
  decide +kernel
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c82tl c82tr (by decide +kernel) c82tl_closed c82tr_closed
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 21642245217
noncomputable def c83tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f100c00f0c3c30f1
noncomputable def c83tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333bcce00cf00ec0080c2c308c0e
noncomputable def c83t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c83tl c83tr
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c83t⟩
theorem c83tl_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tl.values = true := by
  decide +kernel
theorem c83tr_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tr.values = true := by
  decide +kernel
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c83tl c83tr (by decide +kernel) c83tl_closed c83tr_closed
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 2506245337
noncomputable def c84tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaa60018ee8aa980063ba00070133c5c2a9c04cf172aa70133c5c015499e3ae0b552678eb8000000006014cd0000c24000099e3ae2b552678eb8
noncomputable def c84tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa0001438b55031d8b1ad540c762c405500003022d6b3c76aa6b5acf1daa900013c74a04002cf1daa9016b3c76aa4055031d8b1
noncomputable def c84tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c84tll c84tlr
noncomputable def c84trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaa300004838a98000120c05aa6785762d6a99e15dab5aa6785762aa200615daaa88018576015404cd988b550133662ad5404cd988002a678576
noncomputable def c84trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaa98002753cb552677747ad5499ddd1caa60009d4faaa204ceead51500099b30154002666c0028133bab2aa204ceeac0552677747
noncomputable def c84tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40335127) c84trl c84trr
noncomputable def c84t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1448746157666) c84tl c84tr
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x2678003004cc0048000), (unpackWindows 13 3 5 0x56b52d6a02d6aa89551aa985532b5516aa545402a80028000), c84t⟩
theorem c84tll_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tll.values = true := by
  decide +kernel
theorem c84tlr_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tlr.values = true := by
  decide +kernel
theorem c84tl_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c84tll c84tlr (by decide +kernel) c84tll_closed c84tlr_closed
theorem c84trl_closed : every (GhostNGram.checkLocal c84M c84S 2) c84trl.values = true := by
  decide +kernel
theorem c84trr_closed : every (GhostNGram.checkLocal c84M c84S 2) c84trr.values = true := by
  decide +kernel
theorem c84tr_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40335127) c84trl c84trr (by decide +kernel) c84trl_closed c84trr_closed
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 2) c84t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1448746157666) c84tl c84tr (by decide +kernel) c84tl_closed c84tr_closed
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 2506245537
noncomputable def c85tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2a980026d194cb0000b26b5ac0002c9ad6b000030201540000c0996b0000302000a000143800046b9281001d39ceb300000003281001c04c6b300000000180000098d72e00004e75cb8001d19ceb300004eb9281
noncomputable def c85tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x196b4e73b4e2a9939ced394cb4e73b4e65ad19ced38aa64673b4e532d19ced3ad6b4673b4e65ac98ced38aa62633b4e532c98ced3996b0131b4eb5ac0026d194cb0131b4eb5ac04c6d3ad6b2633b4e
noncomputable def c85tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1746709551942) c85tll c85tlr
noncomputable def c85trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5546739b3000a04c66ac002ce739ab65ac002626c0004e737170154002626ed6b000989bb58c000120c002ce755662a8c000120c0554e73656015404c59580554673656000a98d55980002633717
noncomputable def c85trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2d6b4e739db532d39ce76d96b4e739dbb5ad19ce76d4cb46739db65ad19ce76caa64e739dbb5ac98ce76d4cb26339db65ac98ce76ed6b01319db532c04c676d96b01319db2a9898ce76caa646739db
noncomputable def c85tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22899276211) c85trl c85trr
noncomputable def c85t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3121181309774) c85tl c85tr
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x9cea98d6739c6734c6604c40048000), (unpackWindows 7 3 5 0x16b5996b29962a9802a80028000), c85t⟩
theorem c85tll_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tll.values = true := by
  decide +kernel
theorem c85tlr_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tlr.values = true := by
  decide +kernel
theorem c85tl_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1746709551942) c85tll c85tlr (by decide +kernel) c85tll_closed c85tlr_closed
theorem c85trl_closed : every (GhostNGram.checkLocal c85M c85S 2) c85trl.values = true := by
  decide +kernel
theorem c85trr_closed : every (GhostNGram.checkLocal c85M c85S 2) c85trr.values = true := by
  decide +kernel
theorem c85tr_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22899276211) c85trl c85trr (by decide +kernel) c85trl_closed c85trr_closed
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 2) c85t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3121181309774) c85tl c85tr (by decide +kernel) c85tl_closed c85tr_closed
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 3786293217
noncomputable def c86tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x14ed0000c25000b3c76aa6aa70018ee80000000ca040004f1d2812d5499e3ac2b552678eb0000000006000002678eb0015499e3ac0aa70018ee8
noncomputable def c86tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa0001438aa60133c5daa9804cf17405500003022d540c762e6b55031d8b92d6b3c76aa6b5acf1daa901540c762e40060133c5d
noncomputable def c86tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24376367785) c86tll c86tlr
noncomputable def c86trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaa300004838a9c000120c05aa6785762d6a99e15dab5aa6785762aa200615daaa88018576015404cdd88b550133762ad5404cdd88002a678576
noncomputable def c86trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaa9c002753cb552677647ad5499dd91caa70009d4faaa204ceead51500099bb0154002666c0028133bab2aa204ceeac0552677647
noncomputable def c86tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40334871) c86trl c86trr
noncomputable def c86t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1448746157922) c86tl c86tr
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x2678003004cc0048000), (unpackWindows 13 3 5 0x56b52d6a02d6aa89551aa9c553ab5516aa545402a80028000), c86t⟩
theorem c86tll_closed : every (GhostNGram.checkLocal c86M c86S 2) c86tll.values = true := by
  decide +kernel
theorem c86tlr_closed : every (GhostNGram.checkLocal c86M c86S 2) c86tlr.values = true := by
  decide +kernel
theorem c86tl_closed : every (GhostNGram.checkLocal c86M c86S 2) c86tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24376367785) c86tll c86tlr (by decide +kernel) c86tll_closed c86tlr_closed
theorem c86trl_closed : every (GhostNGram.checkLocal c86M c86S 2) c86trl.values = true := by
  decide +kernel
theorem c86trr_closed : every (GhostNGram.checkLocal c86M c86S 2) c86trr.values = true := by
  decide +kernel
theorem c86tr_closed : every (GhostNGram.checkLocal c86M c86S 2) c86tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40334871) c86trl c86trr (by decide +kernel) c86trl_closed c86trr_closed
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 2) c86t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1448746157922) c86tl c86tr (by decide +kernel) c86tl_closed c86tr_closed
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 3786373217
noncomputable def c87tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2a9c0026d194eb0000b26b5ac0002c9ad6b000030201540000c09d6b0000302000a00014380064673acd00013ae4a040060131acd0000000ca040000000180000098d72c00004e75cb000011ae4a040064e73acd
noncomputable def c87tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1d6b4e73b4e2a9d39ced394eb4e73b4e75ad19ced38aa74673b4e53ad19ced3ad6b4673b4e75ac98ced38aa72633b4e53ac98ced39d6b0131b4eb5ac0026d194eb0131b4eb5ac04c6d3ad6b2633b4e
noncomputable def c87tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2021587458886) c87tll c87tlr
noncomputable def c87trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5546739bb000a04c66ac002ce739ab75ac002626c0004e736170154002626ed6b000989bb58c000120c002ce755662a8c000120c0554e73756015404c5d580554673756000a98d55980002633617
noncomputable def c87trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2d6b4e739db53ad39ce76dd6b4e739dbb5ad19ce76d4eb46739db75ad19ce76caa74e739dbb5ac98ce76d4eb26339db75ac98ce76ed6b01319db53ac04c676dd6b01319db2a9c98ce76caa746739db
noncomputable def c87tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22899276219) c87trl c87trr
noncomputable def c87t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3121181309774) c87tl c87tr
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x9cea98d6739c6734c6604c40048000), (unpackWindows 7 3 5 0x16b59d6b29d62a9c02a80028000), c87t⟩
theorem c87tll_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tll.values = true := by
  decide +kernel
theorem c87tlr_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tlr.values = true := by
  decide +kernel
theorem c87tl_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2021587458886) c87tll c87tlr (by decide +kernel) c87tll_closed c87tlr_closed
theorem c87trl_closed : every (GhostNGram.checkLocal c87M c87S 2) c87trl.values = true := by
  decide +kernel
theorem c87trr_closed : every (GhostNGram.checkLocal c87M c87S 2) c87trr.values = true := by
  decide +kernel
theorem c87tr_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22899276219) c87trl c87trr (by decide +kernel) c87trl_closed c87trr_closed
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 2) c87t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3121181309774) c87tl c87tr (by decide +kernel) c87tl_closed c87tr_closed
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c88M : Machine 4 := unpackMachine4 8906245237
noncomputable def c88tllll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x53956597d0055ce55965f401573895597d0175ce25565f400003956597d00000065940e140003895597d000000659403000000000000c000000559403000000156503850014e25565f40
noncomputable def c88tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x15765940e5c1575d9650397055d755940e5c5d75d56503970000565940e5c5d73996597d00000555940e5c0003996597d00014e65965f401573996597d00015755940e5c
noncomputable def c88tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 411004036341568) c88tllll c88tlllr
noncomputable def c88tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x529965c4e0055ca6597138000529565c4e0055ca559713805d729565c4e00014a2557138015728955c4e0055ca0097138015728001c4e0175ca000713805d728025c4e0175ca25571380
noncomputable def c88tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x15755c4d7291575d57135ca455d725c4d7295d75c97135ca4000555c4d7291575c07135ca575d701c4d729000000003140400006500c5010055c07135ca4015725c4d729
noncomputable def c88tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 410987124953984) c88tllrl c88tllrr
noncomputable def c88tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 411042959330908) c88tlll c88tllr
noncomputable def c88tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x15965f34e401576597cd391575d565f34e575d75597cd3900001965f34e400005597cd3900015565f34e455d765c4d7290001597135ca4015765c4d7295d75d97135ca401575597cd39
noncomputable def c88tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x14a559660420052996598108a69a00001a2669a6800006898014a255660420001400002838000555940a0e5d75d965f34e4014a0000060269a6800001808000565940a0e
noncomputable def c88tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 94383610776889) c88tlrll c88tlrlr
noncomputable def c88tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x15765970a4e1575d965c2938015755970a4e1575d565c293975d755970a4e0055c955c293855d725570a4e5d75c001c293855d700970a4e5d75c025c293975d725570a4e
noncomputable def c88tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x34a25565a6614d2895596998d29a00955a6629a6802556999a69a00955a6600d2802556998534a00955a6634a6800096958a69a00025a5669a6800096959734a00955a66
noncomputable def c88tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 411042959526478) c88tlrrl c88tlrrr
noncomputable def c88tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 94381906790990) c88tlrl c88tlrr
noncomputable def c88tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 411042694092585) c88tll c88tlr
noncomputable def c88trlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x14d2996596999734a65965a6629a6956596999a69a55965a6600d2996596998534a55965a665cd2956596999a69a25565a6634a6895596998a69a25565a6600d2956596998d29a55965a66
noncomputable def c88trllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x175ca5596607215729965981c855ca255660725d728955981c855ca559660725d728000981c855ca0095607229a6996596999a69a65965a665d728000081c975ca00956072
noncomputable def c88trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 231560571148902) c88trlll c88trllr
noncomputable def c88trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x15735965929f975cd65964a7e5d735565929f8000d65964a7e00535965929f8000d55964a7e00535565929f855cd25564a7e00034955929f8014d25564a7e5d734955929f855cd55964a7e
noncomputable def c88trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x55d70095592b5d75c025564ad72a000001c2700014025564ac01570095592b005280009546ca69a0002551b69a180000240d72a000000903000009559405da69a0002551b
noncomputable def c88trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 90735479097603) c88trlrl c88trlrr
noncomputable def c88trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 410987124908146) c88trll c88trlr
noncomputable def c88trrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x1575d965940dd75d76596503700001965940dc0005659650370055d965940dc014d6596592b15735965964ad75cd5596592b00535565964ac55cd5596592b00035965964ad75cd6596592b
noncomputable def c88trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x172a055965c6714a819659719c52a025565c675ca809559719c52a055965c675d75c9559417c52a000955c67000149559417c01572556505f1575c9559417d72a000955c67
noncomputable def c88trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 407506497199191) c88trrll c88trrlr
noncomputable def c88trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x34a5596596b14d29565965acd29a2556596b29a68955965ada69a2556596b00d28955965ac534a2556596b34a68025565aca69a0095596b69a68025565ad734a2556596b
noncomputable def c88trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x55ca000255835d7280009560cd29a6596596b29a69965965ada69a6596596b00d29965965ac534a6596596b34a69565965aca69a5596596b69a69565965ad734a6596596b
noncomputable def c88trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 408238077401451) c88trrrl c88trrrr
noncomputable def c88trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 407508201397351) c88trrl c88trrr
noncomputable def c88tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 57270491435) c88trl c88trr
noncomputable def c88t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 408237267901030) c88tl c88tr
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 6 0x1965c55970955c00970001c659655659255640255659415650000240000), (unpackWindows 18 3 6 0x69a68a69a34a6975d71575c01575d73455cd00534000d5d72855ca5cd28534a00d28014a000140000), c88t⟩
theorem c88tllll_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tllll.values = true := by
  decide +kernel
theorem c88tlllr_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tlllr.values = true := by
  decide +kernel
theorem c88tlll_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 411004036341568) c88tllll c88tlllr (by decide +kernel) c88tllll_closed c88tlllr_closed
theorem c88tllrl_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tllrl.values = true := by
  decide +kernel
theorem c88tllrr_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tllrr.values = true := by
  decide +kernel
theorem c88tllr_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 410987124953984) c88tllrl c88tllrr (by decide +kernel) c88tllrl_closed c88tllrr_closed
theorem c88tll_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 411042959330908) c88tlll c88tllr (by decide +kernel) c88tlll_closed c88tllr_closed
theorem c88tlrll_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tlrll.values = true := by
  decide +kernel
theorem c88tlrlr_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tlrlr.values = true := by
  decide +kernel
theorem c88tlrl_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 94383610776889) c88tlrll c88tlrlr (by decide +kernel) c88tlrll_closed c88tlrlr_closed
theorem c88tlrrl_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tlrrl.values = true := by
  decide +kernel
theorem c88tlrrr_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tlrrr.values = true := by
  decide +kernel
theorem c88tlrr_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 411042959526478) c88tlrrl c88tlrrr (by decide +kernel) c88tlrrl_closed c88tlrrr_closed
theorem c88tlr_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 94381906790990) c88tlrl c88tlrr (by decide +kernel) c88tlrl_closed c88tlrr_closed
theorem c88tl_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 411042694092585) c88tll c88tlr (by decide +kernel) c88tll_closed c88tlr_closed
theorem c88trlll_closed : every (GhostNGram.checkLocal c88M c88S 2) c88trlll.values = true := by
  decide +kernel
theorem c88trllr_closed : every (GhostNGram.checkLocal c88M c88S 2) c88trllr.values = true := by
  decide +kernel
theorem c88trll_closed : every (GhostNGram.checkLocal c88M c88S 2) c88trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 231560571148902) c88trlll c88trllr (by decide +kernel) c88trlll_closed c88trllr_closed
theorem c88trlrl_closed : every (GhostNGram.checkLocal c88M c88S 2) c88trlrl.values = true := by
  decide +kernel
theorem c88trlrr_closed : every (GhostNGram.checkLocal c88M c88S 2) c88trlrr.values = true := by
  decide +kernel
theorem c88trlr_closed : every (GhostNGram.checkLocal c88M c88S 2) c88trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 90735479097603) c88trlrl c88trlrr (by decide +kernel) c88trlrl_closed c88trlrr_closed
theorem c88trl_closed : every (GhostNGram.checkLocal c88M c88S 2) c88trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 410987124908146) c88trll c88trlr (by decide +kernel) c88trll_closed c88trlr_closed
theorem c88trrll_closed : every (GhostNGram.checkLocal c88M c88S 2) c88trrll.values = true := by
  decide +kernel
theorem c88trrlr_closed : every (GhostNGram.checkLocal c88M c88S 2) c88trrlr.values = true := by
  decide +kernel
theorem c88trrl_closed : every (GhostNGram.checkLocal c88M c88S 2) c88trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 407506497199191) c88trrll c88trrlr (by decide +kernel) c88trrll_closed c88trrlr_closed
theorem c88trrrl_closed : every (GhostNGram.checkLocal c88M c88S 2) c88trrrl.values = true := by
  decide +kernel
theorem c88trrrr_closed : every (GhostNGram.checkLocal c88M c88S 2) c88trrrr.values = true := by
  decide +kernel
theorem c88trrr_closed : every (GhostNGram.checkLocal c88M c88S 2) c88trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 408238077401451) c88trrrl c88trrrr (by decide +kernel) c88trrrl_closed c88trrrr_closed
theorem c88trr_closed : every (GhostNGram.checkLocal c88M c88S 2) c88trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 407508201397351) c88trrl c88trrr (by decide +kernel) c88trrl_closed c88trrr_closed
theorem c88tr_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 57270491435) c88trl c88trr (by decide +kernel) c88trl_closed c88trr_closed
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 2) c88t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 408237267901030) c88tl c88tr (by decide +kernel) c88tl_closed c88tr_closed
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 8906245277
noncomputable def c89tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffc3000f10fc33cf3003c30ff0c03cc0c330f0cc3c030000c0c03000cc0cf30
noncomputable def c89tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3c2f0f0bc0c2f0008c0c200f08fcf1ff3c40cf13c3c7f0f10f3c4c002
noncomputable def c89tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c89tll c89tlr
noncomputable def c89trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30033303ccff0efcc383f0effc3bf00e0cc38300e33f0bcfc23c038f30e
noncomputable def c89trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffcffff3f0fcfc0f3c0fcf0ff3c00cfc033ff3f30cfccf3f3c003c03cf
noncomputable def c89tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246003) c89trl c89trr
noncomputable def c89t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4034) c89tl c89tr
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 6 3 2 0xfcf0fc300), c89t⟩
theorem c89tll_closed : every (GhostNGram.checkLocal c89M c89S 2) c89tll.values = true := by
  decide +kernel
theorem c89tlr_closed : every (GhostNGram.checkLocal c89M c89S 2) c89tlr.values = true := by
  decide +kernel
theorem c89tl_closed : every (GhostNGram.checkLocal c89M c89S 2) c89tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c89tll c89tlr (by decide +kernel) c89tll_closed c89tlr_closed
theorem c89trl_closed : every (GhostNGram.checkLocal c89M c89S 2) c89trl.values = true := by
  decide +kernel
theorem c89trr_closed : every (GhostNGram.checkLocal c89M c89S 2) c89trr.values = true := by
  decide +kernel
theorem c89tr_closed : every (GhostNGram.checkLocal c89M c89S 2) c89tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246003) c89trl c89trr (by decide +kernel) c89trl_closed c89trr_closed
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 2) c89t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4034) c89tl c89tr (by decide +kernel) c89tl_closed c89tr_closed
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 8906245297
noncomputable def c90tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f1003c430f13fc300f0c0fc33ff0c33cc3c33003cc3c030000c0c03030cc3cf30
noncomputable def c90tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc038f00e33f08c3c2f0f0bcfc230308c002f0008fcf1033c43cf1ff3c7c0c2
noncomputable def c90tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c90tll c90tlr
noncomputable def c90trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfccf3f330fcfc0f300fcfc3f3c00ccff0effc3bf30e0cc38f30e0fc38c0f3
noncomputable def c90trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff3fffcfc3f3f03cf03f3c3fcfc003cfff3fffcfcff303fcccff30ffcf00cf
noncomputable def c90tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259059) c90trl c90trr
noncomputable def c90t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c90tl c90tr
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 6 3 2 0xfcf0fc300), c90t⟩
theorem c90tll_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tll.values = true := by
  decide +kernel
theorem c90tlr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tlr.values = true := by
  decide +kernel
theorem c90tl_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c90tll c90tlr (by decide +kernel) c90tll_closed c90tlr_closed
theorem c90trl_closed : every (GhostNGram.checkLocal c90M c90S 2) c90trl.values = true := by
  decide +kernel
theorem c90trr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90trr.values = true := by
  decide +kernel
theorem c90tr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259059) c90trl c90trr (by decide +kernel) c90trl_closed c90trr_closed
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 2) c90t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c90tl c90tr (by decide +kernel) c90tl_closed c90tr_closed
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 8906245337
noncomputable def c91tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf30f3cc0c330f0cc00f30030c0cc30000c0c030f00c3cc30
noncomputable def c91tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff0cffc33fc0c03c303f0c030303c0c0c030f00cfc030fc0c
noncomputable def c91tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12) c91tlll c91tllr
noncomputable def c91tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc02f300bfcf13000bc002033c43cf10c3c4f0f1fc3c4fcf1
noncomputable def c91tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f0bccc230f0bc3c23030bc0c2f0c08cf02f3c08ccc2
noncomputable def c91tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49922) c91tlrl c91tlrr
noncomputable def c91tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c91tll c91tlr
noncomputable def c91trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0e3fc38330e3cc3bf30e0f038fc0e0c038f00efc03bfc0e
noncomputable def c91trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ccf3c0fcfc0f3c33ccccf3c3ccf00f3c00cf0c33c0cccc0f3
noncomputable def c91trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261902) c91trll c91trlr
noncomputable def c91trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fff3c003fcff30ffccfff3fcfcf0ff3f0fcc33f33cfcccff3
noncomputable def c91trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff3f0fcf0ff3cffcfc333f03cfc0c3f0f0fc033c0fcf
noncomputable def c91trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199695) c91trrl c91trrr
noncomputable def c91tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50163) c91trl c91trr
noncomputable def c91t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249794) c91tl c91tr
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 6 3 2 0xfcf0fc300), c91t⟩
theorem c91tlll_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tlll.values = true := by
  decide +kernel
theorem c91tllr_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tllr.values = true := by
  decide +kernel
theorem c91tll_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12) c91tlll c91tllr (by decide +kernel) c91tlll_closed c91tllr_closed
theorem c91tlrl_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tlrl.values = true := by
  decide +kernel
theorem c91tlrr_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tlrr.values = true := by
  decide +kernel
theorem c91tlr_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49922) c91tlrl c91tlrr (by decide +kernel) c91tlrl_closed c91tlrr_closed
theorem c91tl_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c91tll c91tlr (by decide +kernel) c91tll_closed c91tlr_closed
theorem c91trll_closed : every (GhostNGram.checkLocal c91M c91S 2) c91trll.values = true := by
  decide +kernel
theorem c91trlr_closed : every (GhostNGram.checkLocal c91M c91S 2) c91trlr.values = true := by
  decide +kernel
theorem c91trl_closed : every (GhostNGram.checkLocal c91M c91S 2) c91trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261902) c91trll c91trlr (by decide +kernel) c91trll_closed c91trlr_closed
theorem c91trrl_closed : every (GhostNGram.checkLocal c91M c91S 2) c91trrl.values = true := by
  decide +kernel
theorem c91trrr_closed : every (GhostNGram.checkLocal c91M c91S 2) c91trrr.values = true := by
  decide +kernel
theorem c91trr_closed : every (GhostNGram.checkLocal c91M c91S 2) c91trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199695) c91trrl c91trrr (by decide +kernel) c91trrl_closed c91trrr_closed
theorem c91tr_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50163) c91trl c91trr (by decide +kernel) c91trl_closed c91trr_closed
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 2) c91t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249794) c91tl c91tr (by decide +kernel) c91tl_closed c91tr_closed
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 8906245377
noncomputable def c92tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf3003c33c33003cc0cf30330c3cc30000c0c030f00c0c330
noncomputable def c92tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fcf1300080cf10f3c4fcf10c3c4f0f13fc33ff0c003c7f0f1
noncomputable def c92tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16140) c92tlll c92tllr
noncomputable def c92tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0c2f03080f0233c0bcf0200c08c30203008cc02f300bc302
noncomputable def c92tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0e3f038f00efc0380c0e33f0bcfc2f3308c3c2f0f08300e
noncomputable def c92tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52418) c92tlrl c92tlrr
noncomputable def c92tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245762) c92tll c92tlr
noncomputable def c92trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3033303ccf0033c30cc03330fc38ff0e0cc38f30efcc3bff0e
noncomputable def c92trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f330fccccf3f33cc03f3f03cc0cf3003cf00f3303cf0cf3
noncomputable def c92trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200499) c92trll c92trlr
noncomputable def c92trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fff3c003fcff30ffccfff303fcf0ff30cfccf3f3fcfcccff3
noncomputable def c92trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff3f0fcf0ff3cffcfc333f03cfc0c3f0f0fc033c0fcf
noncomputable def c92trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199695) c92trrl c92trrr
noncomputable def c92tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246771) c92trl c92trr
noncomputable def c92t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261134) c92tl c92tr
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 6 3 2 0xfcf0fc300), c92t⟩
theorem c92tlll_closed : every (GhostNGram.checkLocal c92M c92S 2) c92tlll.values = true := by
  decide +kernel
theorem c92tllr_closed : every (GhostNGram.checkLocal c92M c92S 2) c92tllr.values = true := by
  decide +kernel
theorem c92tll_closed : every (GhostNGram.checkLocal c92M c92S 2) c92tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16140) c92tlll c92tllr (by decide +kernel) c92tlll_closed c92tllr_closed
theorem c92tlrl_closed : every (GhostNGram.checkLocal c92M c92S 2) c92tlrl.values = true := by
  decide +kernel
theorem c92tlrr_closed : every (GhostNGram.checkLocal c92M c92S 2) c92tlrr.values = true := by
  decide +kernel
theorem c92tlr_closed : every (GhostNGram.checkLocal c92M c92S 2) c92tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52418) c92tlrl c92tlrr (by decide +kernel) c92tlrl_closed c92tlrr_closed
theorem c92tl_closed : every (GhostNGram.checkLocal c92M c92S 2) c92tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245762) c92tll c92tlr (by decide +kernel) c92tll_closed c92tlr_closed
theorem c92trll_closed : every (GhostNGram.checkLocal c92M c92S 2) c92trll.values = true := by
  decide +kernel
theorem c92trlr_closed : every (GhostNGram.checkLocal c92M c92S 2) c92trlr.values = true := by
  decide +kernel
theorem c92trl_closed : every (GhostNGram.checkLocal c92M c92S 2) c92trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200499) c92trll c92trlr (by decide +kernel) c92trll_closed c92trlr_closed
theorem c92trrl_closed : every (GhostNGram.checkLocal c92M c92S 2) c92trrl.values = true := by
  decide +kernel
theorem c92trrr_closed : every (GhostNGram.checkLocal c92M c92S 2) c92trrr.values = true := by
  decide +kernel
theorem c92trr_closed : every (GhostNGram.checkLocal c92M c92S 2) c92trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199695) c92trrl c92trrr (by decide +kernel) c92trrl_closed c92trrr_closed
theorem c92tr_closed : every (GhostNGram.checkLocal c92M c92S 2) c92tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246771) c92trl c92trr (by decide +kernel) c92trl_closed c92trr_closed
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 2) c92t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261134) c92tl c92tr (by decide +kernel) c92tl_closed c92tr_closed
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 8906245397
noncomputable def c93tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30300c03cc0cf30f3cc3cc3030cc3c030000c0c030330c3c330
noncomputable def c93tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c4fcf13c3c7f0f1033c7ff0c003c43f0cfc0300f0c3fc3030f1
noncomputable def c93tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61452) c93tlll c93tllr
noncomputable def c93tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3330bccc2f3c08c0c2f0308c302f0c08cc023000bc002f3008cf02
noncomputable def c93tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330e3cc383c0e3f03bfc0e0c038f00ef0f08cfc2f3f0bf00e
noncomputable def c93tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50114) c93tlrl c93tlrr
noncomputable def c93tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c93tll c93tlr
noncomputable def c93trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03ccc0f3c0ccf0f33003cf0033030cfff0e0fc38ff0e000cf0c33
noncomputable def c93trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcf0ff30cfccf3f3fcfcf03f330fcfccf3c33ccccf300fcfc3f3
noncomputable def c93trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246003) c93trll c93trlr
noncomputable def c93trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc303c3c0f3c03ff00f0303c000fc003cfff3f3fcc3ff3fffcc300f
noncomputable def c93trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffcffff3c0fcfc3f3c3fcfc033f0ccfff03f030fc3c3f03cf
noncomputable def c93trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64527) c93trrl c93trrr
noncomputable def c93tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53235) c93trl c93trr
noncomputable def c93t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258830) c93tl c93tr
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 6 3 2 0xfcf0fc300), c93t⟩
theorem c93tlll_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tlll.values = true := by
  decide +kernel
theorem c93tllr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tllr.values = true := by
  decide +kernel
theorem c93tll_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61452) c93tlll c93tllr (by decide +kernel) c93tlll_closed c93tllr_closed
theorem c93tlrl_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tlrl.values = true := by
  decide +kernel
theorem c93tlrr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tlrr.values = true := by
  decide +kernel
theorem c93tlr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50114) c93tlrl c93tlrr (by decide +kernel) c93tlrl_closed c93tlrr_closed
theorem c93tl_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c93tll c93tlr (by decide +kernel) c93tll_closed c93tlr_closed
theorem c93trll_closed : every (GhostNGram.checkLocal c93M c93S 2) c93trll.values = true := by
  decide +kernel
theorem c93trlr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93trlr.values = true := by
  decide +kernel
theorem c93trl_closed : every (GhostNGram.checkLocal c93M c93S 2) c93trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246003) c93trll c93trlr (by decide +kernel) c93trll_closed c93trlr_closed
theorem c93trrl_closed : every (GhostNGram.checkLocal c93M c93S 2) c93trrl.values = true := by
  decide +kernel
theorem c93trrr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93trrr.values = true := by
  decide +kernel
theorem c93trr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64527) c93trrl c93trrr (by decide +kernel) c93trrl_closed c93trrr_closed
theorem c93tr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53235) c93trl c93trr (by decide +kernel) c93trl_closed c93trr_closed
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 2) c93t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258830) c93tl c93tr (by decide +kernel) c93tl_closed c93tr_closed
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 8906245457
noncomputable def c94tllll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x65940d3c0055d965034d055d765940d345d75d965034d0000065940d340000000000c000000559403000000156503c50000565940d34
noncomputable def c94tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x175ca000713801575d56503d7175d755940f5c15728001c4e00000555940f5c0055d965034f055d765940d3c5d75d965034f0015755940f5c
noncomputable def c94tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 23179038012) c94tllll c94tlllr
noncomputable def c94tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x55d725c4d7291575c07135ca575d701c4d7290055c97135ca400006500c5015d728025c4e00014a255713800000000031404015701c4d729
noncomputable def c94tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1573556597d04000d55965f410053556597d0455cf25565f410001557135ca4000f25565f410053c95597d0575cf25565f41
noncomputable def c94tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 411041888786217) c94tllrl c94tllrr
noncomputable def c94tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 94326081655680) c94tlll c94tllr
noncomputable def c94tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1a69a00001a2669a6800001808000500000a0e000155650283975cd65965f410003596597d04014d65965f411573596597d04014a00000602
noncomputable def c94tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xf7da00025a560055c955c2939a69a00025a567da680009695855d700970a4e005289559810855d700070a4e5d75c001c293975d700970a4e
noncomputable def c94tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 552616262113830) c94tlrll c94tlrlr
noncomputable def c94tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x35f25565a6669a6895596999f69a25565a6635f689559699853df00955a667da6802556998d7da00955a6600f7c0255699973df00955a66
noncomputable def c94tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x69a6996596998535f55965a665cd7d56596998d7da55965a665cd7c95596999a69a55965a667da6956596998035f55965a66
noncomputable def c94tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 91668113414758) c94tlrrl c94tlrrr
noncomputable def c94tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 464655341673062) c94tlrl c94tlrr
noncomputable def c94tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 410999741374273) c94tll c94tlr
noncomputable def c94trlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1a686000009035d728000981c855ca0095607214a180000240d735f65965a6635f6996596998035f65965a6614d7d9659699975ca00002072
noncomputable def c94trllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x175d70095592b00014025564ac01570095592b1575c025564adf69a0002551b000009559405c014a0002551b69a680009546d72a000001c27
noncomputable def c94trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 407506497046787) c94trlll c94trllr
noncomputable def c94trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xf7da0095596b69a68025565adf69a0095596b35f68025565ad75d72556505f000149559417c01572556505f1575c9559417c52a000955c67
noncomputable def c94trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x14f7c955965ad735f2556596b00f7c955965ac035f2556596b7da68955965acd7da2556596b3df68955965ac535f2556596b
noncomputable def c94trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 464655958301035) c94trlrl c94trlrr
noncomputable def c94trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 407506497199191) c94trll c94trlr
noncomputable def c94trrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x53df5596596b14d7d565965ad735f5596596b00f7d565965acf7da5596596b69a69565965adf69a5596596b35f69565965ac035f5596596b
noncomputable def c94trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x53df6596596b14d7d965965ad735f6596596b00f7d965965acf7da6596596b69a69965965adf69a6596596b35f69965965ac035f6596596b
noncomputable def c94trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 408878027528555) c94trrll c94trrlr
noncomputable def c94trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xd6596507f0053d565941fc55cf5596507f5d73d565941fd75cd5596507f00035565941fc014d5596507f15735565941fc000f5596507f
noncomputable def c94trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x5d7280009560d75cf6596507f157280009560c014f6596507f15735965941fd75cd6596507f0003d965941fc55cf6596507f
noncomputable def c94trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1431928459391) c94trrrl c94trrrr
noncomputable def c94trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 408878295964011) c94trrl c94trrr
noncomputable def c94tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 408877218027883) c94trl c94trr
noncomputable def c94t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 552617966459494) c94tl c94tr
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 6 0x25570025c000719659559649559009555650000240000), (unpackWindows 26 3 6 0x5cf7c53df00f7d735f14d7c035f3df68d7da7da69a69a5d75c55d70055d75cf1573c014f0003d75cd15734014d0003575ca15728014a000140000), c94t⟩
theorem c94tllll_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tllll.values = true := by
  decide +kernel
theorem c94tlllr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tlllr.values = true := by
  decide +kernel
theorem c94tlll_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 23179038012) c94tllll c94tlllr (by decide +kernel) c94tllll_closed c94tlllr_closed
theorem c94tllrl_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tllrl.values = true := by
  decide +kernel
theorem c94tllrr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tllrr.values = true := by
  decide +kernel
theorem c94tllr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 411041888786217) c94tllrl c94tllrr (by decide +kernel) c94tllrl_closed c94tllrr_closed
theorem c94tll_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 94326081655680) c94tlll c94tllr (by decide +kernel) c94tlll_closed c94tllr_closed
theorem c94tlrll_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tlrll.values = true := by
  decide +kernel
theorem c94tlrlr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tlrlr.values = true := by
  decide +kernel
theorem c94tlrl_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 552616262113830) c94tlrll c94tlrlr (by decide +kernel) c94tlrll_closed c94tlrlr_closed
theorem c94tlrrl_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tlrrl.values = true := by
  decide +kernel
theorem c94tlrrr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tlrrr.values = true := by
  decide +kernel
theorem c94tlrr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 91668113414758) c94tlrrl c94tlrrr (by decide +kernel) c94tlrrl_closed c94tlrrr_closed
theorem c94tlr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 464655341673062) c94tlrl c94tlrr (by decide +kernel) c94tlrl_closed c94tlrr_closed
theorem c94tl_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 410999741374273) c94tll c94tlr (by decide +kernel) c94tll_closed c94tlr_closed
theorem c94trlll_closed : every (GhostNGram.checkLocal c94M c94S 2) c94trlll.values = true := by
  decide +kernel
theorem c94trllr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94trllr.values = true := by
  decide +kernel
theorem c94trll_closed : every (GhostNGram.checkLocal c94M c94S 2) c94trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 407506497046787) c94trlll c94trllr (by decide +kernel) c94trlll_closed c94trllr_closed
theorem c94trlrl_closed : every (GhostNGram.checkLocal c94M c94S 2) c94trlrl.values = true := by
  decide +kernel
theorem c94trlrr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94trlrr.values = true := by
  decide +kernel
theorem c94trlr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 464655958301035) c94trlrl c94trlrr (by decide +kernel) c94trlrl_closed c94trlrr_closed
theorem c94trl_closed : every (GhostNGram.checkLocal c94M c94S 2) c94trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 407506497199191) c94trll c94trlr (by decide +kernel) c94trll_closed c94trlr_closed
theorem c94trrll_closed : every (GhostNGram.checkLocal c94M c94S 2) c94trrll.values = true := by
  decide +kernel
theorem c94trrlr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94trrlr.values = true := by
  decide +kernel
theorem c94trrl_closed : every (GhostNGram.checkLocal c94M c94S 2) c94trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 408878027528555) c94trrll c94trrlr (by decide +kernel) c94trrll_closed c94trrlr_closed
theorem c94trrrl_closed : every (GhostNGram.checkLocal c94M c94S 2) c94trrrl.values = true := by
  decide +kernel
theorem c94trrrr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94trrrr.values = true := by
  decide +kernel
theorem c94trrr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1431928459391) c94trrrl c94trrrr (by decide +kernel) c94trrrl_closed c94trrrr_closed
theorem c94trr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 408878295964011) c94trrl c94trrr (by decide +kernel) c94trrl_closed c94trrr_closed
theorem c94tr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 408877218027883) c94trl c94trr (by decide +kernel) c94trl_closed c94trr_closed
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 2) c94t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 552617966459494) c94tl c94tr (by decide +kernel) c94tl_closed c94tr_closed
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 8906245497
noncomputable def c95tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff3c003c43f3cf3cc00f3c3fcf3c33003cc3c030000c0c03030cc0cf30
noncomputable def c95tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3c233f0bc0c2f0008c0c230f08fcf1ff3c40cf13c3c7f0f10f3c4c002
noncomputable def c95tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c95tll c95tlr
noncomputable def c95trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0f30cfcf00333fc3bff0e303ccf30efcc3bf00e0c038f00e0cc383f0e
noncomputable def c95trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff3fffcf03f3f0fcf0ff3f000fc033cfff3fcfcc3ff3fffcf03cf
noncomputable def c95tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62451) c95trl c95trr
noncomputable def c95t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249794) c95tl c95tr
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 6 3 2 0xfcf0fc300), c95t⟩
theorem c95tll_closed : every (GhostNGram.checkLocal c95M c95S 2) c95tll.values = true := by
  decide +kernel
theorem c95tlr_closed : every (GhostNGram.checkLocal c95M c95S 2) c95tlr.values = true := by
  decide +kernel
theorem c95tl_closed : every (GhostNGram.checkLocal c95M c95S 2) c95tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c95tll c95tlr (by decide +kernel) c95tll_closed c95tlr_closed
theorem c95trl_closed : every (GhostNGram.checkLocal c95M c95S 2) c95trl.values = true := by
  decide +kernel
theorem c95trr_closed : every (GhostNGram.checkLocal c95M c95S 2) c95trr.values = true := by
  decide +kernel
theorem c95tr_closed : every (GhostNGram.checkLocal c95M c95S 2) c95tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62451) c95trl c95trr (by decide +kernel) c95trl_closed c95trr_closed
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 2) c95t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249794) c95tl c95tr (by decide +kernel) c95tl_closed c95tr_closed
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c96M : Machine 4 := unpackMachine4 8906245537
noncomputable def c96tlll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x30b2f5da2e48b5001266a01462ed16eb02ac049c7ab80002ea11a140016f5d425400000000600000108d06000000b8e06000a288a24e68
noncomputable def c96tllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0x8b50012c76859195e0772085195e0772073484b47b2858e6cdebb144b3aed17f08833aed17f080a56cdebb1484e6cdebb14
noncomputable def c96tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 10791899996900) c96tlll c96tllr
noncomputable def c96tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0x4b068bf833930b303b73199d0b03b731914968bf83390a2a8b74a6100006830a0100007030a0100151272a290a54e3d8ac1
noncomputable def c96tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0x1508d140e7314963af510a280000c020014000140e7314933af5158e5a3d8b4984e5a3d8b492b14933af512b14963af51
noncomputable def c96tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 9004008833849) c96tlrl c96tlrr
noncomputable def c96tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 199169) c96tll c96tlr
noncomputable def c96trll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0x8b50009b4d22ac04915c8a0a548a2609e8b5c01298ce8b5000950720a2aea130360a28897343aaf300003c4a1462f5d5886
noncomputable def c96trlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0x30b2cde8d768306ed19cfe4b3af5d8546833af5d854673144b4a8f658e55e0a4ee84e55e0a4ee2b1449ca8f64b06ed19cfe
noncomputable def c96trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 1414903471326) c96trll c96trlr
noncomputable def c96trrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0xa8a000024279878000120300008971c170a28009221b8b5c012998e59195d9917a85195d9917a73484ab958214180001203
noncomputable def c96trrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0x8d204abc1678b5c4abb3332b155d9bd5f73155d9bd5faf30009567b00144912e2b60b800938471468491445fa52800968af
noncomputable def c96trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 11641508865063) c96trrl c96trrr
noncomputable def c96tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 10791858113910) c96trl c96trr
noncomputable def c96t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 5562569742) c96tl c96tr
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 2 7 0x15e0b37af5d5766ed112d04ab228aea1127089700484912e3908d0024000), (unpackWindows 23 2 7 0x22d78b51cd283392ceaf321465919cc52b1674283052c184e56392ac0c2c14945180a5428a0014000), c96t⟩
theorem c96tlll_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tlll.values = true := by
  decide +kernel
theorem c96tllr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tllr.values = true := by
  decide +kernel
theorem c96tll_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 10791899996900) c96tlll c96tllr (by decide +kernel) c96tlll_closed c96tllr_closed
theorem c96tlrl_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tlrl.values = true := by
  decide +kernel
theorem c96tlrr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tlrr.values = true := by
  decide +kernel
theorem c96tlr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 9004008833849) c96tlrl c96tlrr (by decide +kernel) c96tlrl_closed c96tlrr_closed
theorem c96tl_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 199169) c96tll c96tlr (by decide +kernel) c96tll_closed c96tlr_closed
theorem c96trll_closed : every (GhostNGram.checkLocal c96M c96S 1) c96trll.values = true := by
  decide +kernel
theorem c96trlr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96trlr.values = true := by
  decide +kernel
theorem c96trl_closed : every (GhostNGram.checkLocal c96M c96S 1) c96trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 1414903471326) c96trll c96trlr (by decide +kernel) c96trll_closed c96trlr_closed
theorem c96trrl_closed : every (GhostNGram.checkLocal c96M c96S 1) c96trrl.values = true := by
  decide +kernel
theorem c96trrr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96trrr.values = true := by
  decide +kernel
theorem c96trr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 11641508865063) c96trrl c96trrr (by decide +kernel) c96trrl_closed c96trrr_closed
theorem c96tr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 10791858113910) c96trl c96trr (by decide +kernel) c96trl_closed c96trr_closed
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 5562569742) c96tl c96tr (by decide +kernel) c96tl_closed c96tr_closed
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 8906245577
noncomputable def c97tll : GhostNGram.LocalTree 4 := unpackTree4 2 7 5 16 0xa4cc336aa100006030a010014f2126296b08010a3207cd92ce62e05f004ac66e800000030a017cbe3cc96d40a4e3cc96d438be3cc96d46b080105688000000006000000a8c06000a2879e425826a0498669838d92ce62e0
noncomputable def c97tlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 15 0x6b0800944628af00003442001664b384e0014a8c140e0a280000c020014000140e0a287952c3226d48518b0926d482b8b095ed482b8b0938bd6336b0138fa7315ed97cfa7315ed97cbd6336b015ed48518b09
noncomputable def c97tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 717917085401) c97tll c97tlr
noncomputable def c97trl : GhostNGram.LocalTree 4 := unpackTree4 2 7 5 16 0x5f004a5753a38d92c771327cd92c7713238fa3cc6d2e5ed44ac84ce0a723cc6d2e7cfa3cc6d2e7cbd2ce80c67cfa64b7cbe38bd2ce80c60a7264b7cbe0a4c79e50866b1401078ae6b0800990b238fa64b7cbe26d449884ce
noncomputable def c97trr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 15 0x6ce04a59d1f26d52c799175ed52c7991780e80095897145848f3c578af00094a6b6b144a58ef3001448f2a2b84880002027852000020270000795181714180001203786800012030a280091e1b5098009303f
noncomputable def c97tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7358353799494) c97trl c97trr
noncomputable def c97t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 2654366289018) c97tl c97tr
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 2 7 0x12ce8f312c712b04a51e784981e54010123ca8c0024000), (unpackWindows 18 2 7 0x6b15ac25f01f3e38fa2bc7cd8e365ed49b57cbce2f26a029c0a4c28a0014000), c97t⟩
theorem c97tll_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tll.values = true := by
  decide +kernel
theorem c97tlr_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tlr.values = true := by
  decide +kernel
theorem c97tl_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 717917085401) c97tll c97tlr (by decide +kernel) c97tll_closed c97tlr_closed
theorem c97trl_closed : every (GhostNGram.checkLocal c97M c97S 1) c97trl.values = true := by
  decide +kernel
theorem c97trr_closed : every (GhostNGram.checkLocal c97M c97S 1) c97trr.values = true := by
  decide +kernel
theorem c97tr_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7358353799494) c97trl c97trr (by decide +kernel) c97trl_closed c97trr_closed
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 2654366289018) c97tl c97tr (by decide +kernel) c97tl_closed c97tr_closed
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 8906245597
noncomputable def c98tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3cc0033cf0cc00f3033cc3cc3000cc3c030000c0c030330c0c330
noncomputable def c98tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0f1033c400f10c3c4f0f10fcf0ff3c3ccf3f33c03cf3ff3c
noncomputable def c98tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c98tlll c98tllr
noncomputable def c98tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf0230308c302f0c08cf02f0008cc023f3c7fcf13000bcc02
noncomputable def c98tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0e3f038300e3c03bf00ef0f08cfc23330bccc230f0bcfc2
noncomputable def c98tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245954) c98tlrl c98tlrr
noncomputable def c98tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c98tll c98tlr
noncomputable def c98trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f33c03cf0033c30cf03330fc38ff0e0cc38f30efcc3bff0e
noncomputable def c98trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f33cfcf03f330fcfc3f3333cfccf3f03cc0cf3c33cc03f3
noncomputable def c98trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c98trll c98trlr
noncomputable def c98trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3030fc3c3ffff3c003f0c0ff3fcc3ff303fcf0ff333fccfff3
noncomputable def c98trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffcffff3c0fcfc3f3c3fcf3f33ffccf0333f0ccf0f33f03cf
noncomputable def c98trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196815) c98trrl c98trrr
noncomputable def c98tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259059) c98trl c98trr
noncomputable def c98t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261134) c98tl c98tr
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 6 3 2 0xfcf0fc300), c98t⟩
theorem c98tlll_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tlll.values = true := by
  decide +kernel
theorem c98tllr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tllr.values = true := by
  decide +kernel
theorem c98tll_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c98tlll c98tllr (by decide +kernel) c98tlll_closed c98tllr_closed
theorem c98tlrl_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tlrl.values = true := by
  decide +kernel
theorem c98tlrr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tlrr.values = true := by
  decide +kernel
theorem c98tlr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245954) c98tlrl c98tlrr (by decide +kernel) c98tlrl_closed c98tlrr_closed
theorem c98tl_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c98tll c98tlr (by decide +kernel) c98tll_closed c98tlr_closed
theorem c98trll_closed : every (GhostNGram.checkLocal c98M c98S 2) c98trll.values = true := by
  decide +kernel
theorem c98trlr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98trlr.values = true := by
  decide +kernel
theorem c98trl_closed : every (GhostNGram.checkLocal c98M c98S 2) c98trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c98trll c98trlr (by decide +kernel) c98trll_closed c98trlr_closed
theorem c98trrl_closed : every (GhostNGram.checkLocal c98M c98S 2) c98trrl.values = true := by
  decide +kernel
theorem c98trrr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98trrr.values = true := by
  decide +kernel
theorem c98trr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196815) c98trrl c98trrr (by decide +kernel) c98trrl_closed c98trrr_closed
theorem c98tr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259059) c98trl c98trr (by decide +kernel) c98trl_closed c98trr_closed
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 2) c98t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261134) c98tl c98tr (by decide +kernel) c98tl_closed c98tr_closed
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 15306245237
noncomputable def c99tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c43cccf30fcc03330cc00c000cc030ccc
noncomputable def c99tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff3f33fcc3ff03cf0f3c008c0e00cc3f3
noncomputable def c99t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c99tl c99tr
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c99t⟩
theorem c99tl_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tl.values = true := by
  decide +kernel
theorem c99tr_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tr.values = true := by
  decide +kernel
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 1) c99t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c99tl c99tr (by decide +kernel) c99tl_closed c99tr_closed
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 15306245277
noncomputable def c100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e033b002003b00e03c70f100c0ccc3f30002
noncomputable def c100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff3f33fcc3ff03cf0f30f3b3ce00cc3f3
noncomputable def c100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c100tl c100tr
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c100t⟩
theorem c100tl_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tl.values = true := by
  decide +kernel
theorem c100tr_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tr.values = true := by
  decide +kernel
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 1) c100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c100tl c100tr (by decide +kernel) c100tl_closed c100tr_closed
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 15306245337
noncomputable def c101tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300e0f038c00233008cf020cf303fcc000c00c3003c3000f1
noncomputable def c101tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fff0ff333fcc3ff3333cf03f3c30cf0f33303cc33f3
noncomputable def c101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196659) c101tl c101tr
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c101t⟩
theorem c101tl_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tl.values = true := by
  decide +kernel
theorem c101tr_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tr.values = true := by
  decide +kernel
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 2) c101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196659) c101tl c101tr (by decide +kernel) c101tl_closed c101tr_closed
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 15306245377
noncomputable def c102tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a8c000120d9860000483c330000194800c0131652061800531780550000302000a00014380078131a4c000000006030cb8000a240000000ca040002634c3e
noncomputable def c102tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x18601319e3000119c678f0cc00098b3003098ce2cc1860009bc7000098cde5c055000989b000134a520c0004669483000138cd20c00281319ab
noncomputable def c102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 38966403) c102tl c102tr
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4e334c6719c4098c6699a5294a40048000), (unpackWindows 6 3 5 0x30cc0018061802a80028000), c102t⟩
theorem c102tl_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tl.values = true := by
  decide +kernel
theorem c102tr_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tr.values = true := by
  decide +kernel
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 2) c102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 38966403) c102tl c102tr (by decide +kernel) c102tl_closed c102tr_closed
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 15306245477
noncomputable def c103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cef0380cec03b0020038c0ec3c7ffc03c7cfc00c0cfc3ff0002
noncomputable def c103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffcff3ffcf3ff0fcc0f3c3cffce0f3b3ce00cf3f3
noncomputable def c103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c103tl c103tr
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c103t⟩
theorem c103tl_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tl.values = true := by
  decide +kernel
theorem c103tr_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tr.values = true := by
  decide +kernel
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c103tl c103tr (by decide +kernel) c103tl_closed c103tr_closed
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 15306245497
noncomputable def c104t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0ff03ffc33f3fc0ccc0f33c3fcc0020c03833fc000c3f03c003c70033
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3300), c104t⟩
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 2) c104t.values = true := by
  decide +kernel
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 15306245537
noncomputable def c105tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1f39ceb300078131acc001f19ceb300002635cbc0000000060000046b918000013ae46000004e75cbc
noncomputable def c105tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x632c0002c98002c6b950e000b3ae543ad6b000030200015c8ca04055000030265ac0000c08002800050e
noncomputable def c105tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c105tlll c105tllr
noncomputable def c105tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x632d39ced3ad6b4673b4e531939ced398cb4673b4eb5ac98ced394c64673b4e65ad19ced398cb2633b4eb5ac04c6d394c62633b4e632c04c6d394c60009b4665ac0026d1ad6b0009b4665ac04c6d3996b2633b4e
noncomputable def c105tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3121099049766) c105tll c105tlr
noncomputable def c105trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2a9919ce6cc00281319ab000b39ce6ad96b000989b000139cde5c055000989bb5ac002626ed630000483015539d5998aa300004832a9939cd95ad6b4e73b4e2a9804c5958aa64673656015498d59980002633797
noncomputable def c105trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xb5ad39ce76d8cb4e739db65ad39ce76ed6b46739db632d19ce76d96b46739db531939ce76ed6b26339db632c98ce76d96b26339dbb5ac04c676caa64e739b3632c04c676d96b01319db531898ce76d4c646739db
noncomputable def c105tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22899276211) c105trl c105trr
noncomputable def c105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1746791775054) c105tl c105tr
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x275cc6b99cea98d6739c6734c6604c40048000), (unpackWindows 8 3 5 0xb5accb598cb298c2a9802a80028000), c105t⟩
theorem c105tlll_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tlll.values = true := by
  decide +kernel
theorem c105tllr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tllr.values = true := by
  decide +kernel
theorem c105tll_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c105tlll c105tllr (by decide +kernel) c105tlll_closed c105tllr_closed
theorem c105tlr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tlr.values = true := by
  decide +kernel
theorem c105tl_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3121099049766) c105tll c105tlr (by decide +kernel) c105tll_closed c105tlr_closed
theorem c105trl_closed : every (GhostNGram.checkLocal c105M c105S 2) c105trl.values = true := by
  decide +kernel
theorem c105trr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105trr.values = true := by
  decide +kernel
theorem c105tr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22899276211) c105trl c105trr (by decide +kernel) c105trl_closed c105trr_closed
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 2) c105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1746791775054) c105tl c105tr (by decide +kernel) c105tl_closed c105tr_closed
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 15306245577
noncomputable def c106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33b0020038c0e03c70f100c0cfc3ff0002
noncomputable def c106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffcfccff30fff0f3cf3803303cc3f3
noncomputable def c106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c106tl c106tr
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c106t⟩
theorem c106tl_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tl.values = true := by
  decide +kernel
theorem c106tr_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tr.values = true := by
  decide +kernel
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c106tl c106tr (by decide +kernel) c106tl_closed c106tr_closed
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 21706245217
noncomputable def c107tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x554631a36015497c68d80553e31a3694a40002498002be2d50e000b18b543a929000092694a40000c0800045a328101540000c08000462d180000000006000003e2d1800000000ca04002800050e
noncomputable def c107tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5524f8c6518aaa3e3194694a4f8c651954925f19462aa897c651a9293e3194694a497c6519549012f9462aa804be51a529012f946a4a400264f9549000993ea4a404be51a92925f1946
noncomputable def c107tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2553626532158) c107tll c107tlr
noncomputable def c107trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x94a404be32e929012f8cb000a04be2ae529000979ba4a40025e6c002c6318ab000118c5a5e5230000483000097c5a5caaa4631946a4a518c651954946319462a8c000120c055000979b
noncomputable def c107trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x154f8c634c05546318d3552518c632e52946318cba4a518c632caaa46318cb5524f8c632e5293e318cba4a4f8c632d54925f18cb94a497c632e92925f18cb2aa897c632caaa3e318cb
noncomputable def c107tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1462706043083) c107trl c107trr
noncomputable def c107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2553700096326) c107tl c107tr
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x8c62f8c52f8812f8c5af8b40048000), (unpackWindows 7 3 5 0x5551549525294a402a80028000), c107t⟩
theorem c107tll_closed : every (GhostNGram.checkLocal c107M c107S 2) c107tll.values = true := by
  decide +kernel
theorem c107tlr_closed : every (GhostNGram.checkLocal c107M c107S 2) c107tlr.values = true := by
  decide +kernel
theorem c107tl_closed : every (GhostNGram.checkLocal c107M c107S 2) c107tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2553626532158) c107tll c107tlr (by decide +kernel) c107tll_closed c107tlr_closed
theorem c107trl_closed : every (GhostNGram.checkLocal c107M c107S 2) c107trl.values = true := by
  decide +kernel
theorem c107trr_closed : every (GhostNGram.checkLocal c107M c107S 2) c107trr.values = true := by
  decide +kernel
theorem c107tr_closed : every (GhostNGram.checkLocal c107M c107S 2) c107tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1462706043083) c107trl c107trr (by decide +kernel) c107trl_closed c107trr_closed
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 2) c107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2553700096326) c107tl c107tr (by decide +kernel) c107tl_closed c107tr_closed
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 22986245217
noncomputable def c108tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x94a400264fa929000993e000af8c68da9290000926000a97c68d8002c631a36000a0001438055000030294a40000c080003e2d281000000006000000003281000118b4a065290000926
noncomputable def c108tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5a3e3194694a518c651a9293e31946016897c651a5293e319462d24f8c651a52925f1946a4a497c6518b49012f94694a404be51a929012f946016804be518b4925f1946
noncomputable def c108tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 775510071614) c108tll c108tlr
noncomputable def c108trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2929012f8cb2d2404be32c002812f8ab94a40025e6e929000979b94a404be32c00025f1697000118c5a5caa300004832d2518c651805a4631946948c000120c055000979b
noncomputable def c108trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2be318d3000b18c634cb4946318cb94a518c632e92946318cb016918c632e9293e318cb2d24f8c632c05a25f18cba4a497c632cb4925f18cb94a4f8c632c05a3e318cb
noncomputable def c108tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2553666279627) c108trl c108trr
noncomputable def c108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2828578003270) c108tl c108tr
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2318be314be204bc0048000), (unpackWindows 7 3 5 0x2d0b49525294a402a80028000), c108t⟩
theorem c108tll_closed : every (GhostNGram.checkLocal c108M c108S 2) c108tll.values = true := by
  decide +kernel
theorem c108tlr_closed : every (GhostNGram.checkLocal c108M c108S 2) c108tlr.values = true := by
  decide +kernel
theorem c108tl_closed : every (GhostNGram.checkLocal c108M c108S 2) c108tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 775510071614) c108tll c108tlr (by decide +kernel) c108tll_closed c108tlr_closed
theorem c108trl_closed : every (GhostNGram.checkLocal c108M c108S 2) c108trl.values = true := by
  decide +kernel
theorem c108trr_closed : every (GhostNGram.checkLocal c108M c108S 2) c108trr.values = true := by
  decide +kernel
theorem c108tr_closed : every (GhostNGram.checkLocal c108M c108S 2) c108tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2553666279627) c108trl c108trr (by decide +kernel) c108trl_closed c108trr_closed
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 2) c108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2828578003270) c108tl c108tr (by decide +kernel) c108tl_closed c108tr_closed
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 586573297
noncomputable def c109t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00230380f100c0c3000300cd
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c109t⟩
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  decide +kernel
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 1034573297
noncomputable def c110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc73f133c40f1c3c7cf100300f0c3c0c3000c3030f0c300c
noncomputable def c110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cce00cfc0ec038c0e333bccd000b0cdffc40cd3337002
noncomputable def c110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c110tl c110tr
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c110t⟩
theorem c110tl_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tl.values = true := by
  decide +kernel
theorem c110tr_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tr.values = true := by
  decide +kernel
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c110tl c110tr (by decide +kernel) c110tl_closed c110tr_closed
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 1162573297
noncomputable def c111tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc080f103370023cc000c00c0c300cc030c
noncomputable def c111tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f300cc33303ccc0ec3083c2cf08f0e
noncomputable def c111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c111tl c111tr
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c111t⟩
theorem c111tl_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tl.values = true := by
  decide +kernel
theorem c111tr_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tr.values = true := by
  decide +kernel
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c111tl c111tr (by decide +kernel) c111tl_closed c111tr_closed
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 1226573297
noncomputable def c112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc0e00cc0f303c40cd00c0c300033002
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c112t⟩
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  decide +kernel
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 138573397
noncomputable def c113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0023008c0e00c40f100c0c3000300cd
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c113t⟩
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  decide +kernel
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 394573397
noncomputable def c114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00230380f100c0c3000300cd
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c114t⟩
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  decide +kernel
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 458573397
noncomputable def c115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0023008c0e00c40f100c0c3000300cd
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c115t⟩
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  decide +kernel
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 522573397
noncomputable def c116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3000b00230380f100c0c3000300cd
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c116t⟩
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  decide +kernel
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 586573397
noncomputable def c117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00230380f100c0c3000300cd
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c117t⟩
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  decide +kernel
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 842573397
noncomputable def c118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c008c0230380f100c0c3000300cd
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c118t⟩
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  decide +kernel
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 1034573397
noncomputable def c119tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c0000c30cc0f330003c0cc300f0c03030000c0c0303c0c0fc30
noncomputable def c119tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf337000200fc400cd0c33400f10c3c4c30c03030cc0c003303cf1
noncomputable def c119tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49164) c119tll c119tlr
noncomputable def c119trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3308c00ec030bc0c2c330b030230c08cc02f000b0c02f300bc302
noncomputable def c119trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0cc03330f33800330c0ccc30e3cc383c0e3c038cc0e3f03830ce
noncomputable def c119tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c119trl c119trr
noncomputable def c119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c119tl c119tr
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0x3c3300), c119t⟩
theorem c119tll_closed : every (GhostNGram.checkLocal c119M c119S 2) c119tll.values = true := by
  decide +kernel
theorem c119tlr_closed : every (GhostNGram.checkLocal c119M c119S 2) c119tlr.values = true := by
  decide +kernel
theorem c119tl_closed : every (GhostNGram.checkLocal c119M c119S 2) c119tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49164) c119tll c119tlr (by decide +kernel) c119tll_closed c119tlr_closed
theorem c119trl_closed : every (GhostNGram.checkLocal c119M c119S 2) c119trl.values = true := by
  decide +kernel
theorem c119trr_closed : every (GhostNGram.checkLocal c119M c119S 2) c119trr.values = true := by
  decide +kernel
theorem c119tr_closed : every (GhostNGram.checkLocal c119M c119S 2) c119tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c119trl c119trr (by decide +kernel) c119trl_closed c119trr_closed
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 2) c119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c119tl c119tr (by decide +kernel) c119tl_closed c119tr_closed
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 1162573397
noncomputable def c120t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333038f0e030b002cc0b0c203c400c0c3033000c0c303cc00cd
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c120t⟩
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 1) c120t.values = true := by
  decide +kernel
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 1226573397
noncomputable def c121t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc0e00cc0f303c40cd00c0c300033002
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c121t⟩
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  decide +kernel
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 394573597
noncomputable def c122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c380c3c30b002cc08c0e03c403c0cf033000c0c303cc00cd
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c122t⟩
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 1) c122t.values = true := by
  decide +kernel
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 458573597
noncomputable def c123t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33038f0ec30b002cc08cc203c433c0cc4f3000c0c3000f00cd
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c123t⟩
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 1) c123t.values = true := by
  decide +kernel
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 522573597
noncomputable def c124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c380c3c308302cc08c0e033433c03c4f3000c0c3000f3002
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c124t⟩
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  decide +kernel
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 586573597
noncomputable def c125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3000c303303b302c308f0e033433c03c4f3000c0c3000f3002
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c125t⟩
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 1) c125t.values = true := by
  decide +kernel
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 1034573597
noncomputable def c126tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2ab114c6ac2eab8012aa8c32e004aaa30cbc931aa82aaf24c6aa2eabc931aa82aae004aaa30cbc531aa82aaf14c6aa2eabc531aa8000a001aaa00000000180000064c46000004531180000b14c6aa0002c931aa8
noncomputable def c126tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2ea745314d4001d14c5350aa745314d4ba9c64c535000719314d42a9c64c53530c719314d4c330004aac0aac0012ab0bab0004aac2eac4931ab0c33114c6ac0aac4931ab0c33124c6ac000700064d4
noncomputable def c126tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3207339383472) c126tlll c126tllr
noncomputable def c126tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1586263575d55d498d5d75975263575d000098d5c54000262328100000355c54055263575dc31c0049350aa700124d4ba9c0049352ea749314d4001d24c5350aa749314d4c31d24c53500000003281
noncomputable def c126tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x19860255be165d40956f855860255be101540956f855862635be1661898d6f855750255be155d498d6f85986025575d015498d6f85975025575d01540955d75575025575d56180955d759752635be1
noncomputable def c126tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1753997334365) c126tlrl c126tlrr
noncomputable def c126tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3352026092756) c126tll c126tlr
noncomputable def c126trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2ab124c589aeac4531626c33114c589b0cc19316262ab064c589aeac19316262ab114c589aeac000662666180002468aac0006626000b24c5438002800050e000a64c5438002c53150e5618000246b0cc0006626
noncomputable def c126trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x550249c46561898a71199862629c4655d498a711998600c9c46015498a71199752629c4665d4032711805500c9c4655d4032711aeac0012626c33124c5898aac0012626c330004989958600c9c46
noncomputable def c126trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3207343576614) c126trll c126trlr
noncomputable def c126trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2eabc931556c32f14c5558aabc9315562aaf14c555aeab9931556c32e64c555aeabc53155666180002529975000094a561800025299860249c4665d409271195860249c4655d40002528aab9931556
noncomputable def c126trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x198602498bb65d409262ed58602498bb015409262ed58626298bb661898a62ed57502498bb55d498a62ec00026298bb015498a62ef0cb80125562aae004955aeab8012556000003262ed97526298bb
noncomputable def c126trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3353238246742) c126trrl c126trrr
noncomputable def c126tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474518359110) c126trl c126trr
noncomputable def c126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014530) c126tl c126tr
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x12926314c4c9882494c5203240030000), (unpackWindows 13 3 5 0x6198bab055630cbdd572aaecc3158632ea55d402a80028000), c126t⟩
theorem c126tlll_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tlll.values = true := by
  decide +kernel
theorem c126tllr_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tllr.values = true := by
  decide +kernel
theorem c126tll_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3207339383472) c126tlll c126tllr (by decide +kernel) c126tlll_closed c126tllr_closed
theorem c126tlrl_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tlrl.values = true := by
  decide +kernel
theorem c126tlrr_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tlrr.values = true := by
  decide +kernel
theorem c126tlr_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1753997334365) c126tlrl c126tlrr (by decide +kernel) c126tlrl_closed c126tlrr_closed
theorem c126tl_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3352026092756) c126tll c126tlr (by decide +kernel) c126tll_closed c126tlr_closed
theorem c126trll_closed : every (GhostNGram.checkLocal c126M c126S 2) c126trll.values = true := by
  decide +kernel
theorem c126trlr_closed : every (GhostNGram.checkLocal c126M c126S 2) c126trlr.values = true := by
  decide +kernel
theorem c126trl_closed : every (GhostNGram.checkLocal c126M c126S 2) c126trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3207343576614) c126trll c126trlr (by decide +kernel) c126trll_closed c126trlr_closed
theorem c126trrl_closed : every (GhostNGram.checkLocal c126M c126S 2) c126trrl.values = true := by
  decide +kernel
theorem c126trrr_closed : every (GhostNGram.checkLocal c126M c126S 2) c126trrr.values = true := by
  decide +kernel
theorem c126trr_closed : every (GhostNGram.checkLocal c126M c126S 2) c126trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3353238246742) c126trrl c126trrr (by decide +kernel) c126trrl_closed c126trrr_closed
theorem c126tr_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474518359110) c126trl c126trr (by decide +kernel) c126trl_closed c126trr_closed
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 2) c126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014530) c126tl c126tr (by decide +kernel) c126tl_closed c126tr_closed
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 1162573597
noncomputable def c127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccc0e3c383c2cc0b0c2cf080cd0cf00f13cc003030c033000f3002
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c127t⟩
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  decide +kernel
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 1226573597
noncomputable def c128t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c008c0e03cc0f100c0c3000f00cd
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c128t⟩
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  decide +kernel
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 586581297
noncomputable def c129t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e000c0cdc008c0200c40f100c0c30003000d
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c129t⟩
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 1) c129t.values = true := by
  decide +kernel
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 1226581297
noncomputable def c130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fccc0ec008c0200cc0f1003400c00c0c3000c40cd
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c130t⟩
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  decide +kernel
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 74581397
noncomputable def c131t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e000c0cdc008c0200c40f100c0c30003000d
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c131t⟩
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  decide +kernel
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 138581397
noncomputable def c132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e000c0cdc008c0200c40f100c0c30003000d
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c132t⟩
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  decide +kernel
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 202581397
noncomputable def c133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038003000b00230080f1003400c00c0c3000c40cd
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c133t⟩
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  decide +kernel
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 266581397
noncomputable def c134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e000c0cdc008c0200c40f100c0c30003000d
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c134t⟩
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 1) c134t.values = true := by
  decide +kernel
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 394581397
noncomputable def c135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e000c0cdc008c0200c40f100c0c30003000d
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c135t⟩
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  decide +kernel
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 458581397
noncomputable def c136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e000c0cdc008c0200c40f100c0c30003000d
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c136t⟩
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  decide +kernel
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 522581397
noncomputable def c137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038003000b00230080f1003400c00c0c3000c40cd
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c137t⟩
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  decide +kernel
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 586581397
noncomputable def c138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e000c0cdc008c0200c40f100c0c30003000d
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c138t⟩
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  decide +kernel
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 714581397
noncomputable def c139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e00cc0cdc008c0200c40f100c0c30003000d
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c139t⟩
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 1) c139t.values = true := by
  decide +kernel
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 842581397
noncomputable def c140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e00cc0cdc008c0200c40f100c0c30003000d
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c140t⟩
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  decide +kernel
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 906581397
noncomputable def c141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0340f1c3c400d003300c00c0c30f0c0031
noncomputable def c141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc033c0ccc33c008c02c334ccdf334c0e
noncomputable def c141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c141tl c141tr
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c141t⟩
theorem c141tl_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tl.values = true := by
  decide +kernel
theorem c141tr_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tr.values = true := by
  decide +kernel
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c141tl c141tr (by decide +kernel) c141tl_closed c141tr_closed
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 1034581397
noncomputable def c142tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0f030fc0c03030000c0c030f00c33030
noncomputable def c142tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0033f0f00003330f0303c3c0f00c3c0f0f0
noncomputable def c142tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196848) c142tlll c142tllr
noncomputable def c142tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc4f0f1fc3c430f1c00c400f1c03c730f1
noncomputable def c142tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0037f3f10003733f130fc7c3f10cfc4f3f1
noncomputable def c142tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197617) c142tlrl c142tlrr
noncomputable def c142tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c142tll c142tlr
noncomputable def c142trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33430cdcc334c0cdf003400cdc0337c0cd
noncomputable def c142trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3733cd3cf37c3cd00f3703cd30f3433cd
noncomputable def c142trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c142trll c142trlr
noncomputable def c142trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf00cf0033300cff0cecc338f0ce000cff00e0c038f00e30038c002f00083002f003830ce
noncomputable def c142tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196610) c142trl c142trr
noncomputable def c142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c142tl c142tr
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c142t⟩
theorem c142tlll_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tlll.values = true := by
  decide +kernel
theorem c142tllr_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tllr.values = true := by
  decide +kernel
theorem c142tll_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196848) c142tlll c142tllr (by decide +kernel) c142tlll_closed c142tllr_closed
theorem c142tlrl_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tlrl.values = true := by
  decide +kernel
theorem c142tlrr_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tlrr.values = true := by
  decide +kernel
theorem c142tlr_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197617) c142tlrl c142tlrr (by decide +kernel) c142tlrl_closed c142tlrr_closed
theorem c142tl_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c142tll c142tlr (by decide +kernel) c142tll_closed c142tlr_closed
theorem c142trll_closed : every (GhostNGram.checkLocal c142M c142S 2) c142trll.values = true := by
  decide +kernel
theorem c142trlr_closed : every (GhostNGram.checkLocal c142M c142S 2) c142trlr.values = true := by
  decide +kernel
theorem c142trl_closed : every (GhostNGram.checkLocal c142M c142S 2) c142trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c142trll c142trlr (by decide +kernel) c142trll_closed c142trlr_closed
theorem c142trr_closed : every (GhostNGram.checkLocal c142M c142S 2) c142trr.values = true := by
  decide +kernel
theorem c142tr_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196610) c142trl c142trr (by decide +kernel) c142trl_closed c142trr_closed
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 2) c142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c142tl c142tr (by decide +kernel) c142tl_closed c142tr_closed
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 1098581397
noncomputable def c143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e00cc0cdc008c0200c40f100c0c30003000d
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c143t⟩
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  decide +kernel
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 1162581397
noncomputable def c144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xd0c340310cc40f13cc000c00c0c300cc030c
noncomputable def c144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccc23038f0e3c080c2c008c02cc0b0c2
noncomputable def c144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c144tl c144tr
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c144t⟩
theorem c144tl_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tl.values = true := by
  decide +kernel
theorem c144tr_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tr.values = true := by
  decide +kernel
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c144tl c144tr (by decide +kernel) c144tl_closed c144tr_closed
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 1226581397
noncomputable def c145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fccc0ec008c0200cc0f1003400c00c0c3000c40cd
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c145t⟩
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  decide +kernel
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 74581597
noncomputable def c146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e030c0cdc008c0200c40f100c0c3000f000d
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c146t⟩
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  decide +kernel
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 138581597
noncomputable def c147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e030c0cdc008c0200c40f100c0c3000f000d
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c147t⟩
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  decide +kernel
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 202581597
noncomputable def c148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e030cc02000b00200380f1003403c00c0c3000c40cd
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c148t⟩
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  decide +kernel
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 394581597
noncomputable def c149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x340310cc40f13cc003c00c0c300cc033c
noncomputable def c149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ccc23038f0ecc08f020337002300b0c2
noncomputable def c149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c149tl c149tr
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c149t⟩
theorem c149tl_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tl.values = true := by
  decide +kernel
theorem c149tr_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tr.values = true := by
  decide +kernel
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c149tl c149tr (by decide +kernel) c149tl_closed c149tr_closed
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 458581597
noncomputable def c150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3433103c400d00f033c00c0c303cc0031
noncomputable def c150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33308c0e3c38f02c008c02cc0b0c2
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c150t⟩
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tl.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tr.values = true := by
  decide +kernel
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 522581597
noncomputable def c151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3433103c400d00f033c00c0c303cc0031
noncomputable def c151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ccc23038f0ecc08f02c008c020c0b0c2
noncomputable def c151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c151tl c151tr
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c151t⟩
theorem c151tl_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tl.values = true := by
  decide +kernel
theorem c151tr_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tr.values = true := by
  decide +kernel
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 1) c151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c151tl c151tr (by decide +kernel) c151tl_closed c151tr_closed
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 586581597
noncomputable def c152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30d033433103c400d00f033c00c0c303cc0031
noncomputable def c152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cf0e000c303c308cc2300b3023c08c0e
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c152t⟩
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tl.values = true := by
  decide +kernel
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tr.values = true := by
  decide +kernel
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 778581597
noncomputable def c153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc034c0d03c70f1003703c00c7c3000c0c3000f3031
noncomputable def c153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3ccc0e03cf0f3f33700203370cd3334c02
noncomputable def c153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c153tl c153tr
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c153t⟩
theorem c153tl_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tl.values = true := by
  decide +kernel
theorem c153tr_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tr.values = true := by
  decide +kernel
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c153tl c153tr (by decide +kernel) c153tl_closed c153tr_closed
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 842581597
noncomputable def c154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e03cc0cdc008c0200c40f100c0c3000f000d
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c154t⟩
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  decide +kernel
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 1034581597
noncomputable def c155tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x31000f3003c3cfc033f0ccfc3f3f030fc003f0c0fc03030000c30030cc0c3c3f0
noncomputable def c155tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc003400cdfffc73ff13ffc4000df3fc70ff133fc7c0f1c03c4c0f103fc43ff1
noncomputable def c155tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c155tll c155tlr
noncomputable def c155trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x23ff37ffcd0ff34cfcdf3f373fcd03f34c3cdf0f3403cd30337c0cdc0f370fcd
noncomputable def c155trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303cfc0f3003ccf3cefcf3b00f30cf38c0cef0338300e0c00b000ecc03b33ce
noncomputable def c155tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c155trl c155trr
noncomputable def c155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196813) c155tl c155tr
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c155t⟩
theorem c155tll_closed : every (GhostNGram.checkLocal c155M c155S 2) c155tll.values = true := by
  decide +kernel
theorem c155tlr_closed : every (GhostNGram.checkLocal c155M c155S 2) c155tlr.values = true := by
  decide +kernel
theorem c155tl_closed : every (GhostNGram.checkLocal c155M c155S 2) c155tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c155tll c155tlr (by decide +kernel) c155tll_closed c155tlr_closed
theorem c155trl_closed : every (GhostNGram.checkLocal c155M c155S 2) c155trl.values = true := by
  decide +kernel
theorem c155trr_closed : every (GhostNGram.checkLocal c155M c155S 2) c155trr.values = true := by
  decide +kernel
theorem c155tr_closed : every (GhostNGram.checkLocal c155M c155S 2) c155tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c155trl c155trr (by decide +kernel) c155trl_closed c155trr_closed
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 2) c155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196813) c155tl c155tr (by decide +kernel) c155tl_closed c155tr_closed
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 1098581597
noncomputable def c156tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1c0f003103c7c3000c303030c003c
noncomputable def c156tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33400dc034ff1f3c43f1cfc7ff1
noncomputable def c156tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c156tll c156tlr
noncomputable def c156trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc02ff34002c00b3cd3337ccd0f34fcd
noncomputable def c156trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf0f333cfcce303bc0e33380f3
noncomputable def c156tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c156trl c156trr
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c156t⟩
theorem c156tll_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tll.values = true := by
  decide +kernel
theorem c156tlr_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tlr.values = true := by
  decide +kernel
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c156tll c156tlr (by decide +kernel) c156tll_closed c156tlr_closed
theorem c156trl_closed : every (GhostNGram.checkLocal c156M c156S 1) c156trl.values = true := by
  decide +kernel
theorem c156trr_closed : every (GhostNGram.checkLocal c156M c156S 1) c156trr.values = true := by
  decide +kernel
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c156trl c156trr (by decide +kernel) c156trl_closed c156trr_closed
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 1162581597
noncomputable def c157tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc00f30c3cc0cf300c0c33030000c30030300c0f030
noncomputable def c157tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c40031c00c400f103cf30f3c3fcc0003cc00f0cf3c
noncomputable def c157tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212784) c157tlll c157tllr
noncomputable def c157tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x373cf100fc703f1c33c4ccf10c3c730f1033c43cf1
noncomputable def c157tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330cdc0334c0cd0c334cf0d300340f0dc3c3400cd
noncomputable def c157tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196621) c157tlrl c157tlrr
noncomputable def c157tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c157tll c157tlr
noncomputable def c157trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf08c002f00083002cf3340002c3334cccd0f3370002
noncomputable def c157trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c38300ecc038f00eccf08000e30f0bc3c20cf08c00e
noncomputable def c157trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197570) c157trll c157trlr
noncomputable def c157trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf380ccec33383cce0033b00ce0fc3b3f0e3fc3830ce
noncomputable def c157trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf3c33ccccf30f3ccc0f330f3800f3c03cc0cf3
noncomputable def c157trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197582) c157trrl c157trrr
noncomputable def c157tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53006) c157trl c157trr
noncomputable def c157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c157tl c157tr
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 6 3 2 0x3f30ccc00), c157t⟩
theorem c157tlll_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tlll.values = true := by
  decide +kernel
theorem c157tllr_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tllr.values = true := by
  decide +kernel
theorem c157tll_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212784) c157tlll c157tllr (by decide +kernel) c157tlll_closed c157tllr_closed
theorem c157tlrl_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tlrl.values = true := by
  decide +kernel
theorem c157tlrr_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tlrr.values = true := by
  decide +kernel
theorem c157tlr_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196621) c157tlrl c157tlrr (by decide +kernel) c157tlrl_closed c157tlrr_closed
theorem c157tl_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c157tll c157tlr (by decide +kernel) c157tll_closed c157tlr_closed
theorem c157trll_closed : every (GhostNGram.checkLocal c157M c157S 2) c157trll.values = true := by
  decide +kernel
theorem c157trlr_closed : every (GhostNGram.checkLocal c157M c157S 2) c157trlr.values = true := by
  decide +kernel
theorem c157trl_closed : every (GhostNGram.checkLocal c157M c157S 2) c157trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197570) c157trll c157trlr (by decide +kernel) c157trll_closed c157trlr_closed
theorem c157trrl_closed : every (GhostNGram.checkLocal c157M c157S 2) c157trrl.values = true := by
  decide +kernel
theorem c157trrr_closed : every (GhostNGram.checkLocal c157M c157S 2) c157trrr.values = true := by
  decide +kernel
theorem c157trr_closed : every (GhostNGram.checkLocal c157M c157S 2) c157trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197582) c157trrl c157trrr (by decide +kernel) c157trrl_closed c157trrr_closed
theorem c157tr_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53006) c157trl c157trr (by decide +kernel) c157trl_closed c157trr_closed
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 2) c157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c157tl c157tr (by decide +kernel) c157tl_closed c157tr_closed
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 1226581597
noncomputable def c158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f3c008c0230380f1003403c00c0c3000c40cd
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c158t⟩
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  decide +kernel
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 2570597357
noncomputable def c159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0023008c0e00c40f100c0c3000300cd
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c159t⟩
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  decide +kernel
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 2570597537
noncomputable def c160tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cc00f0c0f0003c300f0f03c330303c0c3c030000c0c0300c0c3f030
noncomputable def c160tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f1ccfc4c3f100fc703f1f0fc730f13c3c700f1c00c400f10c3c7f0f1
noncomputable def c160tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c160tll c160tlr
noncomputable def c160trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0020c00b00023c337f0cd3000bc0cd0c33700cdfcfc400cd3033730cd
noncomputable def c160trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3003fc00ffc338000fc003c30cecc338f00ef0038300efc038f0ce
noncomputable def c160tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c160trl c160trr
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c160t⟩
theorem c160tll_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tll.values = true := by
  decide +kernel
theorem c160tlr_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tlr.values = true := by
  decide +kernel
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c160tll c160tlr (by decide +kernel) c160tll_closed c160tlr_closed
theorem c160trl_closed : every (GhostNGram.checkLocal c160M c160S 2) c160trl.values = true := by
  decide +kernel
theorem c160trr_closed : every (GhostNGram.checkLocal c160M c160S 2) c160trr.values = true := by
  decide +kernel
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c160trl c160trr (by decide +kernel) c160trl_closed c160trr_closed
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 2) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 2570597577
noncomputable def c161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340310cc40f13cc003c00c0c300cc033c
noncomputable def c161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc0e3c3800f030b0c2300b3023c08cc2
noncomputable def c161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c161tl c161tr
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c161t⟩
theorem c161tl_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tl.values = true := by
  decide +kernel
theorem c161tr_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tr.values = true := by
  decide +kernel
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c161tl c161tr (by decide +kernel) c161tl_closed c161tr_closed
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 5642597217
noncomputable def c162t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc008c0e000c0cd00c0c3003c4002
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c162t⟩
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  decide +kernel
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 6282597217
noncomputable def c163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30b002cc080c23cc00f100c0c300cc00cd
noncomputable def c163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f03cc3f3003c033cf08c0e3c38333
noncomputable def c163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c163tl c163tr
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c163t⟩
theorem c163tl_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tl.values = true := by
  decide +kernel
theorem c163tr_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tr.values = true := by
  decide +kernel
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c163tl c163tr (by decide +kernel) c163tl_closed c163tr_closed
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 8970597357
noncomputable def c164t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0023008c0e00c40f100c0c3000300cd
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c164t⟩
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  decide +kernel
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 10250597217
noncomputable def c165t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f00230380cd00c0c3003c4002
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c165t⟩
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  decide +kernel
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 11914597217
noncomputable def c166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc0e000c0cd00c0c3003c7002
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c166t⟩
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 1) c166t.values = true := by
  decide +kernel
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 12042597217
noncomputable def c167t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc008c0e000c0cd00c0c3003c4002
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c167t⟩
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  decide +kernel
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 12682597217
noncomputable def c168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f00cc00f30380c2c308f0ec0080f1033433000c0c303cc3302
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c168t⟩
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 1) c168t.values = true := by
  decide +kernel
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 15370597397
noncomputable def c169t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff002f008c0e30c40f100c0c3030300cd
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c169t⟩
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  decide +kernel
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c170M : Machine 4 := unpackMachine4 15370597537
noncomputable def c170tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03f3303c003f3f3f0ccfc0f3f00c0f3c3f0c0fc0c3f0cc0c00030c00c0303000fc033f0
noncomputable def c170tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff1cffc4fff1f3fc70ff133fc43ff1f03c700f1303c73031f03f03031003c40ff1
noncomputable def c170tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49404) c170tll c170tlr
noncomputable def c170trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c008000230008ffcd0ff373fcdfff34cfcd03f370fcd0c33700cd30337c0cdcc337cfcd
noncomputable def c170trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3ffc0ffcc3ff300fc003fc00fc03ff3cf3833ceccf38c0ce0c03b300ef033bf3ce
noncomputable def c170tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196622) c170trl c170trr
noncomputable def c170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c170tl c170tr
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c170t⟩
theorem c170tll_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tll.values = true := by
  decide +kernel
theorem c170tlr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tlr.values = true := by
  decide +kernel
theorem c170tl_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49404) c170tll c170tlr (by decide +kernel) c170tll_closed c170tlr_closed
theorem c170trl_closed : every (GhostNGram.checkLocal c170M c170S 2) c170trl.values = true := by
  decide +kernel
theorem c170trr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170trr.values = true := by
  decide +kernel
theorem c170tr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196622) c170trl c170trr (by decide +kernel) c170trl_closed c170trr_closed
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 2) c170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c170tl c170tr (by decide +kernel) c170tl_closed c170tr_closed
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 15370597577
noncomputable def c171t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce00fc00ec00bc0230380f10334c3c00c0c3030c4002
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c171t⟩
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  decide +kernel
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 16650597357
noncomputable def c172t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0023008c0e00c40f100c0c3000300cd
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c172t⟩
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 1) c172t.values = true := by
  decide +kernel
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 23050597217
noncomputable def c173t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f30380c2c308f0ec0080f1033433000c0c303cc3302
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c173t⟩
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 1) c173t.values = true := by
  decide +kernel
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 24714597217
noncomputable def c174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f3c3b0c230380c3c0080f1033433000c0c303cc3302
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c174t⟩
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 1) c174t.values = true := by
  decide +kernel
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 24842597217
noncomputable def c175t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f3c3b0c230380c30c080cdc008f3000c0c3003c7302
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c175t⟩
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 1) c175t.values = true := by
  decide +kernel
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 25354597217
noncomputable def c176tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2a2cf5be782a8a80109a0b62a0042682d8ac16f9a02a2b05be682a8ac16f9a02a2a0042682d8abd6f9a02a2af5be682a8abd6f9a0000a001a6800000000180000065bc6000003d6f180000af5be680002c16f9a0
noncomputable def c176tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x116c2df36554550b7cd9571542df36550000b7cd8540002de32810000034d8540542df3655b62c0042780a8b00109e0aa2c0042782a8b416f9e0b62cf5be780a8b416f9e0b62d05be7800000003281
noncomputable def c176tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2923594971616) c176tlll c176tllr
noncomputable def c176tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x316c0213ad9c550084eb6516c0213ad90150084eb6516c2df3ad9c5b0b7ceb651540213ad94550b7ceb6716c02136550150b7ceb6715402136550150084d955154021365545b0084d9571542df3ad9
noncomputable def c176tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2d8b3d6fc2e2a2cf5bf0baa8b3d6fc2eaa2c65bf0bad8b0006c2e2a2c65bf0bad8b196fc2e2a2c001b0b916c000081ac5b00002068002bd6f40e000a0001038002996f40e000b05bd03aa8b0006c2e
noncomputable def c176tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22548579074) c176tlrl c176tlrr
noncomputable def c176tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3396293572181) c176tll c176tlr
noncomputable def c176trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x150082ecf916c2debb3ec5b0b7aecf91542debb3ec5b0032ecf80542debb3ec550b7aecfb15400cbb3e0150032ecf915400cbb3eaa2c00430baa8b416fc2eb62d05bf0b8a8b0010c2eb62c00430b916c00cbb3e
noncomputable def c176trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2a8ac16f44eb62af5bd138a8ac16f44e2a2af5bd13aa8a996f44eb62a65bd13aa8abd6f44ec5b0000210b154000084245b0000210b16c020bb3ec550082ecf916c020bb3e45500002108a8a996f44e
noncomputable def c176trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1190781827902) c176trll c176trlr
noncomputable def c176trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x316c020b7b3c550082decd16c020b7b30150082decd16c2deb7b3c5b0b7adecd154020b7b34550b7adecc0002deb7b30150b7adeced8a801044e2a2a004113aa8a801044e0000032decf1542deb7b3
noncomputable def c176trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2d8600105cf2a18004173ea8600105cfaa1905bd73c006416f5cf2a1905bd73ed86416f5cfaa18f5bd73c0063d6f5cf2a18f5bd73ea86196f5cf001865bd73ca86196f5cfb61865bd73ed863d6f5cf
noncomputable def c176trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1610638799) c176trrl c176trrr
noncomputable def c176tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3129623376974) c176trl c176trr
noncomputable def c176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724575910958) c176tl c176tr
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x1082def5bccb7820b5bd6032c0030000), (unpackWindows 13 3 5 0x62d845b16c5aa8b1516b62b5454a8ae2a8455002a00028000), c176t⟩
theorem c176tlll_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tlll.values = true := by
  decide +kernel
theorem c176tllr_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tllr.values = true := by
  decide +kernel
theorem c176tll_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2923594971616) c176tlll c176tllr (by decide +kernel) c176tlll_closed c176tllr_closed
theorem c176tlrl_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tlrl.values = true := by
  decide +kernel
theorem c176tlrr_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tlrr.values = true := by
  decide +kernel
theorem c176tlr_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22548579074) c176tlrl c176tlrr (by decide +kernel) c176tlrl_closed c176tlrr_closed
theorem c176tl_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3396293572181) c176tll c176tlr (by decide +kernel) c176tll_closed c176tlr_closed
theorem c176trll_closed : every (GhostNGram.checkLocal c176M c176S 2) c176trll.values = true := by
  decide +kernel
theorem c176trlr_closed : every (GhostNGram.checkLocal c176M c176S 2) c176trlr.values = true := by
  decide +kernel
theorem c176trl_closed : every (GhostNGram.checkLocal c176M c176S 2) c176trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1190781827902) c176trll c176trlr (by decide +kernel) c176trll_closed c176trlr_closed
theorem c176trrl_closed : every (GhostNGram.checkLocal c176M c176S 2) c176trrl.values = true := by
  decide +kernel
theorem c176trrr_closed : every (GhostNGram.checkLocal c176M c176S 2) c176trrr.values = true := by
  decide +kernel
theorem c176trr_closed : every (GhostNGram.checkLocal c176M c176S 2) c176trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1610638799) c176trrl c176trrr (by decide +kernel) c176trrl_closed c176trrr_closed
theorem c176tr_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3129623376974) c176trl c176trr (by decide +kernel) c176trl_closed c176trr_closed
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 2) c176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724575910958) c176tl c176tr (by decide +kernel) c176tl_closed c176tr_closed
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 25482597217
noncomputable def c177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc0f300fcc0e0f0b3c23c3b30203370023cc003030c033003c70c2
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c177t⟩
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  decide +kernel
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 10613217
noncomputable def c178t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e3c3b002cc0b0c23cc00f100c0c300cc00cd
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c178t⟩
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 1) c178t.values = true := by
  decide +kernel
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 74621297
noncomputable def c179t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c3c008cc2303833103c400c00c0c300c300cd
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c179t⟩
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  decide +kernel
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 586621297
noncomputable def c180t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c0030c0cc0ec308cc23c3b00203c40cd0c3003030c0f300cc7302
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c180t⟩
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  decide +kernel
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 714621297
noncomputable def c181tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4331ccc4f310c3330c00c0c303030f0c
noncomputable def c181tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3303b03303cccc203370cdc00bcc2
noncomputable def c181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c181tl c181tr
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c181t⟩
theorem c181tl_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tl.values = true := by
  decide +kernel
theorem c181tr_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tr.values = true := by
  decide +kernel
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c181tl c181tr (by decide +kernel) c181tl_closed c181tr_closed
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 1226621297
noncomputable def c182t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f33308fc230380f1033430c00c0c300cc7002
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c182t⟩
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  decide +kernel
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 74621397
noncomputable def c183t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33038f0ec30b002cc08cc203c430c0cc433000c0c303cc00cd
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c183t⟩
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  decide +kernel
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 138621397
noncomputable def c184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd00c433103c400c00c0c303cc030c
noncomputable def c184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0e3c3b0c2300b3023c08cc2
noncomputable def c184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c184tl c184tr
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c184t⟩
theorem c184tl_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tl.values = true := by
  decide +kernel
theorem c184tr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tr.values = true := by
  decide +kernel
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c184tl c184tr (by decide +kernel) c184tl_closed c184tr_closed
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 202621397
noncomputable def c185t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc0e3c3b0c20c0b302330800203c40cd0c3003030c0f300cc7002
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c185t⟩
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  decide +kernel
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 394621397
noncomputable def c186t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c38003330b302c308c0e033433103c4f3000c0c300c33002
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c186t⟩
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  decide +kernel
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 458621397
noncomputable def c187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd00c433103c400c00c0c303cc030c
noncomputable def c187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0e3c3b0c2300b3023c08cc2
noncomputable def c187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c187tl c187tr
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c187t⟩
theorem c187tl_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tl.values = true := by
  decide +kernel
theorem c187tr_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tr.values = true := by
  decide +kernel
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c187tl c187tr (by decide +kernel) c187tl_closed c187tr_closed
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 522621397
noncomputable def c188t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33038f0ec30b002cc08cc2033433103c4f3000c0c300c30002
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c188t⟩
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  decide +kernel
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 586621397
noncomputable def c189t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c38003330b302c308c0e033433103c4f3000c0c300c33002
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c189t⟩
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  decide +kernel
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 714621397
noncomputable def c190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c38033330b302c308c0e033433103c4f3000c0c300c33002
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c190t⟩
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  decide +kernel
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 842621397
noncomputable def c191tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33433103c400c00c0c303cc030c
noncomputable def c191tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc0e3c3b0c2300b3023c08cc2
noncomputable def c191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c191tl c191tr
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c191t⟩
theorem c191tl_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tl.values = true := by
  decide +kernel
theorem c191tr_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tr.values = true := by
  decide +kernel
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 1) c191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c191tl c191tr (by decide +kernel) c191tl_closed c191tr_closed
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 1034621397
noncomputable def c192tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0c0f0c0fc30003c0f030000c0c0300c0c0cc30
noncomputable def c192tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000200c3400cd0c33430f1030c40331003c403f1
noncomputable def c192tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 780) c192tll c192tlr
noncomputable def c192trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c230c0bc3020cc0bcc02f000b0c023300b0302
noncomputable def c192trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cc30ce000cc3c0e0c038f00e33038fc0e
noncomputable def c192tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c192trl c192trr
noncomputable def c192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c192tl c192tr
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0x3c3300), c192t⟩
theorem c192tll_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tll.values = true := by
  decide +kernel
theorem c192tlr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tlr.values = true := by
  decide +kernel
theorem c192tl_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 780) c192tll c192tlr (by decide +kernel) c192tll_closed c192tlr_closed
theorem c192trl_closed : every (GhostNGram.checkLocal c192M c192S 2) c192trl.values = true := by
  decide +kernel
theorem c192trr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192trr.values = true := by
  decide +kernel
theorem c192tr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c192trl c192trr (by decide +kernel) c192trl_closed c192trr_closed
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 2) c192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c192tl c192tr (by decide +kernel) c192tl_closed c192tr_closed
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 1098621397
noncomputable def c193t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c38033330b302c308c0e033433103c4f3000c0c300c33002
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c193t⟩
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  decide +kernel
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 1162621397
noncomputable def c194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccc0e3c3b0c2cc080c233080cd0cc40f13cc003030c03300c33002
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c194t⟩
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  decide +kernel
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 1226621397
noncomputable def c195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330203c40cdc00830c00c0c303cc0331
noncomputable def c195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc03303ccc0e330b3c23f08f0e
noncomputable def c195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c195tl c195tr
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c195t⟩
theorem c195tl_closed : every (GhostNGram.checkLocal c195M c195S 1) c195tl.values = true := by
  decide +kernel
theorem c195tr_closed : every (GhostNGram.checkLocal c195M c195S 1) c195tr.values = true := by
  decide +kernel
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 1) c195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c195tl c195tr (by decide +kernel) c195tl_closed c195tr_closed
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 74621497
noncomputable def c196tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33303cc3c3000c303030c0330
noncomputable def c196tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf333c3cf3c3c00f303c30f033c
noncomputable def c196tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12528) c196tlll c196tllr
noncomputable def c196tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303400dc034ff133c7cf1ffc40f13cc7f310cc703130c7c31ccc70f1
noncomputable def c196tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c196tll c196tlr
noncomputable def c196trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0b3023c0bc02c008c020c0bccdc334ccdfc3430dcc34f0d0334002
noncomputable def c196trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30ff03330fc03f338c033c0cf0ef03b30ec03b0c2330bcc2303bf0e
noncomputable def c196tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c196trl c196trr
noncomputable def c196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c196tl c196tr
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c196t⟩
theorem c196tlll_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tlll.values = true := by
  decide +kernel
theorem c196tllr_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tllr.values = true := by
  decide +kernel
theorem c196tll_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12528) c196tlll c196tllr (by decide +kernel) c196tlll_closed c196tllr_closed
theorem c196tlr_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tlr.values = true := by
  decide +kernel
theorem c196tl_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c196tll c196tlr (by decide +kernel) c196tll_closed c196tlr_closed
theorem c196trl_closed : every (GhostNGram.checkLocal c196M c196S 1) c196trl.values = true := by
  decide +kernel
theorem c196trr_closed : every (GhostNGram.checkLocal c196M c196S 1) c196trr.values = true := by
  decide +kernel
theorem c196tr_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c196trl c196trr (by decide +kernel) c196trl_closed c196trr_closed
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 1) c196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c196tl c196tr (by decide +kernel) c196tl_closed c196tr_closed
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 714621497
noncomputable def c197tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xfbe9939e8000a001b2a00fb80064e403ee3d327a0000335479400000000602e9b800018000006cd1e500004f54794
noncomputable def c197tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1a6698f400000d981503ee01e98940004f4c28103ef39ce7a000000032810000cd30a040001b30281
noncomputable def c197tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 67564419560) c197tll c197tlr
noncomputable def c197trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa0001438007ce73d5d01540000c08007e993d5d000139e98f5f748003d5d001e3d33574007b273d5d
noncomputable def c197trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1f39eaf4c007e99abd3001ec9eaf4df748000b9b000ac9ea8c8002ce7aa32000a036690800780d9bd3
noncomputable def c197tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 781822514) c197trl c197trr
noncomputable def c197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 52930109) c197tl c197tr
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x9cf4c9eb4cd007a01b339cd939e9931e9800180018000), (unpackWindows 5 3 5 0x1f7001efba40028000), c197t⟩
theorem c197tll_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tll.values = true := by
  decide +kernel
theorem c197tlr_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tlr.values = true := by
  decide +kernel
theorem c197tl_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 67564419560) c197tll c197tlr (by decide +kernel) c197tll_closed c197tlr_closed
theorem c197trl_closed : every (GhostNGram.checkLocal c197M c197S 2) c197trl.values = true := by
  decide +kernel
theorem c197trr_closed : every (GhostNGram.checkLocal c197M c197S 2) c197trr.values = true := by
  decide +kernel
theorem c197tr_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 781822514) c197trl c197trr (by decide +kernel) c197trl_closed c197trr_closed
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 2) c197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 52930109) c197tl c197tr (by decide +kernel) c197tl_closed c197tr_closed
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 74621597
noncomputable def c198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33038f0ec30b002cc08cc203c433c0cc4f3000c0c3000f00cd
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c198t⟩
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 1) c198t.values = true := by
  decide +kernel
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 138621597
noncomputable def c199tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3433103c400d00f033c00c0c303cc0031
noncomputable def c199tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33308c0e3c38f02c008c02cc0b0c2
noncomputable def c199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c199tl c199tr
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c199t⟩
theorem c199tl_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tl.values = true := by
  decide +kernel
theorem c199tr_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tr.values = true := by
  decide +kernel
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 1) c199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c199tl c199tr (by decide +kernel) c199tl_closed c199tr_closed
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 202621597
noncomputable def c200tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0080f103340023cc033c00c0c300cc0331
noncomputable def c200tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3303830e3c38cc2cc080c2c30800e
noncomputable def c200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c200tl c200tr
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c200t⟩
theorem c200tl_closed : every (GhostNGram.checkLocal c200M c200S 1) c200tl.values = true := by
  decide +kernel
theorem c200tr_closed : every (GhostNGram.checkLocal c200M c200S 1) c200tr.values = true := by
  decide +kernel
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c200tl c200tr (by decide +kernel) c200tl_closed c200tr_closed
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 394621597
noncomputable def c201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33038f0ec30b002cc08cc203c433c0cc433000c0c303cc00cd
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c201t⟩
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  decide +kernel
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 458621597
noncomputable def c202t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c380c3330b302c308c0e033433103c4f3000c0c300cf3002
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c202t⟩
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 1) c202t.values = true := by
  decide +kernel
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 522621597
noncomputable def c203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33038f0ec308302cc08cc2033433103c4f3000c0c300cf3002
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c203t⟩
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 1) c203t.values = true := by
  decide +kernel
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 586621597
noncomputable def c204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c0030c0cc0ec308cc23c3b00203c40cd0cf003030c0f300cc7302
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c204t⟩
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 1) c204t.values = true := by
  decide +kernel
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 778621597
noncomputable def c205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303433103c400d00f033c00c0c303cc0031
noncomputable def c205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccc23038f0ecc08f020337002300b0c2
noncomputable def c205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c205tl c205tr
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c205t⟩
theorem c205tl_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tl.values = true := by
  decide +kernel
theorem c205tr_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tr.values = true := by
  decide +kernel
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c205tl c205tr (by decide +kernel) c205tl_closed c205tr_closed
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 842621597
noncomputable def c206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c380f3330b302c308c0e033433103c4f3000c0c300cf3002
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c206t⟩
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  decide +kernel
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 1098621597
noncomputable def c207tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf00c3130cc0f330030f0cc300f0c03030000c0c0303c0c0fc30
noncomputable def c207tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc002f000830cd0f337000200fc4030d003c430f10f3c400cd
noncomputable def c207tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c207tll c207tlr
noncomputable def c207trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf33083cc2f030830c2c330bc3020cc0b03023300bcc0230c0b00c2
noncomputable def c207trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3033ccf30e0c3383cce0f038fc0e0c038f00e33038c30e
noncomputable def c207tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c207trl c207trr
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199682) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0x3c3300), c207t⟩
theorem c207tll_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tll.values = true := by
  decide +kernel
theorem c207tlr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tlr.values = true := by
  decide +kernel
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c207tll c207tlr (by decide +kernel) c207tll_closed c207tlr_closed
theorem c207trl_closed : every (GhostNGram.checkLocal c207M c207S 2) c207trl.values = true := by
  decide +kernel
theorem c207trr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207trr.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c207trl c207trr (by decide +kernel) c207trl_closed c207trr_closed
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 2) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199682) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 1162621597
noncomputable def c208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30020cc40f10334f3000c0c300cc033c
noncomputable def c208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc0e3c3b3c2c308cc20f08fc2
noncomputable def c208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c208tl c208tr
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c208t⟩
theorem c208tl_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tl.values = true := by
  decide +kernel
theorem c208tr_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tr.values = true := by
  decide +kernel
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c208tl c208tr (by decide +kernel) c208tl_closed c208tr_closed
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 1226621597
noncomputable def c209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0080f1033433c00c0c303cc0331
noncomputable def c209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf0e03ccfc2c308cc2cf08c0e
noncomputable def c209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c209tl c209tr
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c209t⟩
theorem c209tl_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tl.values = true := by
  decide +kernel
theorem c209tr_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tr.values = true := by
  decide +kernel
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c209tl c209tr (by decide +kernel) c209tl_closed c209tr_closed
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 10629217
noncomputable def c210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e3c38302cc0b0c203c40cd00c0c303cc3002
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c210t⟩
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  decide +kernel
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 2634637217
noncomputable def c211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc337ff103373f1f3c43f13fc70f1c3c00f1f0c0030c0c0c3003c0cf1
noncomputable def c211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3f30f3c3ff03cc0cf030c3fccef038ccec03bccd000b0023038303
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c211t⟩
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tl.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tr.values = true := by
  decide +kernel
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 7754637217
noncomputable def c212tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3000830cdc000803f1003c430f100334fc30330c03c303c0c00030300c03030030c000f0
noncomputable def c212tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f0c33803030f038f00e33038fc0e30038c302f0c0bcc02c3008cc02c0c08300e
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245762) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0x3c3300), c212t⟩
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tl.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tr.values = true := by
  decide +kernel
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 2) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245762) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 10314637217
noncomputable def c213tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf000b00023000800cd0c3c403f10c33400f00f0c0fc303c0c00030300c03030330c000f1
noncomputable def c213tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f0c33803030f038f00e33038fc0e30038c302f0c0bcc02c3008cc02c0c08300e
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3074) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0x3c3300), c213t⟩
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tl.values = true := by
  decide +kernel
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tr.values = true := by
  decide +kernel
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 2) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3074) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 15434637217
noncomputable def c214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc337ff103373f1f3c43f13fc70f1c3c00f1f0c0030c0c0c3003c0cf1
noncomputable def c214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cfff03cc0cf030cffccef038ccec03bccd000b0023038303
noncomputable def c214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c214tl c214tr
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c214t⟩
theorem c214tl_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tl.values = true := by
  decide +kernel
theorem c214tr_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tr.values = true := by
  decide +kernel
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c214tl c214tr (by decide +kernel) c214tl_closed c214tr_closed
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 20554637217
noncomputable def c215tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccd0033430cd0f3c400f10c3c403f1003c0c3303ccc03030000c0c0303c0c00cf0
noncomputable def c215tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f0f33803033cc38f00e30c3830ce3003b0cc2f330b00c23000bc002f0308300e
noncomputable def c215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196610) c215tl c215tr
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c215t⟩
theorem c215tl_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tl.values = true := by
  decide +kernel
theorem c215tr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tr.values = true := by
  decide +kernel
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 2) c215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196610) c215tl c215tr (by decide +kernel) c215tl_closed c215tr_closed
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 23114637217
noncomputable def c216tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf030cc033303ccc0f030000c0c0300c0c00330
noncomputable def c216tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccd0033430cd033343cf1003c430f1033c403f1
noncomputable def c216tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3312) c216tll c216tlr
noncomputable def c216trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccc20330b0cc233308c0c23000bc002c030bc0c2
noncomputable def c216trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f0c3383cce00c0c330e0c038f00e30c38f30e
noncomputable def c216tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c216trl c216trr
noncomputable def c216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196610) c216tl c216tr
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c216t⟩
theorem c216tll_closed : every (GhostNGram.checkLocal c216M c216S 2) c216tll.values = true := by
  decide +kernel
theorem c216tlr_closed : every (GhostNGram.checkLocal c216M c216S 2) c216tlr.values = true := by
  decide +kernel
theorem c216tl_closed : every (GhostNGram.checkLocal c216M c216S 2) c216tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3312) c216tll c216tlr (by decide +kernel) c216tll_closed c216tlr_closed
theorem c216trl_closed : every (GhostNGram.checkLocal c216M c216S 2) c216trl.values = true := by
  decide +kernel
theorem c216trr_closed : every (GhostNGram.checkLocal c216M c216S 2) c216trr.values = true := by
  decide +kernel
theorem c216tr_closed : every (GhostNGram.checkLocal c216M c216S 2) c216tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c216trl c216trr (by decide +kernel) c216trl_closed c216trr_closed
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 2) c216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196610) c216tl c216tr (by decide +kernel) c216tl_closed c216tr_closed
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 138637217
noncomputable def c217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x303c008c0e03c403030c00cd
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c217t⟩
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  decide +kernel
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 202637217
noncomputable def c218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0e0c0f0c2cc080c230380f1033433000c0c303cc3002
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c218t⟩
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  decide +kernel
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 1546637217
noncomputable def c219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3038303030c0cd00c0c3003c7002
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c219t⟩
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  decide +kernel
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 7946637217
noncomputable def c220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3038303030c0cd00c0c3003c7002
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c220t⟩
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  decide +kernel
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 10506637217
noncomputable def c221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0e0c0c0c3033400200c0c3003c7002
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c221t⟩
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  decide +kernel
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 14346637217
noncomputable def c222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3038303030c0cd00c0c3003c7002
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c222t⟩
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  decide +kernel
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 20746637217
noncomputable def c223tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c0f330003c0f030000c0c0300c0c0c330
noncomputable def c223tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300083ccdc000800cd0c3c43cf100fc430cd
noncomputable def c223tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c223tll c223tlr
noncomputable def c223tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcfc0cc3000fc03030c3383cce0030cc30e0c038f00ef330b00c2f030b0cc230038f30e
noncomputable def c223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245762) c223tl c223tr
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c223t⟩
theorem c223tll_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tll.values = true := by
  decide +kernel
theorem c223tlr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tlr.values = true := by
  decide +kernel
theorem c223tl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c223tll c223tlr (by decide +kernel) c223tll_closed c223tlr_closed
theorem c223tr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tr.values = true := by
  decide +kernel
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 2) c223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245762) c223tl c223tr (by decide +kernel) c223tl_closed c223tr_closed
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 23306637217
noncomputable def c224t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc0c300fcf0ec308c0e0c0f30203370023cc003030c033003c40c2
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c224t⟩
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  decide +kernel
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 394637217
noncomputable def c225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0e0c0f302c308c0e03c40cd00c0c303cc3002
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c225t⟩
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  decide +kernel
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 458637237
noncomputable def c226t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cc0e3c38f02300b302c3080cd00c40f13cc003030c03300033002
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c226t⟩
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  decide +kernel
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 458637257
noncomputable def c227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd00c433103c400c00c0c303cc030c
noncomputable def c227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc0e3c3b0c2300b3023c08cc2
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c227t⟩
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tl.values = true := by
  decide +kernel
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tr.values = true := by
  decide +kernel
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 458637277
noncomputable def c228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x80f1033400c00c0c303cc0031
noncomputable def c228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc0e3c38f023008302cc0b0c2
noncomputable def c228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c228tl c228tr
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c228t⟩
theorem c228tl_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tl.values = true := by
  decide +kernel
theorem c228tr_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tr.values = true := by
  decide +kernel
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c228tl c228tr (by decide +kernel) c228tl_closed c228tr_closed
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 458637297
noncomputable def c229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cf0e000f0c2cc08f02303b00203c40cd003003030c0f3000c4c02
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c229t⟩
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  decide +kernel
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 458637337
noncomputable def c230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033038f0e3c08c02cc0b0c2033403103c4f3000c0c300033002
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c230t⟩
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  decide +kernel
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 458637357
noncomputable def c231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033038f0e3c08c02cc0b0c2033403103c4f3000c0c300033002
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c231t⟩
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  decide +kernel
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 458637377
noncomputable def c232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cc0e3c38f02300b302c30800203c40cd003003030c0f3000c7002
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c232t⟩
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  decide +kernel
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 458637397
noncomputable def c233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cf0e000f0c2cc08f02303b00203c40cd003003030c0f3000c4c02
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c233t⟩
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  decide +kernel
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 458637437
noncomputable def c234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033038f0e3c08c02cc0b0c2033403103c4f3000c0c3000f3002
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c234t⟩
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  decide +kernel
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 458637477
noncomputable def c235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033038f0e3c08c02cc0b0c2033403103c4f3000c0c3000f3002
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c235t⟩
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  decide +kernel
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 458637497
noncomputable def c236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300203c400d033403c00c0c303cc0031
noncomputable def c236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03000cc030c0cc0ecc08f02c308f0e
noncomputable def c236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c236tl c236tr
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c236t⟩
theorem c236tl_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tl.values = true := by
  decide +kernel
theorem c236tr_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tr.values = true := by
  decide +kernel
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c236tl c236tr (by decide +kernel) c236tl_closed c236tr_closed
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 458637557
noncomputable def c237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033038f0e3c08c02cc0b0c2033403103c4f3000c0c3000f3002
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c237t⟩
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  decide +kernel
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 458637577
noncomputable def c238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33403103c4f3000c0c300cc003c
noncomputable def c238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc0e3c380c2300b3023c0b0c2
noncomputable def c238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c238tl c238tr
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c238t⟩
theorem c238tl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tl.values = true := by
  decide +kernel
theorem c238tr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tr.values = true := by
  decide +kernel
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c238tl c238tr (by decide +kernel) c238tl_closed c238tr_closed
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 458637597
noncomputable def c239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd00c433103c403c00c0c303cc033c
noncomputable def c239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33038f0e0c0f0c2300b3023c08cc2
noncomputable def c239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c239tl c239tr
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c239t⟩
theorem c239tl_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tl.values = true := by
  decide +kernel
theorem c239tr_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tr.values = true := by
  decide +kernel
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c239tl c239tr (by decide +kernel) c239tl_closed c239tr_closed
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 522637217
noncomputable def c240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c38303cc0b0c230380cd0008f3000c0c3003c7002
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c240t⟩
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  decide +kernel
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 586637217
noncomputable def c241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc303c308c0e3c380cdc008f3000c0c3003c7302
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c241t⟩
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  decide +kernel
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 714637217
noncomputable def c242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc3cdc008c0e3fc00f100c0c3033c00cd
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c242t⟩
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  decide +kernel
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 2058637217
noncomputable def c243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc337ff103373f1f3c43f13fc70f1c3c00f1f0c0030c0c0c3003c0cf1
noncomputable def c243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3f30f3c3ff33ccccf330c3fccef038ccec03bccd000b0023038333
noncomputable def c243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c243tl c243tr
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c243t⟩
theorem c243tl_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tl.values = true := by
  decide +kernel
theorem c243tr_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tr.values = true := by
  decide +kernel
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c243tl c243tr (by decide +kernel) c243tl_closed c243tr_closed
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 3338637217
noncomputable def c244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf337cf103370cd03c70f100c0c30f0c0cf1
noncomputable def c244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c30fcc3cf0fccccf33303bc0e0ccff33
noncomputable def c244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c244tl c244tr
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c244t⟩
theorem c244tl_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tl.values = true := by
  decide +kernel
theorem c244tr_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tr.values = true := by
  decide +kernel
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c244tl c244tr (by decide +kernel) c244tl_closed c244tr_closed
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 4618637217
noncomputable def c245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf3340f133c40cd0cc0f3000c0c30f0c3f30
noncomputable def c245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3ff0e0ccc30f303bc0ecc080c2c308f0e
noncomputable def c245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c245tl c245tr
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c245t⟩
theorem c245tl_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tl.values = true := by
  decide +kernel
theorem c245tr_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tr.values = true := by
  decide +kernel
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c245tl c245tr (by decide +kernel) c245tl_closed c245tr_closed
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 8458637217
noncomputable def c246tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cd3000800f10c3c400cd030c03c30000c030303c0c0fc30
noncomputable def c246tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c3c0e3f0380333f0c08300e3300bcc0230c08f00e
noncomputable def c246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245762) c246tl c246tr
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c246t⟩
theorem c246tl_closed : every (GhostNGram.checkLocal c246M c246S 2) c246tl.values = true := by
  decide +kernel
theorem c246tr_closed : every (GhostNGram.checkLocal c246M c246S 2) c246tr.values = true := by
  decide +kernel
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 2) c246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245762) c246tl c246tr (by decide +kernel) c246tl_closed c246tr_closed
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 11018637217
noncomputable def c247tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xb0020334ccdf337f3003c7c3000c0c303cc0cf1
noncomputable def c247tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3ff0e0ccc30f303bc0ecc0b0c20038f0e
noncomputable def c247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c247tl c247tr
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c247t⟩
theorem c247tl_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tl.values = true := by
  decide +kernel
theorem c247tr_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tr.values = true := by
  decide +kernel
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c247tl c247tr (by decide +kernel) c247tl_closed c247tr_closed
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 14858637217
noncomputable def c248tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4ff0ffc00f1f0c0cf000c303030c3cf0
noncomputable def c248tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f37ccd0f373cd03370cdf3c4ff1ffc4ccd
noncomputable def c248tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c248tll c248tlr
noncomputable def c248trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf380cec33bccec038c0e000b002003bc0e
noncomputable def c248trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfcf33ff38333cccff33
noncomputable def c248tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c248trl c248trr
noncomputable def c248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c248tl c248tr
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c248t⟩
theorem c248tll_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tll.values = true := by
  decide +kernel
theorem c248tlr_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tlr.values = true := by
  decide +kernel
theorem c248tl_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c248tll c248tlr (by decide +kernel) c248tll_closed c248tlr_closed
theorem c248trl_closed : every (GhostNGram.checkLocal c248M c248S 1) c248trl.values = true := by
  decide +kernel
theorem c248trr_closed : every (GhostNGram.checkLocal c248M c248S 1) c248trr.values = true := by
  decide +kernel
theorem c248tr_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c248trl c248trr (by decide +kernel) c248trl_closed c248trr_closed
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c248tl c248tr (by decide +kernel) c248tl_closed c248tr_closed
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 16138637217
noncomputable def c249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cffc0ec008c0e0cccccdf3c40cd03c403030c3c3033c7ccd
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c249t⟩
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  decide +kernel
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 21258637217
noncomputable def c250tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300020c3343ccd00fc430f10f3c400cd033c0c3303ccc03030000c0c0303c0c000f1
noncomputable def c250tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc033f0c338c30e3cc383cce0c03bccc23003bc0c2f000b00c2c3308f00e
noncomputable def c250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c250tl c250tr
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c250t⟩
theorem c250tl_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tl.values = true := by
  decide +kernel
theorem c250tr_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tr.values = true := by
  decide +kernel
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 2) c250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c250tl c250tr (by decide +kernel) c250tl_closed c250tr_closed
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 22538637217
noncomputable def c251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf334cf10334ccd3cc3f3000c0c30f0c00f1
noncomputable def c251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc3330cfcf3ff038f0ecc0b0c2303bf0e
noncomputable def c251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c251tl c251tr
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c251t⟩
theorem c251tl_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tl.values = true := by
  decide +kernel
theorem c251tr_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tr.values = true := by
  decide +kernel
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c251tl c251tr (by decide +kernel) c251tl_closed c251tr_closed
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 23818637217
noncomputable def c252tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cd033343cf10c3c40cf10033433303ccc0f030000c0303000cc000f1
noncomputable def c252tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33300cfc330e0c038f00e3cc380cc233308c0c23000bc002f030bccc2
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c252t⟩
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 2) c252tl.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 2) c252tr.values = true := by
  decide +kernel
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 2) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 25098637217
noncomputable def c253tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ccc0f30fcc3c3000c303030c0330
noncomputable def c253tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc37c0d3c37ff133c7cf13fc4c0d
noncomputable def c253tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c253tlll c253tllr
noncomputable def c253tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3302000b0020c08fcdc334ccdf337fcd
noncomputable def c253tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc38c0ef03800ec3083c2cf0b00e
noncomputable def c253tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c253tlrl c253tlrr
noncomputable def c253tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c253tll c253tlr
noncomputable def c253trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3330f3b3ceff3b0ce3c3bf0e033bcce
noncomputable def c253trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcfcf30fcf0f33ccff3303cccf3
noncomputable def c253trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c253trll c253trlr
noncomputable def c253trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc33fccfcc3fffcc03fc0ffc3f
noncomputable def c253trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c253trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16191) c253trrl c253trrr
noncomputable def c253tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c253trl c253trr
noncomputable def c253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c253tl c253tr
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c253t⟩
theorem c253tlll_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tlll.values = true := by
  decide +kernel
theorem c253tllr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tllr.values = true := by
  decide +kernel
theorem c253tll_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c253tlll c253tllr (by decide +kernel) c253tlll_closed c253tllr_closed
theorem c253tlrl_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tlrl.values = true := by
  decide +kernel
theorem c253tlrr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tlrr.values = true := by
  decide +kernel
theorem c253tlr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c253tlrl c253tlrr (by decide +kernel) c253tlrl_closed c253tlrr_closed
theorem c253tl_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c253tll c253tlr (by decide +kernel) c253tll_closed c253tlr_closed
theorem c253trll_closed : every (GhostNGram.checkLocal c253M c253S 1) c253trll.values = true := by
  decide +kernel
theorem c253trlr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253trlr.values = true := by
  decide +kernel
theorem c253trl_closed : every (GhostNGram.checkLocal c253M c253S 1) c253trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c253trll c253trlr (by decide +kernel) c253trll_closed c253trlr_closed
theorem c253trrl_closed : every (GhostNGram.checkLocal c253M c253S 1) c253trrl.values = true := by
  decide +kernel
theorem c253trrr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253trrr.values = true := by
  decide +kernel
theorem c253trr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16191) c253trrl c253trrr (by decide +kernel) c253trrl_closed c253trrr_closed
theorem c253tr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c253trl c253trr (by decide +kernel) c253trl_closed c253trr_closed
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c253tl c253tr (by decide +kernel) c253tl_closed c253tr_closed
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 842637257
noncomputable def c254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333c008cc230380f100c0c300c300cd
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c254t⟩
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  decide +kernel
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 842637277
noncomputable def c255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3333038f0ec30b3020308cc2033430c03c433000c0c303cc3002
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c255t⟩
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  decide +kernel
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 842637297
noncomputable def c256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccc2303833303c40cd00c0c300c33002
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c256t⟩
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  decide +kernel
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 842637337
noncomputable def c257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0e0ccccc2cc0b0c230380f10334f3000c0c300c33002
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c257t⟩
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  decide +kernel
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 842637357
noncomputable def c258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33403103c400c00c0c303cc030c
noncomputable def c258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccc0e3c3b0c2300b3023c08cc2
noncomputable def c258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c258tl c258tr
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c258t⟩
theorem c258tl_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tl.values = true := by
  decide +kernel
theorem c258tr_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tr.values = true := by
  decide +kernel
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c258tl c258tr (by decide +kernel) c258tl_closed c258tr_closed
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 842637377
noncomputable def c259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c38333330b302c308c0e00080f10334f3000c0c300c33002
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c259t⟩
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  decide +kernel
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 842637397
noncomputable def c260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0080f1033400c00c0c303cc030c
noncomputable def c260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccf0e00cccc2cc08f02c308c0e
noncomputable def c260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c260tl c260tr
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c260t⟩
theorem c260tl_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tl.values = true := by
  decide +kernel
theorem c260tr_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tr.values = true := by
  decide +kernel
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c260tl c260tr (by decide +kernel) c260tl_closed c260tr_closed
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 842637437
noncomputable def c261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e0ccccc20f370023f0833c03c4cf000c0c303fc00cd
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c261t⟩
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  decide +kernel
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 842637477
noncomputable def c262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333c008cc230380f100c0c300cf00cd
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c262t⟩
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  decide +kernel
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 842637557
noncomputable def c263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0e0ccccc2cc0b0c230380f10334f3000c0c300cf3002
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c263t⟩
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  decide +kernel
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 842637577
noncomputable def c264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3333038f0ec30b3020308cc2033433c03c433000c0c303cc3002
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c264t⟩
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  decide +kernel
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 842637597
noncomputable def c265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc0f3303b0c23308f0ec0080f10334f3000c0c300cf3302
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c265t⟩
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  decide +kernel
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 2186637217
noncomputable def c266tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1c3c00f1c3c7c3000c303030c00f0
noncomputable def c266tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370cd3337ff10fc73f13fc40cd
noncomputable def c266tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c266tll c266tlr
noncomputable def c266trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccfcce0ccfc0ec00b00e3038cce
noncomputable def c266trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f30f3c3fc0ffccccf3f3cc30f
noncomputable def c266tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c266trl c266trr
noncomputable def c266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c266tl c266tr
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c266t⟩
theorem c266tll_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tll.values = true := by
  decide +kernel
theorem c266tlr_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tlr.values = true := by
  decide +kernel
theorem c266tl_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c266tll c266tlr (by decide +kernel) c266tll_closed c266tlr_closed
theorem c266trl_closed : every (GhostNGram.checkLocal c266M c266S 1) c266trl.values = true := by
  decide +kernel
theorem c266trr_closed : every (GhostNGram.checkLocal c266M c266S 1) c266trr.values = true := by
  decide +kernel
theorem c266tr_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c266trl c266trr (by decide +kernel) c266trl_closed c266trr_closed
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c266tl c266tr (by decide +kernel) c266tl_closed c266tr_closed
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 11146637217
noncomputable def c267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f303833333cc0cd00c0c3003c7002
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c267t⟩
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  decide +kernel
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 23946637217
noncomputable def c268tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c433303ccc000f13c0c00330000c0c0300c0c0c330
noncomputable def c268tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300c2c0008c002f00080ccd0f3c400cd0c3343ccd
noncomputable def c268tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c268tll c268tlr
noncomputable def c268trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30e30038300e3c038ccc2f03080cc2c330bccc2
noncomputable def c268trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf33f0f3ccf03f00cfc03333cc3830ce0f33830f3
noncomputable def c268tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c268trl c268trr
noncomputable def c268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49346) c268tl c268tr
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c268t⟩
theorem c268tll_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tll.values = true := by
  decide +kernel
theorem c268tlr_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tlr.values = true := by
  decide +kernel
theorem c268tl_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c268tll c268tlr (by decide +kernel) c268tll_closed c268tlr_closed
theorem c268trl_closed : every (GhostNGram.checkLocal c268M c268S 2) c268trl.values = true := by
  decide +kernel
theorem c268trr_closed : every (GhostNGram.checkLocal c268M c268S 2) c268trr.values = true := by
  decide +kernel
theorem c268tr_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c268trl c268trr (by decide +kernel) c268trl_closed c268trr_closed
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 2) c268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49346) c268tl c268tr (by decide +kernel) c268tl_closed c268tr_closed
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 2314637217
noncomputable def c269tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccd0033430cd0f3c400f10c3c403f1003c0c3303ccc03030000c0c0303c0c00cf0
noncomputable def c269tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f0f33803333cc38f00e30c3830ce3003b0cc2f330b00c23000bc002f0308300e
noncomputable def c269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196610) c269tl c269tr
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c269t⟩
theorem c269tl_closed : every (GhostNGram.checkLocal c269M c269S 2) c269tl.values = true := by
  decide +kernel
theorem c269tr_closed : every (GhostNGram.checkLocal c269M c269S 2) c269tr.values = true := by
  decide +kernel
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 2) c269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196610) c269tl c269tr (by decide +kernel) c269tl_closed c269tr_closed
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 3594637217
noncomputable def c270tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf10ccc0f330033c0f030000c0c0300c0c0c330
noncomputable def c270tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00080ccd0f33400cd033c43cf100fc430cd
noncomputable def c270tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c270tll c270tlr
noncomputable def c270trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30038ccc2f330bc0c2f000b00c23030b0cc2
noncomputable def c270trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c3cce00cccf30e3c038c30e0cc3830ce
noncomputable def c270tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c270trl c270trr
noncomputable def c270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c270tl c270tr
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c270t⟩
theorem c270tll_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tll.values = true := by
  decide +kernel
theorem c270tlr_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tlr.values = true := by
  decide +kernel
theorem c270tl_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c270tll c270tlr (by decide +kernel) c270tll_closed c270tlr_closed
theorem c270trl_closed : every (GhostNGram.checkLocal c270M c270S 2) c270trl.values = true := by
  decide +kernel
theorem c270trr_closed : every (GhostNGram.checkLocal c270M c270S 2) c270trr.values = true := by
  decide +kernel
theorem c270tr_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c270trl c270trr (by decide +kernel) c270trl_closed c270trr_closed
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 2) c270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c270tl c270tr (by decide +kernel) c270tl_closed c270tr_closed
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 4874637217
noncomputable def c271tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf030cc033303ccc0f030000c0c0300c0c00330
noncomputable def c271tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300020c3340ccd0f33403f10c3c40cf10f3c400cd
noncomputable def c271tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c271tll c271tlr
noncomputable def c271trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccc20330b0cc233308c0c2f000800c2c030bc0c2
noncomputable def c271trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f0c3383cce00ccc330e0c038f00e30c38f30e
noncomputable def c271tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c271trl c271trr
noncomputable def c271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c271tl c271tr
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c271t⟩
theorem c271tll_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tll.values = true := by
  decide +kernel
theorem c271tlr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tlr.values = true := by
  decide +kernel
theorem c271tl_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c271tll c271tlr (by decide +kernel) c271tll_closed c271tlr_closed
theorem c271trl_closed : every (GhostNGram.checkLocal c271M c271S 2) c271trl.values = true := by
  decide +kernel
theorem c271trr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271trr.values = true := by
  decide +kernel
theorem c271tr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c271trl c271trr (by decide +kernel) c271trl_closed c271trr_closed
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 2) c271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c271tl c271tr (by decide +kernel) c271tl_closed c271tr_closed
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 8714637217
noncomputable def c272tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc03c303f0c0c3303c0c00c30000c0c0300c0c0cc30
noncomputable def c272tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00083ccdc0008c00200fc400cd003c430f10f3c430cd
noncomputable def c272tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3312) c272tll c272tlr
noncomputable def c272trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3003bc0c2c330bccc230c0bc3023300bcc02c0c0b00c2
noncomputable def c272trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c30ce0f33803333f038c30e3c038cc0e0f038f30e
noncomputable def c272tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c272trl c272trr
noncomputable def c272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199682) c272tl c272tr
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0x3c3300), c272t⟩
theorem c272tll_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tll.values = true := by
  decide +kernel
theorem c272tlr_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tlr.values = true := by
  decide +kernel
theorem c272tl_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3312) c272tll c272tlr (by decide +kernel) c272tll_closed c272tlr_closed
theorem c272trl_closed : every (GhostNGram.checkLocal c272M c272S 2) c272trl.values = true := by
  decide +kernel
theorem c272trr_closed : every (GhostNGram.checkLocal c272M c272S 2) c272trr.values = true := by
  decide +kernel
theorem c272tr_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c272trl c272trr (by decide +kernel) c272trl_closed c272trr_closed
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 2) c272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199682) c272tl c272tr (by decide +kernel) c272tl_closed c272tr_closed
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 11274637217
noncomputable def c273tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c0fc3030cc0f3303c0c0cc30000c0c0300c0c03c30
noncomputable def c273tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300b00023000bc0020033430cd0c3c43cf100fc43ccd
noncomputable def c273tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c273tll c273tlr
noncomputable def c273trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3003bc0c2c330bccc230c0bc3023300bcc02c0c0b00c2
noncomputable def c273trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c30ce0f33803333f038c30e3c038cc0e0f038f30e
noncomputable def c273tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c273trl c273trr
noncomputable def c273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199682) c273tl c273tr
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0x3c3300), c273t⟩
theorem c273tll_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tll.values = true := by
  decide +kernel
theorem c273tlr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tlr.values = true := by
  decide +kernel
theorem c273tl_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c273tll c273tlr (by decide +kernel) c273tll_closed c273tlr_closed
theorem c273trl_closed : every (GhostNGram.checkLocal c273M c273S 2) c273trl.values = true := by
  decide +kernel
theorem c273trr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273trr.values = true := by
  decide +kernel
theorem c273tr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c273trl c273trr (by decide +kernel) c273trl_closed c273trr_closed
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 2) c273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199682) c273tl c273tr (by decide +kernel) c273tl_closed c273tr_closed
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 12554637217
noncomputable def c274tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0033c0fc3030cc0f3303c0c0cc30000c0c0300c0c03c30
noncomputable def c274tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc300b00023000bc0020033430cd0c3c43cf100fc43ccd
noncomputable def c274tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c274tll c274tlr
noncomputable def c274trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03b0cc2f3308c00ef0c0b00c2f300b030230c0bc0c2
noncomputable def c274trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c3cce030cc033330c38f30e330383c0e3f03830ce
noncomputable def c274tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c274trl c274trr
noncomputable def c274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52226) c274tl c274tr
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0x3c3300), c274t⟩
theorem c274tll_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tll.values = true := by
  decide +kernel
theorem c274tlr_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tlr.values = true := by
  decide +kernel
theorem c274tl_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c274tll c274tlr (by decide +kernel) c274tll_closed c274tlr_closed
theorem c274trl_closed : every (GhostNGram.checkLocal c274M c274S 2) c274trl.values = true := by
  decide +kernel
theorem c274trr_closed : every (GhostNGram.checkLocal c274M c274S 2) c274trr.values = true := by
  decide +kernel
theorem c274tr_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c274trl c274trr (by decide +kernel) c274trl_closed c274trr_closed
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 2) c274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52226) c274tl c274tr (by decide +kernel) c274tl_closed c274tr_closed
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 15114637217
noncomputable def c275tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c0cf303fcc030f03c0c0c330000c0c0300c0c0f330
noncomputable def c275tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300020c3343ccd00f3403f1003c430f10f3c400cd
noncomputable def c275tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15600) c275tll c275tlr
noncomputable def c275trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300ec0f0bc3c23003b0cc2f000b00c2f030bccc2
noncomputable def c275trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f0f338033303cccff0e30c38f30e33c3830ce
noncomputable def c275tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c275trl c275trr
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0x3c3300), c275t⟩
theorem c275tll_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tll.values = true := by
  decide +kernel
theorem c275tlr_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tlr.values = true := by
  decide +kernel
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15600) c275tll c275tlr (by decide +kernel) c275tll_closed c275tlr_closed
theorem c275trl_closed : every (GhostNGram.checkLocal c275M c275S 2) c275trl.values = true := by
  decide +kernel
theorem c275trr_closed : every (GhostNGram.checkLocal c275M c275S 2) c275trr.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c275trl c275trr (by decide +kernel) c275trl_closed c275trr_closed
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 2) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 16394637217
noncomputable def c276tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300020c3343ccd00fc430f10f3c400cd033c0c3303ccc03030000c0c0303c0c000f1
noncomputable def c276tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc033f0c338c30e3cc383cce0c03bccc23003bc0c2f000b00c2c3308f00e
noncomputable def c276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c276tl c276tr
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c276t⟩
theorem c276tl_closed : every (GhostNGram.checkLocal c276M c276S 2) c276tl.values = true := by
  decide +kernel
theorem c276tr_closed : every (GhostNGram.checkLocal c276M c276S 2) c276tr.values = true := by
  decide +kernel
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 2) c276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c276tl c276tr (by decide +kernel) c276tl_closed c276tr_closed
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 21514637217
noncomputable def c277tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300020c3343ccd00fc430f10f3c400cd033c0c3303ccc03030000c0c0303c0c000f1
noncomputable def c277tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc033f0c338c30e3cc383cce0c03bccc23003bc0c2f000b00c2c3308f00e
noncomputable def c277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c277tl c277tr
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c277t⟩
theorem c277tl_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tl.values = true := by
  decide +kernel
theorem c277tr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tr.values = true := by
  decide +kernel
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 2) c277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c277tl c277tr (by decide +kernel) c277tl_closed c277tr_closed
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 22794637217
noncomputable def c278tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf10ccc0f330033c0f030000c0c0300c0c0c330
noncomputable def c278tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00080ccd0f33400cd033c43cf100fc430cd
noncomputable def c278tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c278tll c278tlr
noncomputable def c278trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30038ccc2f330bc0c2f000b00c23030b0cc2
noncomputable def c278trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc3cce00cccf30e3c038c30e0cc3830ce
noncomputable def c278tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c278trl c278trr
noncomputable def c278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c278tl c278tr
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c278t⟩
theorem c278tll_closed : every (GhostNGram.checkLocal c278M c278S 2) c278tll.values = true := by
  decide +kernel
theorem c278tlr_closed : every (GhostNGram.checkLocal c278M c278S 2) c278tlr.values = true := by
  decide +kernel
theorem c278tl_closed : every (GhostNGram.checkLocal c278M c278S 2) c278tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c278tll c278tlr (by decide +kernel) c278tll_closed c278tlr_closed
theorem c278trl_closed : every (GhostNGram.checkLocal c278M c278S 2) c278trl.values = true := by
  decide +kernel
theorem c278trr_closed : every (GhostNGram.checkLocal c278M c278S 2) c278trr.values = true := by
  decide +kernel
theorem c278tr_closed : every (GhostNGram.checkLocal c278M c278S 2) c278tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c278trl c278trr (by decide +kernel) c278trl_closed c278trr_closed
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 2) c278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c278tl c278tr (by decide +kernel) c278tl_closed c278tr_closed
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 24074637217
noncomputable def c279tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf030cc033303ccc0f030000c0c0300c0c00330
noncomputable def c279tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300020c3340ccd0f33403f10c3c40cf10f3c400cd
noncomputable def c279tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c279tll c279tlr
noncomputable def c279trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00ec3308ccc2f330bc0c2f000b00c2303080cc2
noncomputable def c279trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc3cce00cccf30e3c038c30e0cc3830ce
noncomputable def c279tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c279trl c279trr
noncomputable def c279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c279tl c279tr
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c279t⟩
theorem c279tll_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tll.values = true := by
  decide +kernel
theorem c279tlr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tlr.values = true := by
  decide +kernel
theorem c279tl_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c279tll c279tlr (by decide +kernel) c279tll_closed c279tlr_closed
theorem c279trl_closed : every (GhostNGram.checkLocal c279M c279S 2) c279trl.values = true := by
  decide +kernel
theorem c279trr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279trr.values = true := by
  decide +kernel
theorem c279tr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c279trl c279trr (by decide +kernel) c279trl_closed c279trr_closed
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 2) c279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c279tl c279tr (by decide +kernel) c279tl_closed c279tr_closed
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c280M : Machine 4 := unpackMachine4 1098637217
noncomputable def c280t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0e0ccf302c308c0e03c40cd00c0c303cc3002
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c280t⟩
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 1) c280t.values = true := by
  decide +kernel
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 1162637217
noncomputable def c281t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0e0ccf0c2cc080c230380f1033433000c0c303cc3002
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c281t⟩
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  decide +kernel
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 1226637217
noncomputable def c282t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f33c3b3c23038333cc080cdc008f3000c0c3003c70c2
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c282t⟩
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 1) c282t.values = true := by
  decide +kernel
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 1162653297
noncomputable def c283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0b0c203c40fdc008c0c0c3033000c0c303cc0f0c
noncomputable def c283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3cfcf33303cf0f33038f0e0f0b3c23f0b033
noncomputable def c283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c283tl c283tr
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c283t⟩
theorem c283tl_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tl.values = true := by
  decide +kernel
theorem c283tr_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tr.values = true := by
  decide +kernel
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 1) c283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c283tl c283tr (by decide +kernel) c283tl_closed c283tr_closed
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 7690653397
noncomputable def c284t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f00230380f100c0c3030300fd
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c284t⟩
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  decide +kernel
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 10250653397
noncomputable def c285t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf000b00230380f100c0c3030300fd
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c285t⟩
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 1) c285t.values = true := by
  decide +kernel
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 15370653397
noncomputable def c286t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff002f008c0e30c40f100c0c3030300fd
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c286t⟩
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 1) c286t.values = true := by
  decide +kernel
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 23050653397
noncomputable def c287t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3038f0e030b002cc0b0c203c4c0c3c3033000c0c303cc00fd
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c287t⟩
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 1) c287t.values = true := by
  decide +kernel
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 7690653597
noncomputable def c288t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c380cfc30b002cc08c0e03c4c3c3cf033000c0c303cc00fd
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c288t⟩
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 1) c288t.values = true := by
  decide +kernel
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 10250653597
noncomputable def c289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c380cfc308302cc08c0e03f4f3c03c4f3000c0c3030f3002
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c289t⟩
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 1) c289t.values = true := by
  decide +kernel
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 20490653597
noncomputable def c290tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2ab114c6ac2eab8012aa8c32e004aaa30cbc931aa82aaf24c6aa2eabc931aa82aae004aaa30cbc531aa82aaf14c6aa2eabc531aa8000a001aaa00000000180000064c46000004531180000b14c6aa0002c931aa8
noncomputable def c290tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2ea7c5314d4001f14c5350aa7c5314d4ba9e64c535000799314d42a9e64c53530c799314d4c330004aac0aac0012ab0bab0004aac2eac4931ab0c33114c6ac0aac4931ab0c33124c6ac000780064d4
noncomputable def c290tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3207339383472) c290tlll c290tllr
noncomputable def c290tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x158626357dd55d498d5f7597526357dd000098d5e54000262328100000355e5405526357ddc31e0049350aa780124d4ba9e0049352ea7c9314d4001f24c5350aa7c9314d4c31f24c53500000003281
noncomputable def c290tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x19860255be165d40956f855860255be101540956f855862635be1661898d6f855750255be155d498d6f8598602557dd015498d6f8597502557dd01540955f7557502557dd56180955f759752635be1
noncomputable def c290tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1753997334493) c290tlrl c290tlrr
noncomputable def c290tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3352160310484) c290tll c290tlr
noncomputable def c290trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2ab124c589aeac4531626c33114c589b0cc19316262ab064c589aeac19316262ab114c589aeac000662666180002468aac0006626000b24c5438002800050e000a64c5438002c53150e5618000246b0cc0006626
noncomputable def c290trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x550249c46561898a71199862629c4655d498a711998600c9c46015498a71199752629c4665d4032711805500c9c4655d4032711aeac0012626c33124c5898aac0012626c330004989958600c9c46
noncomputable def c290trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3207343576614) c290trll c290trlr
noncomputable def c290trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2eabc931556c32f14c5558aabc9315562aaf14c555aeab9931556c32e64c555aeabc53155666180002529975000094a561800025299860249c4665d409271195860249c4655d40002528aab9931556
noncomputable def c290trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x198602498bf65d409262fd58602498bf015409262fd58626298bf661898a62fd57502498bf55d498a62fc00026298bf015498a62ff0cb80125562aae004955aeab8012556000003262fd97526298bf
noncomputable def c290trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3353238246742) c290trrl c290trrr
noncomputable def c290tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474518359110) c290trl c290trr
noncomputable def c290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014530) c290tl c290tr
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x12926314c4c9882494c5203240030000), (unpackWindows 13 3 5 0x6198bab055630cbdd572aaecc3158632ea55d402a80028000), c290t⟩
theorem c290tlll_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tlll.values = true := by
  decide +kernel
theorem c290tllr_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tllr.values = true := by
  decide +kernel
theorem c290tll_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3207339383472) c290tlll c290tllr (by decide +kernel) c290tlll_closed c290tllr_closed
theorem c290tlrl_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tlrl.values = true := by
  decide +kernel
theorem c290tlrr_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tlrr.values = true := by
  decide +kernel
theorem c290tlr_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1753997334493) c290tlrl c290tlrr (by decide +kernel) c290tlrl_closed c290tlrr_closed
theorem c290tl_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3352160310484) c290tll c290tlr (by decide +kernel) c290tll_closed c290tlr_closed
theorem c290trll_closed : every (GhostNGram.checkLocal c290M c290S 2) c290trll.values = true := by
  decide +kernel
theorem c290trlr_closed : every (GhostNGram.checkLocal c290M c290S 2) c290trlr.values = true := by
  decide +kernel
theorem c290trl_closed : every (GhostNGram.checkLocal c290M c290S 2) c290trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3207343576614) c290trll c290trlr (by decide +kernel) c290trll_closed c290trlr_closed
theorem c290trrl_closed : every (GhostNGram.checkLocal c290M c290S 2) c290trrl.values = true := by
  decide +kernel
theorem c290trrr_closed : every (GhostNGram.checkLocal c290M c290S 2) c290trrr.values = true := by
  decide +kernel
theorem c290trr_closed : every (GhostNGram.checkLocal c290M c290S 2) c290trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3353238246742) c290trrl c290trrr (by decide +kernel) c290trrl_closed c290trrr_closed
theorem c290tr_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474518359110) c290trl c290trr (by decide +kernel) c290trl_closed c290trr_closed
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 2) c290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014530) c290tl c290tr (by decide +kernel) c290tl_closed c290tr_closed
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 23050653597
noncomputable def c291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc0e3c383c2cc0b0c2cf080fd3cf00f13cc003030c033030f3002
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c291t⟩
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  decide +kernel
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 1290661397
noncomputable def c292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf130f7c3103c4cf1f0c0c0c00c303030c3c0c
noncomputable def c292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fc0e003cc0fc00bc0203f4cfdf3f4c0e
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c292t⟩
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tl.values = true := by
  decide +kernel
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tr.values = true := by
  decide +kernel
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 3850661397
noncomputable def c293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0c40f130f4c0c00c0c30f0c3c0c
noncomputable def c293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f303800f303f00233f7cfd000bc02
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c293t⟩
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tl.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tr.values = true := by
  decide +kernel
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 10250661397
noncomputable def c294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40f130f7c3d3033c0c00c0c30f0c3c31
noncomputable def c294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fc0e003cc0ff00800ef3f4002c008c0e
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c294t⟩
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tl.values = true := by
  decide +kernel
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tr.values = true := by
  decide +kernel
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 1) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 14090661397
noncomputable def c295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0c40f130f4c0c00c0c30f0c3c0c
noncomputable def c295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30ffc0233f7cfdc008c0e
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c295t⟩
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tl.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tr.values = true := by
  decide +kernel
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 15370661397
noncomputable def c296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d30c7c3103c4c0c00c0c30f0c3c0c
noncomputable def c296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f303803f30ff00203f4cfdf3f7c02
noncomputable def c296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c296tl c296tr
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c296t⟩
theorem c296tl_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tl.values = true := by
  decide +kernel
theorem c296tr_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tr.values = true := by
  decide +kernel
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 1) c296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c296tl c296tr (by decide +kernel) c296tl_closed c296tr_closed
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 21770661397
noncomputable def c297tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0c40f130f4c0c00c0c30f0c3c0c
noncomputable def c297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30ffc0233f7cfdc008c0e
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c297t⟩
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tl.values = true := by
  decide +kernel
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tr.values = true := by
  decide +kernel
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 1) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 23050661397
noncomputable def c298t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x338303f00038c002fc008300e003f400f10c0f4f00c000c030303c0c40002
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c298t⟩
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 2) c298t.values = true := by
  decide +kernel
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 2570661597
noncomputable def c299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f4c3d03c70f100f7c3c30c7c3000c0c3030f3c31
noncomputable def c299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cc0e033f0cff3f700203f70fd33f7c02
noncomputable def c299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c299tl c299tr
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c299t⟩
theorem c299tl_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tl.values = true := by
  decide +kernel
theorem c299tr_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tr.values = true := by
  decide +kernel
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 1) c299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c299tl c299tr (by decide +kernel) c299tl_closed c299tr_closed
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 3850661597
noncomputable def c300tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f40fdf3c70f133c4c3df0c4c3cf0f0c3000c3030f0c00f1
noncomputable def c300tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33c0cf303bc0ec33fc02003800233f7cfdc00b00e
noncomputable def c300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c300tl c300tr
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c300t⟩
theorem c300tl_closed : every (GhostNGram.checkLocal c300M c300S 1) c300tl.values = true := by
  decide +kernel
theorem c300tr_closed : every (GhostNGram.checkLocal c300M c300S 1) c300tr.values = true := by
  decide +kernel
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 1) c300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c300tl c300tr (by decide +kernel) c300tl_closed c300tr_closed
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 8970661597
noncomputable def c301tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf4f03dfc0f7f0f10c3c4f0f10c0f7f031fc0f0f031fc0c000300c0c0f0303c0f000f1
noncomputable def c301tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0cf0c33cf0cf3c03bf0020c03bf00e30008f0fdfc3f400fd3ccf7f33d0c3f7c002
noncomputable def c301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13117) c301tl c301tr
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c301t⟩
theorem c301tl_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tl.values = true := by
  decide +kernel
theorem c301tr_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tr.values = true := by
  decide +kernel
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 2) c301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13117) c301tl c301tr (by decide +kernel) c301tl_closed c301tr_closed
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 10250661597
noncomputable def c302tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cfcc0c3cf0f033000c0c30f0c0f30
noncomputable def c302tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf7c3d3cf7cf1f0c7f3103c4c3d
noncomputable def c302tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c302tll c302tlr
noncomputable def c302trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c2cc0bf02030bc0233f7cfdc008302
noncomputable def c302trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333cf0e303bc0e0c3bf0e
noncomputable def c302tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c302trl c302trr
noncomputable def c302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c302tl c302tr
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c302t⟩
theorem c302tll_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tll.values = true := by
  decide +kernel
theorem c302tlr_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tlr.values = true := by
  decide +kernel
theorem c302tl_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c302tll c302tlr (by decide +kernel) c302tll_closed c302tlr_closed
theorem c302trl_closed : every (GhostNGram.checkLocal c302M c302S 1) c302trl.values = true := by
  decide +kernel
theorem c302trr_closed : every (GhostNGram.checkLocal c302M c302S 1) c302trr.values = true := by
  decide +kernel
theorem c302tr_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c302trl c302trr (by decide +kernel) c302trl_closed c302trr_closed
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 1) c302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c302tl c302tr (by decide +kernel) c302tl_closed c302tr_closed
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 14090661597
noncomputable def c303tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0c40f130f4c3c00c0c30f0c3c3c
noncomputable def c303tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33ffc0233f7cfdc008c0e
noncomputable def c303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c303tl c303tr
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c303t⟩
theorem c303tl_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tl.values = true := by
  decide +kernel
theorem c303tr_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tr.values = true := by
  decide +kernel
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c303tl c303tr (by decide +kernel) c303tl_closed c303tr_closed
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 15370661597
noncomputable def c304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0c40f130f4c3c00c0c30f0c3c3c
noncomputable def c304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33ffc0233f7cfdc008c0e
noncomputable def c304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c304tl c304tr
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c304t⟩
theorem c304tl_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tl.values = true := by
  decide +kernel
theorem c304tr_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tr.values = true := by
  decide +kernel
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c304tl c304tr (by decide +kernel) c304tl_closed c304tr_closed
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 16650661597
noncomputable def c305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0c40f130f4c3c00c0c30f0c3c3c
noncomputable def c305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0380ff33ffc0233f7cfdc008c0e
noncomputable def c305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c305tl c305tr
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c305t⟩
theorem c305tl_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tl.values = true := by
  decide +kernel
theorem c305tr_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tr.values = true := by
  decide +kernel
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c305tl c305tr (by decide +kernel) c305tl_closed c305tr_closed
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 21770661597
noncomputable def c306tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1f0f3c3103c7c3000c303030c0c3c
noncomputable def c306tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4c3df0f4ff1f3c43f1cfc7ff1
noncomputable def c306tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c306tll c306tlr
noncomputable def c306trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02fff4002c00b3fd33f7cfd0ff4ffd
noncomputable def c306trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff0ff33ffcce303bc0e33380ff
noncomputable def c306tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c306trl c306trr
noncomputable def c306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c306tl c306tr
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c306t⟩
theorem c306tll_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tll.values = true := by
  decide +kernel
theorem c306tlr_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tlr.values = true := by
  decide +kernel
theorem c306tl_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c306tll c306tlr (by decide +kernel) c306tll_closed c306tlr_closed
theorem c306trl_closed : every (GhostNGram.checkLocal c306M c306S 1) c306trl.values = true := by
  decide +kernel
theorem c306trr_closed : every (GhostNGram.checkLocal c306M c306S 1) c306trr.values = true := by
  decide +kernel
theorem c306tr_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c306trl c306trr (by decide +kernel) c306trl_closed c306trr_closed
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c306tl c306tr (by decide +kernel) c306tl_closed c306tr_closed
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 23050661597
noncomputable def c307t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30ff0033803ce00038c002fc008300e003f400f10c0f4f03c000c030303c0c40002
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c307t⟩
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 2) c307t.values = true := by
  decide +kernel
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 2570677577
noncomputable def c308tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf333cfcc003cc0f0330ccc0c3000c3030f0c0f30
noncomputable def c308tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f400203f70fd33f70f133c7331fcf303103c7cf1
noncomputable def c308tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c308tll c308tlr
noncomputable def c308trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303bc0ef30800ec0380c2c30b30230083023c08cc2
noncomputable def c308trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3fcce303fc0f033b0cecc38f0efc38cce
noncomputable def c308tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c308trl c308trr
noncomputable def c308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c308tl c308tr
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c308t⟩
theorem c308tll_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tll.values = true := by
  decide +kernel
theorem c308tlr_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tlr.values = true := by
  decide +kernel
theorem c308tl_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c308tll c308tlr (by decide +kernel) c308tll_closed c308tlr_closed
theorem c308trl_closed : every (GhostNGram.checkLocal c308M c308S 1) c308trl.values = true := by
  decide +kernel
theorem c308trr_closed : every (GhostNGram.checkLocal c308M c308S 1) c308trr.values = true := by
  decide +kernel
theorem c308tr_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c308trl c308trr (by decide +kernel) c308trl_closed c308trr_closed
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c308tl c308tr (by decide +kernel) c308tl_closed c308tr_closed
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 7690677357
noncomputable def c309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303f0023008c0e00c40f100c0c3000300fd
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c309t⟩
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  decide +kernel
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 11914677217
noncomputable def c310t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f3038003003c0fd00c0c3003c7002
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c310t⟩
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 1) c310t.values = true := by
  decide +kernel
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 12042677217
noncomputable def c311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc0e000c00f03f400200c0c3003c7002
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c311t⟩
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  decide +kernel
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 12554677217
noncomputable def c312tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f430f100fc400fd3c0c000f0000c0c0300c0c000f1
noncomputable def c312tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c03c00330003c300f0c038f00e3000bc0023003830ce
noncomputable def c312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196610) c312tl c312tr
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3300), c312t⟩
theorem c312tl_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tl.values = true := by
  decide +kernel
theorem c312tr_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tr.values = true := by
  decide +kernel
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 2) c312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196610) c312tl c312tr (by decide +kernel) c312tl_closed c312tr_closed
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 12682677217
noncomputable def c313t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3c00f303cf0ec308c0e00cf30203f70023cc003030c033003c40c2
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c313t⟩
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 1) c313t.values = true := by
  decide +kernel
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 15370677397
noncomputable def c314tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4c31f0c4c0c00c0c30f0c3c0c
noncomputable def c314tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30ffc0233f7cfdc008c0e
noncomputable def c314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c314tl c314tr
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c314t⟩
theorem c314tl_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tl.values = true := by
  decide +kernel
theorem c314tr_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tr.values = true := by
  decide +kernel
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c314tl c314tr (by decide +kernel) c314tl_closed c314tr_closed
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 15370677537
noncomputable def c315tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x10c60016cb0000067f67100543fb3cb02ed0fecf2c37b43fb3cb04336005b28000880cfeac000000006000003fb3180000a001b2810c880cfeac
noncomputable def c315tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xbbdf679da1def7d9e76841158000a99000bd9e768405df679da10000000ca040007663281da1867f671011580067d464560019f5000000d9895
noncomputable def c315tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 723192371652) c315tll c315tlr
noncomputable def c315trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x10c6000663e015067f5938002800040e000afecd0398c60000b1ada180b663b40540000302da180b676c59158000ad92a180b663b62ba8000302
noncomputable def c315trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4322005979ca8600cf676da18033d9d800880065e72ef6fecd19b7bdbfb3466ded067f59399b40000b5a0176fecd1990cd8016466
noncomputable def c315tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 804259878478) c315trl c315trr
noncomputable def c315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 723168107953) c315tl c315tr
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xcfe80167f66033c0030000), (unpackWindows 16 3 5 0xdef65ded0cd80bb432200450c66d0c2a18c8ac115ef682ed002a00028000), c315t⟩
theorem c315tll_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tll.values = true := by
  decide +kernel
theorem c315tlr_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tlr.values = true := by
  decide +kernel
theorem c315tl_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 723192371652) c315tll c315tlr (by decide +kernel) c315tll_closed c315tlr_closed
theorem c315trl_closed : every (GhostNGram.checkLocal c315M c315S 2) c315trl.values = true := by
  decide +kernel
theorem c315trr_closed : every (GhostNGram.checkLocal c315M c315S 2) c315trr.values = true := by
  decide +kernel
theorem c315tr_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 804259878478) c315trl c315trr (by decide +kernel) c315trl_closed c315trr_closed
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 2) c315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 723168107953) c315tl c315tr (by decide +kernel) c315tl_closed c315tr_closed
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 15370677577
noncomputable def c316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f4cfdf3c70f133c40fdf0c4c3cf0f0c3000c3030f0c00f1
noncomputable def c316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fccce033b0cef33b00e303bc02000b002003bc0e
noncomputable def c316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c316tl c316tr
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c316t⟩
theorem c316tl_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tl.values = true := by
  decide +kernel
theorem c316tr_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tr.values = true := by
  decide +kernel
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 1) c316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c316tl c316tr (by decide +kernel) c316tl_closed c316tr_closed
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 16650677597
noncomputable def c317t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc023038c3f03c40fd00c0c3030f3002
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c317t⟩
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 1) c317t.values = true := by
  decide +kernel
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 20490677357
noncomputable def c318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40310cc40f1003030c00c0c303cc00cc
noncomputable def c318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f3038f0e30ff0c2300b3023c08cc2
noncomputable def c318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c318tl c318tr
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c318t⟩
theorem c318tl_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tl.values = true := by
  decide +kernel
theorem c318tr_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tr.values = true := by
  decide +kernel
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 1) c318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c318tl c318tr (by decide +kernel) c318tl_closed c318tr_closed
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 24458677217
noncomputable def c319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30383c330fc0fd00c0c3003c7002
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c319t⟩
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  decide +kernel
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 24714677217
noncomputable def c320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfcf0ecf08c0e0f0f30203f70023cc003030c033003c70c2
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c320t⟩
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  decide +kernel
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 24842677217
noncomputable def c321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfcf0ecf08c0e0f0f302c00830203c403030c0f3003f70c2
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c321t⟩
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  decide +kernel
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 25098677217
noncomputable def c322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3038ffdc0080fd00c0c3003c4cfd
noncomputable def c322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c322tl c322tr
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c322t⟩
theorem c322tl_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tl.values = true := by
  decide +kernel
theorem c322tr_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tr.values = true := by
  decide +kernel
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c322tl c322tr (by decide +kernel) c322tl_closed c322tr_closed
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 25354677217
noncomputable def c323tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe6b8004abc15abb639aa8e6aed8e6aa15ae0012af056ae004aaa39ab8012aa8000000006000003629180000a001aaa0002b639aa8
noncomputable def c323tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbab51cd5f76ead02557dde7340955f74aad47357dd00000355e540004735795e6b8d8e6bc000000032810001148ca04aad02557dd
noncomputable def c323tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1489873640176) c323tlll c323tllr
noncomputable def c323tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xd73800024680550000302000a0001438002b62950e2ab51cd6fc6ead4735bf12ab40956fc6ead0255bf1e7340956fc79cd4735bf1
noncomputable def c323tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaad00cde46e6b8004b8d95ae3639e36e6b8d8e78db9ae0006e36015526c749805565b1d2656b8001b8d95ae0012e36
noncomputable def c323tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22843956518) c323tlrl c323tlrr
noncomputable def c323tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3972114110429) c323tll c323tlr
noncomputable def c323trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x56ae004955b9cd472de46d5d4000252b5ce000094ae7340937918aad472de46e7340337918aad024de46bab4093791aead472de46
noncomputable def c323trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x19b1483d73926c759b57565b1d66d73996c759b5ce19b1d6656aed8e555b9abb639556d5d466c759b57549b1d66
noncomputable def c323trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3963046929750) c323trll c323trlr
noncomputable def c323trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x569e0049b5eead472d8bfe7351cb62fc00780066d7e73409362fc000472d8bf000003362fcaad024d8bfbab409362fcaad472d8bf
noncomputable def c323trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x35ce65b1cebd73926c73ac05565b1cebd5d596c73ac05549b1ceb001ed8e5b5d5a7b6396d7e69ed8e5b5f57549b1ceb
noncomputable def c323trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3961973188311) c323trrl c323trrr
noncomputable def c323tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 106632323) c323trl c323trr
noncomputable def c323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3207536107078) c323tl c323tr
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xd8e400965b1936266c6396824d019ad8a40030000), (unpackWindows 12 3 5 0xd739cd715ae739abab4556b9abab57d5d402a80028000), c323t⟩
theorem c323tlll_closed : every (GhostNGram.checkLocal c323M c323S 2) c323tlll.values = true := by
  decide +kernel
theorem c323tllr_closed : every (GhostNGram.checkLocal c323M c323S 2) c323tllr.values = true := by
  decide +kernel
theorem c323tll_closed : every (GhostNGram.checkLocal c323M c323S 2) c323tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1489873640176) c323tlll c323tllr (by decide +kernel) c323tlll_closed c323tllr_closed
theorem c323tlrl_closed : every (GhostNGram.checkLocal c323M c323S 2) c323tlrl.values = true := by
  decide +kernel
theorem c323tlrr_closed : every (GhostNGram.checkLocal c323M c323S 2) c323tlrr.values = true := by
  decide +kernel
theorem c323tlr_closed : every (GhostNGram.checkLocal c323M c323S 2) c323tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22843956518) c323tlrl c323tlrr (by decide +kernel) c323tlrl_closed c323tlrr_closed
theorem c323tl_closed : every (GhostNGram.checkLocal c323M c323S 2) c323tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3972114110429) c323tll c323tlr (by decide +kernel) c323tll_closed c323tlr_closed
theorem c323trll_closed : every (GhostNGram.checkLocal c323M c323S 2) c323trll.values = true := by
  decide +kernel
theorem c323trlr_closed : every (GhostNGram.checkLocal c323M c323S 2) c323trlr.values = true := by
  decide +kernel
theorem c323trl_closed : every (GhostNGram.checkLocal c323M c323S 2) c323trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3963046929750) c323trll c323trlr (by decide +kernel) c323trll_closed c323trlr_closed
theorem c323trrl_closed : every (GhostNGram.checkLocal c323M c323S 2) c323trrl.values = true := by
  decide +kernel
theorem c323trrr_closed : every (GhostNGram.checkLocal c323M c323S 2) c323trrr.values = true := by
  decide +kernel
theorem c323trr_closed : every (GhostNGram.checkLocal c323M c323S 2) c323trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3961973188311) c323trrl c323trrr (by decide +kernel) c323trrl_closed c323trrr_closed
theorem c323tr_closed : every (GhostNGram.checkLocal c323M c323S 2) c323tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 106632323) c323trl c323trr (by decide +kernel) c323trl_closed c323trr_closed
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 2) c323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3207536107078) c323tl c323tr (by decide +kernel) c323tl_closed c323tr_closed
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 25482677217
noncomputable def c324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc080fdc008f3000c0c300cc00f1
noncomputable def c324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcf0e0f0b3c230383f3
noncomputable def c324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c324tl c324tr
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c324t⟩
theorem c324tl_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tl.values = true := by
  decide +kernel
theorem c324tr_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tr.values = true := by
  decide +kernel
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c324tl c324tr (by decide +kernel) c324tl_closed c324tr_closed
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 10693217
noncomputable def c325tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6226b8ae2818862e2b8a09a18b8ae280a89ae2b8a0000a001a280002ae2b8a0000000006000001a2b1800000b8ac600a862e2b8a0
noncomputable def c325tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9a18003a282689ba2b8a02a18003a281886000e8a09a18e8ae280a89ba2b8a0000ae8ae280a863a2b8a06218e8ae281889ba2b8a0
noncomputable def c325tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2648298404000) c325tlll c325tllr
noncomputable def c325tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15007466c405445719b1431115c66c513445719b10001158ca0400000d15956226003a282689800e8a00000000ca040004571595
noncomputable def c325tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2800040e4310074573513401d15cd01500000c0913445715cd44d007466c405445715cd431115c573405401d15cd
noncomputable def c325tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1152126884273) c325tlrl c325tlrr
noncomputable def c325tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724104702112) c325tll c325tlr
noncomputable def c325trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15007458b8054457162e431115c58b9134457162e015003458b90c400d162e000ab8ad038002ba2b40e43100001c6913400d162e
noncomputable def c325trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26861a2b4469a180019118a861a2b446621868ad118a86000644644d007458b90c4000073a44d00001ce98860006446
noncomputable def c325trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1152126883374) c325trll c325trlr
noncomputable def c325trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6218e8ad119889ae2b4469a26b8ad118a863a2b4466218b8ad11a6862e2b446622668ad11a6899a2b4462a18b8ad118a89ae2b446
noncomputable def c325trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2689800e4469a180039118a89800e44662260039118a86000e4462a26e8ad119889ba2b4469a26e8ad119886000e446
noncomputable def c325trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2647371461702) c325trrl c325trrr
noncomputable def c325tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724132082758) c325trl c325trr
noncomputable def c325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 698528782) c325tl c325tr
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x1d18ae203440073a2b5c5668ac0030000), (unpackWindows 11 3 5 0x1344d88995139a18c430a862268431002a00028000), c325t⟩
theorem c325tlll_closed : every (GhostNGram.checkLocal c325M c325S 2) c325tlll.values = true := by
  decide +kernel
theorem c325tllr_closed : every (GhostNGram.checkLocal c325M c325S 2) c325tllr.values = true := by
  decide +kernel
theorem c325tll_closed : every (GhostNGram.checkLocal c325M c325S 2) c325tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2648298404000) c325tlll c325tllr (by decide +kernel) c325tlll_closed c325tllr_closed
theorem c325tlrl_closed : every (GhostNGram.checkLocal c325M c325S 2) c325tlrl.values = true := by
  decide +kernel
theorem c325tlrr_closed : every (GhostNGram.checkLocal c325M c325S 2) c325tlrr.values = true := by
  decide +kernel
theorem c325tlr_closed : every (GhostNGram.checkLocal c325M c325S 2) c325tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1152126884273) c325tlrl c325tlrr (by decide +kernel) c325tlrl_closed c325tlrr_closed
theorem c325tl_closed : every (GhostNGram.checkLocal c325M c325S 2) c325tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724104702112) c325tll c325tlr (by decide +kernel) c325tll_closed c325tlr_closed
theorem c325trll_closed : every (GhostNGram.checkLocal c325M c325S 2) c325trll.values = true := by
  decide +kernel
theorem c325trlr_closed : every (GhostNGram.checkLocal c325M c325S 2) c325trlr.values = true := by
  decide +kernel
theorem c325trl_closed : every (GhostNGram.checkLocal c325M c325S 2) c325trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1152126883374) c325trll c325trlr (by decide +kernel) c325trll_closed c325trlr_closed
theorem c325trrl_closed : every (GhostNGram.checkLocal c325M c325S 2) c325trrl.values = true := by
  decide +kernel
theorem c325trrr_closed : every (GhostNGram.checkLocal c325M c325S 2) c325trrr.values = true := by
  decide +kernel
theorem c325trr_closed : every (GhostNGram.checkLocal c325M c325S 2) c325trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2647371461702) c325trrl c325trrr (by decide +kernel) c325trrl_closed c325trrr_closed
theorem c325tr_closed : every (GhostNGram.checkLocal c325M c325S 2) c325tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724132082758) c325trl c325trr (by decide +kernel) c325trl_closed c325trr_closed
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 2) c325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 698528782) c325tl c325tr (by decide +kernel) c325tl_closed c325tr_closed
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 10709217
noncomputable def c326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e3c383c2cc0b0c2cf080f103f433000c0c303cc3002
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c326t⟩
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 1) c326t.values = true := by
  decide +kernel
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 74717237
noncomputable def c327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303f700230380cc00c0c3000300f1
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c327t⟩
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  decide +kernel
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 74717257
noncomputable def c328t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc30f0cc0203f7002303803103c400c00c0c30033003d
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c328t⟩
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 1) c328t.values = true := by
  decide +kernel
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 74717277
noncomputable def c329t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f0020038c0e03c40fd00c0c300330002
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c329t⟩
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 1) c329t.values = true := by
  decide +kernel
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 74717337
noncomputable def c330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0e0f0f0c2c00b30230380cc03c433000c0c303cc00fd
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c330t⟩
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  decide +kernel
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 74717357
noncomputable def c331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf103300310cc400c00c0c303cc030c
noncomputable def c331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33308c0e3c38f02c008c02cc0b0c2
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c331t⟩
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tl.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tr.values = true := by
  decide +kernel
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 1) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 74717377
noncomputable def c332t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0e0f0f0c20c0b30230380f103f4f3000c0c300333002
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c332t⟩
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 1) c332t.values = true := by
  decide +kernel
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 74717477
noncomputable def c333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f00230380f100c0c3003f00fd
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c333t⟩
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  decide +kernel
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 74717537
noncomputable def c334tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x4563b8bc533009562f157c02558bc001003562f18ab8012aa8baae004aaa005c02558bcba98004aaa0aa60012aa86298004aaa00004771da0000000006000001ab1da0000a001aaa0aab8012aa8
noncomputable def c334tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbaaf2ac7780002c771de02aaf2ac77818a64ab1de0ba992ac77818abcab1de0000b2ac77814cc6e3b8bc55f1b8ee2f00046e3b8bc533158ee2f157c563b8bc0171b8ee2f0aa64ab1de0
noncomputable def c334tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24786483388) c334tlll c334tllr
noncomputable def c334tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x55563bbb153140956ec55750255bb10001b8ede5400000d5795000158ede540550255bb1000158eca06eabc771de00000000ca04aabc771de062991dc7782ea64771de062af1dc77800006e3b281
noncomputable def c334tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x55d5b8edf7405500003020155b8edf754c5563b7dd55d558edf754c56e3b7dd55d40955f7405502557dd53140955f754c56e3bbb155d558eeec40556e3bbb155d5b8eeec4055563b7dd
noncomputable def c334tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1427361741745) c334tlrl c334tlrr
noncomputable def c334tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 731829968352) c334tll c334tlr
noncomputable def c334trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1575000094a55d5b8ed9194c5000094a0155b8ed9194c5563b64655d558ed9194c56e3b64655d409559180550255646531409559194c500d56465314000246805500d564655d40355918055563b646
noncomputable def c334trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2aae6ac55b98ab9ab156e62986ac55b80029ab156e2a986ac55baea61ab156e62ae004955aea600125562aae0049558aa600125566298001955aea600065566298004955aeab8012556
noncomputable def c334trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 731755078998) c334trll c334trlr
noncomputable def c334trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1aaf40362af1dc55baeabc77156eba991dc55b8aa6477156e62991dc55b8aabc77156ebaaf2ac55b8aabcab156e62af2ac55b98a64ab156e000b2ac55b8aa64ab156eba992ac55b8002c77156e
noncomputable def c334trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x62af1dbf0aeeabc76fc2bba991dbf0acaa6476fc2b62991dbf0acaabc76fc2bbaaf2abf0acaabcaafc2b62af2abf0ad8a64aafc2b000b2abf0acaa64aafc2bba992abf0ac002c76fc2b
noncomputable def c334trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 74904579) c334trrl c334trrr
noncomputable def c334tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3207160599918) c334trl c334trr
noncomputable def c334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c334tl c334tr
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x371dd63b04aa0354009477195626ac40030000), (unpackWindows 11 3 5 0x1755d8ab9557ba98c530aa62aea531402a80028000), c334t⟩
theorem c334tlll_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tlll.values = true := by
  decide +kernel
theorem c334tllr_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tllr.values = true := by
  decide +kernel
theorem c334tll_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24786483388) c334tlll c334tllr (by decide +kernel) c334tlll_closed c334tllr_closed
theorem c334tlrl_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tlrl.values = true := by
  decide +kernel
theorem c334tlrr_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tlrr.values = true := by
  decide +kernel
theorem c334tlr_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1427361741745) c334tlrl c334tlrr (by decide +kernel) c334tlrl_closed c334tlrr_closed
theorem c334tl_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 731829968352) c334tll c334tlr (by decide +kernel) c334tll_closed c334tlr_closed
theorem c334trll_closed : every (GhostNGram.checkLocal c334M c334S 2) c334trll.values = true := by
  decide +kernel
theorem c334trlr_closed : every (GhostNGram.checkLocal c334M c334S 2) c334trlr.values = true := by
  decide +kernel
theorem c334trl_closed : every (GhostNGram.checkLocal c334M c334S 2) c334trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 731755078998) c334trll c334trlr (by decide +kernel) c334trll_closed c334trlr_closed
theorem c334trrl_closed : every (GhostNGram.checkLocal c334M c334S 2) c334trrl.values = true := by
  decide +kernel
theorem c334trrr_closed : every (GhostNGram.checkLocal c334M c334S 2) c334trrr.values = true := by
  decide +kernel
theorem c334trr_closed : every (GhostNGram.checkLocal c334M c334S 2) c334trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 74904579) c334trrl c334trrr (by decide +kernel) c334trrl_closed c334trrr_closed
theorem c334tr_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3207160599918) c334trl c334trr (by decide +kernel) c334trl_closed c334trr_closed
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 2) c334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c334tl c334tr (by decide +kernel) c334tl_closed c334tr_closed
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 74717577
noncomputable def c335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cc0e3c383c2cc0b0c2cf080fd0ff00f13cc003030c033003f3002
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c335t⟩
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  decide +kernel
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 74717597
noncomputable def c336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f00230380f100c0c3003f00fd
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c336t⟩
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  decide +kernel
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 138717217
noncomputable def c337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3c008c0e03c403030c00fd
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c337t⟩
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 1) c337t.values = true := by
  decide +kernel
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 202717217
noncomputable def c338t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c00e30380ce03f400200c0c3003c7002
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c338t⟩
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 1) c338t.values = true := by
  decide +kernel
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 7946717217
noncomputable def c339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3033cc0ecc0b0c23c380f103f433000c0c303cc3002
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c339t⟩
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  decide +kernel
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 10506717217
noncomputable def c340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3033cc0ecc0b0c23c380fdc008f3000c0c3003c4302
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c340t⟩
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 1) c340t.values = true := by
  decide +kernel
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 15626717217
noncomputable def c341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc008c0e0f0cc3d00c0c3003c40fd
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c341t⟩
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  decide +kernel
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 16906717217
noncomputable def c342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc0e0f0c0fd00c0c3003c7002
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c342t⟩
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  decide +kernel
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 20746717217
noncomputable def c343tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xaad426fcd8aaab09bf3634aac26fcd8000b09bf362aad00109a8d2b400426a0aaac26fcd8d2aa00426a0aaa80109a8aaaa00426a00003f2fca0000000006000001a6fca0000a001a6a0aad00109a8
noncomputable def c343tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x137e5a5400065f9695000197e4a040000003281000137e4a0400000d3695aab4fcbf3634aabf2fcd82ab4fcbf360aaabf2fcd8d2b509bf360002bf2fcd8aaaafcbf3634ad3f2fcd8
noncomputable def c343tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2932727020760) c343tlll c343tllr
noncomputable def c343tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5565f9ae9555537e6ba55a54df9ae95694084eba40550213ae95554084eba40554df9ae9555597e5b555a54df96d5015597e5b540554df96d55554084db555a502136d5555537e5b555a565f96d5
noncomputable def c343tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x569537e74f805565f9d3e015537e74f95550213d3e5694084f4f95554df9d3e5694034f4f805500d3d3e5554034f4f8002800050e569597e6ba40550000302569400020680550213d3e
noncomputable def c343tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1466032954089) c343tlrl c343tlrr
noncomputable def c343tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22819190485) c343tll c343tlr
noncomputable def c343trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2aaa9a6f566000a69bd598aaa9a6f566aab4004153b4aa801054e2ab4004153b4ad001054e2aaa004153aaad000654ed2b400195395a50000842569597e74f955500008422ab4001953aaaa801054e
noncomputable def c343trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xaaaafcbd59b4aabf2f566000afcbd59aaad426f566d2b509bd598aaabf2f566d2ab09bd598aaac26f566aaab09bd59b4ad1a6f5662ab469bd59aaad1a6f566000b09bd598aad426f566
noncomputable def c343trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3619208754534) c343trll c343trlr
noncomputable def c343trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x34aabf2db2b2aaafcb6caeaaabf2db2bd2b509b6cacaad426db2baab509b6cac002bf2db2baaab09b6cac002c26db2b2aab09b6cac0001a6d403aab4fcbd59b4ad3f2f5660000fcb500f4aac26db2b
noncomputable def c343trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x556d97e5edd5ab65f97b7001197e5edd55b4df97b756ad37e5edc05b65f97b7001137e5edd55b02137b756ac084dedc00400d37b7aab4fcb6caf4ad3f2db2b016c084dedc05b4df97b7
noncomputable def c343trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733700348715) c343trrl c343trrr
noncomputable def c343tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733700355430) c343trl c343trr
noncomputable def c343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1466032954686) c343tl c343tr
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x32fccdf90426034c0083f2f84de69bc0030000), (unpackWindows 11 3 5 0x1a56aaad155ad2ab5554aaaab4a555402a80028000), c343t⟩
theorem c343tlll_closed : every (GhostNGram.checkLocal c343M c343S 2) c343tlll.values = true := by
  decide +kernel
theorem c343tllr_closed : every (GhostNGram.checkLocal c343M c343S 2) c343tllr.values = true := by
  decide +kernel
theorem c343tll_closed : every (GhostNGram.checkLocal c343M c343S 2) c343tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2932727020760) c343tlll c343tllr (by decide +kernel) c343tlll_closed c343tllr_closed
theorem c343tlrl_closed : every (GhostNGram.checkLocal c343M c343S 2) c343tlrl.values = true := by
  decide +kernel
theorem c343tlrr_closed : every (GhostNGram.checkLocal c343M c343S 2) c343tlrr.values = true := by
  decide +kernel
theorem c343tlr_closed : every (GhostNGram.checkLocal c343M c343S 2) c343tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1466032954089) c343tlrl c343tlrr (by decide +kernel) c343tlrl_closed c343tlrr_closed
theorem c343tl_closed : every (GhostNGram.checkLocal c343M c343S 2) c343tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22819190485) c343tll c343tlr (by decide +kernel) c343tll_closed c343tlr_closed
theorem c343trll_closed : every (GhostNGram.checkLocal c343M c343S 2) c343trll.values = true := by
  decide +kernel
theorem c343trlr_closed : every (GhostNGram.checkLocal c343M c343S 2) c343trlr.values = true := by
  decide +kernel
theorem c343trl_closed : every (GhostNGram.checkLocal c343M c343S 2) c343trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3619208754534) c343trll c343trlr (by decide +kernel) c343trll_closed c343trlr_closed
theorem c343trrl_closed : every (GhostNGram.checkLocal c343M c343S 2) c343trrl.values = true := by
  decide +kernel
theorem c343trrr_closed : every (GhostNGram.checkLocal c343M c343S 2) c343trrr.values = true := by
  decide +kernel
theorem c343trr_closed : every (GhostNGram.checkLocal c343M c343S 2) c343trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733700348715) c343trrl c343trrr (by decide +kernel) c343trrl_closed c343trrr_closed
theorem c343tr_closed : every (GhostNGram.checkLocal c343M c343S 2) c343tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733700355430) c343trl c343trr (by decide +kernel) c343trl_closed c343trr_closed
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 2) c343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1466032954686) c343tl c343tr (by decide +kernel) c343tl_closed c343tr_closed
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 23306717217
noncomputable def c344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc3c303fcc0e0f0b3c23c3b30203f70023cc003030c033003c70c2
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c344t⟩
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  decide +kernel
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 394717217
noncomputable def c345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0e0f0f3c2cc0b0c230380f103f433000c0c303cc3002
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c345t⟩
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  decide +kernel
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 458717277
noncomputable def c346tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30020cc40f103f4f3000c0c300cc030c
noncomputable def c346tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f08c0e3c383c2030b0c2330b3c2
noncomputable def c346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c346tl c346tr
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c346t⟩
theorem c346tl_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tl.values = true := by
  decide +kernel
theorem c346tr_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tr.values = true := by
  decide +kernel
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c346tl c346tr (by decide +kernel) c346tl_closed c346tr_closed
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 458717297
noncomputable def c347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c3c33308fc230380f103f430c00c0c300cc7002
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c347t⟩
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  decide +kernel
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 458717337
noncomputable def c348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cc0e3c3b3c2c308cc23f0b00203c40fd0c3003030c0f300cc7302
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c348t⟩
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  decide +kernel
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 458717357
noncomputable def c349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00833103c40fd003030c00c0c303cc0031
noncomputable def c349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f08c0e3c38cc2cc08f02c30b3c2
noncomputable def c349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c349tl c349tr
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c349t⟩
theorem c349tl_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tl.values = true := by
  decide +kernel
theorem c349tr_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tr.values = true := by
  decide +kernel
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c349tl c349tr (by decide +kernel) c349tl_closed c349tr_closed
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 458717377
noncomputable def c350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x80f103f430c00c0c303cc0331
noncomputable def c350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc0e3c3b3c2cc0b0c23308fc2
noncomputable def c350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c350tl c350tr
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c350t⟩
theorem c350tl_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tl.values = true := by
  decide +kernel
theorem c350tr_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tr.values = true := by
  decide +kernel
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c350tl c350tr (by decide +kernel) c350tl_closed c350tr_closed
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 458717397
noncomputable def c351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00833103c40fd003030c00c0c303cc0031
noncomputable def c351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc0e3c38003330b3c2cc08f02c308fc2
noncomputable def c351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c351tl c351tr
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c351t⟩
theorem c351tl_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tl.values = true := by
  decide +kernel
theorem c351tr_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tr.values = true := by
  decide +kernel
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c351tl c351tr (by decide +kernel) c351tl_closed c351tr_closed
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 458717437
noncomputable def c352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30383c333083fdc008fc203c433c0cc4cf000c0c303fc00fd
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c352t⟩
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  decide +kernel
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 458717477
noncomputable def c353t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e0f0f0023308fc20cc40f100c0c300cf00fd
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c353t⟩
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 1) c353t.values = true := by
  decide +kernel
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 458717497
noncomputable def c354tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0833d03f70020cf033100c0c303cc00f1
noncomputable def c354tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3030ccc30f0cc0e330b3c23f08f0e
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c354t⟩
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tl.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tr.values = true := by
  decide +kernel
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 1) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 458717557
noncomputable def c355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cc0e3c3b3c2c308cc23f0b00203c40fd0cf003030c0f300cc7302
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c355t⟩
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  decide +kernel
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 458717577
noncomputable def c356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30020cc40f103f4f3000c0c300cc033c
noncomputable def c356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc0e3c3b3c2030b0c23308fc2
noncomputable def c356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c356tl c356tr
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c356t⟩
theorem c356tl_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tl.values = true := by
  decide +kernel
theorem c356tr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tr.values = true := by
  decide +kernel
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c356tl c356tr (by decide +kernel) c356tl_closed c356tr_closed
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 458717597
noncomputable def c357tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0080f103f433c00c0c303cc0331
noncomputable def c357tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf0e030cfc2c308cc2cf08c0e
noncomputable def c357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c357tl c357tr
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c357t⟩
theorem c357tl_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tl.values = true := by
  decide +kernel
theorem c357tr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tr.values = true := by
  decide +kernel
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c357tl c357tr (by decide +kernel) c357tl_closed c357tr_closed
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 522717217
noncomputable def c358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0e0f0f3c2cc0b0c230380fdc008f3000c0c3003c4302
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c358t⟩
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 1) c358t.values = true := by
  decide +kernel
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 586717217
noncomputable def c359t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c3c33c3b3c23038003cc080fdc008f3000c0c3003c70c2
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c359t⟩
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 1) c359t.values = true := by
  decide +kernel
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c360M : Machine 4 := unpackMachine4 714717237
noncomputable def c360tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf1303c430cc3c333f0cccc0c0c00c000c300300c0c3c00c
noncomputable def c360tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f3fcfcc03f30cfcf33f330008300e003f4c0fdf03f7300e
noncomputable def c360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246001) c360tl c360tr
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c360t⟩
theorem c360tl_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tl.values = true := by
  decide +kernel
theorem c360tr_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tr.values = true := by
  decide +kernel
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 2) c360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246001) c360tl c360tr (by decide +kernel) c360tl_closed c360tr_closed
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 714717257
noncomputable def c361tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc033c00c3c030000c000c03030cc0c3000c
noncomputable def c361tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300f400f1c03c70031cc333f0cc000c7c031
noncomputable def c361tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c361tll c361tlr
noncomputable def c361tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcfcfc3f33cfcc03f33c3cff0f3c0fcc30f3cc008300e3000800fdc03f7c0fd0c00b30f3
noncomputable def c361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c361tl c361tr
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c361t⟩
theorem c361tll_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tll.values = true := by
  decide +kernel
theorem c361tlr_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tlr.values = true := by
  decide +kernel
theorem c361tl_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c361tll c361tlr (by decide +kernel) c361tll_closed c361tlr_closed
theorem c361tr_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tr.values = true := by
  decide +kernel
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 2) c361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c361tl c361tr (by decide +kernel) c361tl_closed c361tr_closed
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 714717337
noncomputable def c362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0e0fcf0c2c00b3023038ccc03c4f3000c0c300c300fd
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c362t⟩
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  decide +kernel
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 714717357
noncomputable def c363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf4ccc03c4c0c00c0c303cc0f0c
noncomputable def c363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf0e03cf0c203f7002cc08c0e
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c363t⟩
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tl.values = true := by
  decide +kernel
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tr.values = true := by
  decide +kernel
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 1) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 714717377
noncomputable def c364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30c38f0ec30b3020308c0e03f4ccc03c433000c0c303cc3002
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c364t⟩
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  decide +kernel
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 714717537
noncomputable def c365tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x14c6563baa85318004aaa14cb8012aa8000b58eeaa00006eb1da400000000600000563b18000006ac76900028006aa8
noncomputable def c365tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x554ab1de42ab31dd62f18acc7758bcbab31dd62f2eac82558bc001203562f0aac82558bc62b209562f0004c7758bc
noncomputable def c365tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1429106571944) c365tlll c365tllr
noncomputable def c365tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaa60255bb100011d8ca0400000d579500011dd5e559756eb1de465d52ac77900556eb1de46315bac77900000003281
noncomputable def c365tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a991dd5f758a602557ddba980955f76ea64775bb1ba980956ec4aa64775bb162991dd6ec4aa602557dd
noncomputable def c365tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1693830175665) c365tlrl c365tlrr
noncomputable def c365tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1702227549668) c365tll c365tlr
noncomputable def c365trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaa602556462a9803559198a600d5646ba980355918002d63b50eba991dd5f740550000302000a00014398c5000091a
noncomputable def c365trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x14cb801255665d400025294c600065565318004955aea64775646ba980955918aa6477564662991dd59198c5000094a
noncomputable def c365trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1693830174278) c365trll c365trlr
noncomputable def c365trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x18c56eb166e63152ac59b99754ab166e0155bac59b99751ab166e532f58ed5580551ab166e63146ac59b80554ab166e
noncomputable def c365trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x65d5babf2cc0556eafcb36315babf2cd8c54aafcb300006abd20c0006eaf48301552abf2cd9754aafcb3
noncomputable def c365trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1749509936750) c365trrl c365trrr
noncomputable def c365tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1427630175574) c365trl c365trr
noncomputable def c365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1693902657501) c365tl c365tr
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2b1dc77504aa03540096eb195626ac40030000), (unpackWindows 10 3 5 0x14cba98cba98c530aa632ea631402a80028000), c365t⟩
theorem c365tlll_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tlll.values = true := by
  decide +kernel
theorem c365tllr_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tllr.values = true := by
  decide +kernel
theorem c365tll_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1429106571944) c365tlll c365tllr (by decide +kernel) c365tlll_closed c365tllr_closed
theorem c365tlrl_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tlrl.values = true := by
  decide +kernel
theorem c365tlrr_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tlrr.values = true := by
  decide +kernel
theorem c365tlr_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1693830175665) c365tlrl c365tlrr (by decide +kernel) c365tlrl_closed c365tlrr_closed
theorem c365tl_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1702227549668) c365tll c365tlr (by decide +kernel) c365tll_closed c365tlr_closed
theorem c365trll_closed : every (GhostNGram.checkLocal c365M c365S 2) c365trll.values = true := by
  decide +kernel
theorem c365trlr_closed : every (GhostNGram.checkLocal c365M c365S 2) c365trlr.values = true := by
  decide +kernel
theorem c365trl_closed : every (GhostNGram.checkLocal c365M c365S 2) c365trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1693830174278) c365trll c365trlr (by decide +kernel) c365trll_closed c365trlr_closed
theorem c365trrl_closed : every (GhostNGram.checkLocal c365M c365S 2) c365trrl.values = true := by
  decide +kernel
theorem c365trrr_closed : every (GhostNGram.checkLocal c365M c365S 2) c365trrr.values = true := by
  decide +kernel
theorem c365trr_closed : every (GhostNGram.checkLocal c365M c365S 2) c365trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1749509936750) c365trrl c365trrr (by decide +kernel) c365trrl_closed c365trrr_closed
theorem c365tr_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1427630175574) c365trl c365trr (by decide +kernel) c365trl_closed c365trr_closed
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 2) c365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1693902657501) c365tl c365tr (by decide +kernel) c365tl_closed c365tr_closed
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 714717557
noncomputable def c366t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3fdc008c0e3ff00f100c0c3033f00fd
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c366t⟩
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  decide +kernel
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 714717577
noncomputable def c367t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf383f30038c0e03380fd0008cfc00c0c3003c7002
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c367t⟩
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 1) c367t.values = true := by
  decide +kernel
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 8458717217
noncomputable def c368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cf0e0fcf3c2cc0b0c23038ffd03f4cfd3cc003030c033003c7002
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c368t⟩
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  decide +kernel
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 11018717217
noncomputable def c369t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cf0e0fcf3c2cc0b0c2303b00233f4ffd03c403030c0f3003f4302
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c369t⟩
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  decide +kernel
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 21258717217
noncomputable def c370tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3281000b57eeaa15c855fbaa8572f57eeaa15c80012aa80000000060000055fb180000a001aaa15cb8012aa8
noncomputable def c370tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20acbf757b5bab20955ed4004bf757b52ab2fdd5ed4aac82557b500000355a540003f7569500120355ed60ac82557b5
noncomputable def c370tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66466433) c370tlll c370tllr
noncomputable def c370tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2eae02556ddbab8fdd6f04aae02556dd82b80955b74aae3f75bc12ab80956f060ae0255bc1bab80956f060ae3f75bc1
noncomputable def c370tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x82b803560fb905000091a2ab803560f8002800050e82b8fdd5b76eae3f756dd01540000c08002d5fb50e
noncomputable def c370tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733969077981) c370tlrl c370tlrr
noncomputable def c370tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3207467587509) c370tll c370tlr
noncomputable def c370trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15c80006556bab8fdd60fb905000094ae5d40002528aae3f7583e2ab809560fa0ae025583ebab809560fa0ae3f7583e
noncomputable def c370trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x39754aafe6ee5d46abf9b80554aafe6ee4152abf9b80551aafe6e572e00495595c855fb556572f57ed55b9051aafe6e
noncomputable def c370trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1496796177750) c370trll c370trlr
noncomputable def c370trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x39754aafde70001babf69c0554aafde7e4152abf79c0006ead483e415babf9bb9756eafe6e00006ab520c0001aafda7
noncomputable def c370trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe5d5bab73cc0556eadcf3e415bab73cf9054aadcf3e415babf79f9756eafde701552ab73cf9754aadcf3
noncomputable def c370trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22933077479) c370trrl c370trrr
noncomputable def c370tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22933077614) c370trl c370trr
noncomputable def c370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3207804573758) c370tl c370tr
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2afdbf7504aa03540096eaf955e6abc0030000), (unpackWindows 10 3 5 0x2eae415c2ab8ae5d5c872eae41402a80028000), c370t⟩
theorem c370tlll_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tlll.values = true := by
  decide +kernel
theorem c370tllr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tllr.values = true := by
  decide +kernel
theorem c370tll_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66466433) c370tlll c370tllr (by decide +kernel) c370tlll_closed c370tllr_closed
theorem c370tlrl_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tlrl.values = true := by
  decide +kernel
theorem c370tlrr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tlrr.values = true := by
  decide +kernel
theorem c370tlr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733969077981) c370tlrl c370tlrr (by decide +kernel) c370tlrl_closed c370tlrr_closed
theorem c370tl_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3207467587509) c370tll c370tlr (by decide +kernel) c370tll_closed c370tlr_closed
theorem c370trll_closed : every (GhostNGram.checkLocal c370M c370S 2) c370trll.values = true := by
  decide +kernel
theorem c370trlr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370trlr.values = true := by
  decide +kernel
theorem c370trl_closed : every (GhostNGram.checkLocal c370M c370S 2) c370trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1496796177750) c370trll c370trlr (by decide +kernel) c370trll_closed c370trlr_closed
theorem c370trrl_closed : every (GhostNGram.checkLocal c370M c370S 2) c370trrl.values = true := by
  decide +kernel
theorem c370trrr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370trrr.values = true := by
  decide +kernel
theorem c370trr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22933077479) c370trrl c370trrr (by decide +kernel) c370trrl_closed c370trrr_closed
theorem c370tr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22933077614) c370trl c370trr (by decide +kernel) c370trl_closed c370trr_closed
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 2) c370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3207804573758) c370tl c370tr (by decide +kernel) c370tl_closed c370tr_closed
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 23818717217
noncomputable def c371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff40fd33f4f3000c0c300cc00f1
noncomputable def c371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf0e0fcf3c2cc0b0c20f08c0e
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c371t⟩
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tl.values = true := by
  decide +kernel
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tr.values = true := by
  decide +kernel
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 1) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 8522717217
noncomputable def c372tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3f430fd033f43cf10c3c40cf1003f4ff3033cc03f303c0c00030300c0303003cc000f1
noncomputable def c372tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf0f33803f33fc38cf0e0fc3830ce0c03bc3c23003b03c23000bc00230f08f00e
noncomputable def c372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196610) c372tl c372tr
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0x3c3300), c372t⟩
theorem c372tl_closed : every (GhostNGram.checkLocal c372M c372S 2) c372tl.values = true := by
  decide +kernel
theorem c372tr_closed : every (GhostNGram.checkLocal c372M c372S 2) c372tr.values = true := by
  decide +kernel
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 2) c372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196610) c372tl c372tr (by decide +kernel) c372tl_closed c372tr_closed
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 11082717217
noncomputable def c373tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c002c0008c002003f400f10c3c430fd0f0c00c30330c03030000c0c0303c0c0fc30
noncomputable def c373tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf0c33803f30f038f00e33038fc0e30038cf02f3c080f023300bcc02c3c08300e
noncomputable def c373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199682) c373tl c373tr
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 4 3 2 0x3c3300), c373t⟩
theorem c373tl_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tl.values = true := by
  decide +kernel
theorem c373tr_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tr.values = true := by
  decide +kernel
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 2) c373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199682) c373tl c373tr (by decide +kernel) c373tl_closed c373tr_closed
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 21322717217
noncomputable def c374tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x56ab36e66a009acdb99a855eb36e66a15774db99a8000b36e66a00974db99a8569d36e66a157a80109a8569c00426a009a80109a8025c00426a00000000180000136e460000280069a855dc00426a15aa80109a8
noncomputable def c374tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xaad3733ab972aedcceae6aabb733ab90012dcceae5cad0213ab9aab4084eae4aabb733ab9aaae084eae4aab8213ab972ae084eae400037336950000dc8ca0400000d36950012084eae4aad0213ab9
noncomputable def c374tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c374tlll c374tllr
noncomputable def c374tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2aad37336d52ab4dccdb55cad37336d572aedccdb54004b7336d52aaedccdb56aabb7336d572b4084db56aab82136d52ab4084db54aab82136d5aab4dcceae400482136d572ae084db56aad02136d5
noncomputable def c374tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xaad373373672aedccdcdaaabb7337360012dccdcd9cad0213736aab4084dcd8aabb733736aaae084dcd8aab821373672ae084dcd92e5000081a000a0001438002cdb950e0012034dcd8aad0213736
noncomputable def c374tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014530) c374tlrl c374tlrr
noncomputable def c374tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1970642565817) c374tll c374tlr
noncomputable def c374trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x26b36e55395774db954e569d36e55395aa801054e026a004153957a801054e025d36e5539577001054ed5540002108097000654e4d54000210aaad3733736bb94000210b4e50000842bd5400021095a7001054e
noncomputable def c374trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3555666dd664d5599b759af55666dd66bb9599b7598055666dd664b9599b759b4e5666dd66bd5509b759b4e5426dd664d5509b75992e5426dd6656ab36e5538055426dd66bb9509b759b555426dd66
noncomputable def c374trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1476073854286) c374trll c374trlr
noncomputable def c374trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1355666dcdfbb9599b737f4e5666dcdf015599b737ef55426dcdfd55509b737d2e5666dcdfd39509b737d2e5426dcdfbb9509b737c000666dca7000199b520c000426dca7015509b737d355426dcdf
noncomputable def c374trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3555666dbeb4d5599b6faef55666dbebbb9599b6fac055666dbeb4b9599b6faf4e5666dbebbd5509b6faf4e5426dbeb4d5509b6fad2e5426dbebd55599b737c055426dbebbb9509b6faf555426dbeb
noncomputable def c374trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3252739824863) c374trrl c374trrr
noncomputable def c374tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27710595) c374trl c374trr
noncomputable def c374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1970642564918) c374tl c374tr
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4db96e66084c0698010ccdb09b40030000), (unpackWindows 22 3 5 0x2aad395a2ab5555dcab955756aaabd409aab4e55dc04bb5555eaa4d55a72aee525ca015400240028000), c374t⟩
theorem c374tlll_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tlll.values = true := by
  decide +kernel
theorem c374tllr_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tllr.values = true := by
  decide +kernel
theorem c374tll_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c374tlll c374tllr (by decide +kernel) c374tlll_closed c374tllr_closed
theorem c374tlrl_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tlrl.values = true := by
  decide +kernel
theorem c374tlrr_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tlrr.values = true := by
  decide +kernel
theorem c374tlr_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014530) c374tlrl c374tlrr (by decide +kernel) c374tlrl_closed c374tlrr_closed
theorem c374tl_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1970642565817) c374tll c374tlr (by decide +kernel) c374tll_closed c374tlr_closed
theorem c374trll_closed : every (GhostNGram.checkLocal c374M c374S 2) c374trll.values = true := by
  decide +kernel
theorem c374trlr_closed : every (GhostNGram.checkLocal c374M c374S 2) c374trlr.values = true := by
  decide +kernel
theorem c374trl_closed : every (GhostNGram.checkLocal c374M c374S 2) c374trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1476073854286) c374trll c374trlr (by decide +kernel) c374trll_closed c374trlr_closed
theorem c374trrl_closed : every (GhostNGram.checkLocal c374M c374S 2) c374trrl.values = true := by
  decide +kernel
theorem c374trrr_closed : every (GhostNGram.checkLocal c374M c374S 2) c374trrr.values = true := by
  decide +kernel
theorem c374trr_closed : every (GhostNGram.checkLocal c374M c374S 2) c374trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3252739824863) c374trrl c374trrr (by decide +kernel) c374trrl_closed c374trrr_closed
theorem c374tr_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27710595) c374trl c374trr (by decide +kernel) c374trl_closed c374trr_closed
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 2) c374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1970642564918) c374tl c374tr (by decide +kernel) c374tl_closed c374tr_closed
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 23882717217
noncomputable def c375tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf133cc03f303fcc0f030000c0c0300c0c00f30
noncomputable def c375tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300083cfdc000830fd033c43cf1003f40cfd
noncomputable def c375tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c375tll c375tlr
noncomputable def c375trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30038cfc2f3f080fc2c0f08c3c2f0f0b0fc2
noncomputable def c375trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc3cce00fccff0e3c038cf0e0fc3830ce
noncomputable def c375tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c375trl c375trr
noncomputable def c375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245762) c375tl c375tr
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0x3c3300), c375t⟩
theorem c375tll_closed : every (GhostNGram.checkLocal c375M c375S 2) c375tll.values = true := by
  decide +kernel
theorem c375tlr_closed : every (GhostNGram.checkLocal c375M c375S 2) c375tlr.values = true := by
  decide +kernel
theorem c375tl_closed : every (GhostNGram.checkLocal c375M c375S 2) c375tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c375tll c375tlr (by decide +kernel) c375tll_closed c375tlr_closed
theorem c375trl_closed : every (GhostNGram.checkLocal c375M c375S 2) c375trl.values = true := by
  decide +kernel
theorem c375trr_closed : every (GhostNGram.checkLocal c375M c375S 2) c375trr.values = true := by
  decide +kernel
theorem c375tr_closed : every (GhostNGram.checkLocal c375M c375S 2) c375tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c375trl c375trr (by decide +kernel) c375trl_closed c375trr_closed
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 2) c375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245762) c375tl c375tr (by decide +kernel) c375tl_closed c375tr_closed
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 9866717217
noncomputable def c376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00833d03f40f100c0c303cc003d
noncomputable def c376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333cc0f3c3c0f3c308c0e3c383f3
noncomputable def c376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c376tl c376tr
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c376t⟩
theorem c376tl_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tl.values = true := by
  decide +kernel
theorem c376tr_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tr.values = true := by
  decide +kernel
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 1) c376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c376tl c376tr (by decide +kernel) c376tl_closed c376tr_closed
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 11146717217
noncomputable def c377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf3c383f330380c2c30830ec0080f103f433000c0c303cc3302
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c377t⟩
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  decide +kernel
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 16266717217
noncomputable def c378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcffc008c0e0fcfc3d00c0c3003c40fd
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c378t⟩
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  decide +kernel
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 17546717217
noncomputable def c379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xb00233f40fdc3f7cfd33c40f1c3c4c3000c3030f0c3cf1
noncomputable def c379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccfff3ff3ff3fcc3f3cfcccce303bc0ef33bff3
noncomputable def c379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c379tl c379tr
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c379t⟩
theorem c379tl_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tl.values = true := by
  decide +kernel
theorem c379tr_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tr.values = true := by
  decide +kernel
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 1) c379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c379tl c379tr (by decide +kernel) c379tl_closed c379tr_closed
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 23946717217
noncomputable def c380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcccff30380ce0f38002c0080f100c0c3003f400e
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c380t⟩
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 1) c380t.values = true := by
  decide +kernel
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 1034717217
noncomputable def c381tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2aac0213ab92ab0084eae5cac0213ab90000034da5400000032810000d48ca0400036f3695561d36de6a158a80109a8000b36de6a000280069a8000000006000004da9180561c00426a158acdb79a8
noncomputable def c381tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x15469b7098055426dc26000b36a54380550000302000a000143b0e5000081a72b0dbcdb56aac02136d52ab0dbcdb54aac02136d572b0dbceae6aac36f3ab972b0084db56aac36f36d5
noncomputable def c381tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733423286969) c381tll c381tlr
noncomputable def c381trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x15874db754e561c004153958a801054ec554000210aaac36f3736c3940002109587000654e2ab0dbcdcd9cac0213736aab0084dcdaaac00d37362ab0034dcd9cac00d37362ab0084dcd9cac36f3736
noncomputable def c381trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xc39579b6f8f1555e6dbe3c55509b6f8c055426dbe3c39509b6f8c0555e6dbe3000069b520f0e55e6dc5ec55579b717b0e5426dc5ec39469b717b1551a6dc5ec55509b71780005e6d483
noncomputable def c381tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1480368813390) c381trl c381trr
noncomputable def c381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22916029478) c381tl c381tr
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x136ddb79821301a60042f36c26d34db36a40030000), (unpackWindows 10 3 5 0x2aac39582ab0ac5558762aac39402a80028000), c381t⟩
theorem c381tll_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tll.values = true := by
  decide +kernel
theorem c381tlr_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tlr.values = true := by
  decide +kernel
theorem c381tl_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733423286969) c381tll c381tlr (by decide +kernel) c381tll_closed c381tlr_closed
theorem c381trl_closed : every (GhostNGram.checkLocal c381M c381S 2) c381trl.values = true := by
  decide +kernel
theorem c381trr_closed : every (GhostNGram.checkLocal c381M c381S 2) c381trr.values = true := by
  decide +kernel
theorem c381tr_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1480368813390) c381trl c381trr (by decide +kernel) c381trl_closed c381trr_closed
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 2) c381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22916029478) c381tl c381tr (by decide +kernel) c381tl_closed c381tr_closed
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 1098717217
noncomputable def c382tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4da9281000176a4a05d8a80109a8ae2a00426a00000003281761c00426a2b8700109a80000000060000280069a82e1c00426a0b8a80109a8
noncomputable def c382tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x30ec5db7ab9c57176deae70ec4db7ab9c57136deae405c5db7ab9c3b0084eae715c0213ab9000136dda540005db76950170084eae405c4db7ab9
noncomputable def c382tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 865941) c382tlll c382tllr
noncomputable def c382tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2800050ec394000206b0ec5db76d5c57176ddb540550000302c3b136ddb5715c4db76d5c3b0084db5715c02136d5017136ddb5405c5db76d5
noncomputable def c382tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x30ec4db7736c57136ddcdb0ec0213736c570084dcd805c4db7736c3b0034dcdb15c00d3736000b09b7098002b6edc260170034dcd805c0213736
noncomputable def c382tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 698801190) c382tlrl c382tlrr
noncomputable def c382tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24698238677) c382tll c382tlr
noncomputable def c382trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b87001054e2e2a004153ab87000654e2e1c0041539d87001054ec5540002108b87000654ec3b176ddcdb15c5db7736c3940002109d87000654e
noncomputable def c382trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b87426dc5e2e2b09b717ab8a9a6dc5e2e1d09b7179d87426dc5eae1c69b7178b8a9a6dc5eae2a0041538b871a6dc5e761c69b7179d8a9a6dc5e
noncomputable def c382trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2030043202894) c382trll c382trlr
noncomputable def c382trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2c26dbe32e1d09b6f8eb8ab6edc5e000069b520c00036ed483ae1cdbb7178b8ab6edc5eae2b09b7178b8736edc5e761cdbb7179d8ab6edc5e
noncomputable def c382trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d8ab6edbe3ae2adbb6f8dd8736edbe3ae1cdbb6f8cb8ab6edbe3ae2b09b6f8c002b6edbe3ae1d09b6f8cb8ac26dbe3762b09b6f8cb8736edbe3
noncomputable def c382trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2029173267427) c382trrl c382trrr
noncomputable def c382tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2030112791646) c382trl c382trr
noncomputable def c382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24794330934) c382tl c382tr
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2edbcdb70426034c00836ed84da69b40030000), (unpackWindows 11 3 5 0x18ae30ec00b8ae2aec54b8ad70e761c5c380028000), c382t⟩
theorem c382tlll_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tlll.values = true := by
  decide +kernel
theorem c382tllr_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tllr.values = true := by
  decide +kernel
theorem c382tll_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 865941) c382tlll c382tllr (by decide +kernel) c382tlll_closed c382tllr_closed
theorem c382tlrl_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tlrl.values = true := by
  decide +kernel
theorem c382tlrr_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tlrr.values = true := by
  decide +kernel
theorem c382tlr_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 698801190) c382tlrl c382tlrr (by decide +kernel) c382tlrl_closed c382tlrr_closed
theorem c382tl_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24698238677) c382tll c382tlr (by decide +kernel) c382tll_closed c382tlr_closed
theorem c382trll_closed : every (GhostNGram.checkLocal c382M c382S 2) c382trll.values = true := by
  decide +kernel
theorem c382trlr_closed : every (GhostNGram.checkLocal c382M c382S 2) c382trlr.values = true := by
  decide +kernel
theorem c382trl_closed : every (GhostNGram.checkLocal c382M c382S 2) c382trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2030043202894) c382trll c382trlr (by decide +kernel) c382trll_closed c382trlr_closed
theorem c382trrl_closed : every (GhostNGram.checkLocal c382M c382S 2) c382trrl.values = true := by
  decide +kernel
theorem c382trrr_closed : every (GhostNGram.checkLocal c382M c382S 2) c382trrr.values = true := by
  decide +kernel
theorem c382trr_closed : every (GhostNGram.checkLocal c382M c382S 2) c382trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2029173267427) c382trrl c382trrr (by decide +kernel) c382trrl_closed c382trrr_closed
theorem c382tr_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2030112791646) c382trl c382trr (by decide +kernel) c382trl_closed c382trr_closed
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 2) c382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24794330934) c382tl c382tr (by decide +kernel) c382tl_closed c382tr_closed
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 1162717217
noncomputable def c383t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c383f3cf0b0c20f08c0ec0080f103f433000c0c303cc3302
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c383t⟩
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  decide +kernel
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 1226717217
noncomputable def c384t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f3c008c0e03c403030c00fd
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c384t⟩
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 1) c384t.values = true := by
  decide +kernel
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 11914757217
noncomputable def c385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00c00ff008c0e000cc0d0334c3100c0c3003c7002
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c385t⟩
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  decide +kernel
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 24714757217
noncomputable def c386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00bc023034f0d0334c313cc433000c0c303cc00f1
noncomputable def c386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cff303030f0c33038f0efc0b0c2f30b003
noncomputable def c386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c386tl c386tr
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c386t⟩
theorem c386tl_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tl.values = true := by
  decide +kernel
theorem c386tr_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tr.values = true := by
  decide +kernel
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c386tl c386tr (by decide +kernel) c386tl_closed c386tr_closed
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 8266757217
noncomputable def c387t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0ec00cc03303700200c0c3103c7c02
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c387t⟩
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  decide +kernel
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 21066757217
noncomputable def c388tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000200fc4c00d0c0343031000c000f0300c400f1
noncomputable def c388tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc000cc0030c00c300ecc008f0023003830ce
noncomputable def c388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c388tl c388tr
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c388t⟩
theorem c388tl_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tl.values = true := by
  decide +kernel
theorem c388tr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tr.values = true := by
  decide +kernel
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 2) c388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c388tl c388tr (by decide +kernel) c388tl_closed c388tr_closed
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 21194757217
noncomputable def c389tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xd3fc7ff10fc40f1c3c73f130c4031c0c40f000c0c30c3c3c31
noncomputable def c389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f00cf033333b00e303bcce3008002c0080cd3037c0dc337c02
noncomputable def c389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c389tl c389tr
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c389t⟩
theorem c389tl_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tl.values = true := by
  decide +kernel
theorem c389tr_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tr.values = true := by
  decide +kernel
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 1) c389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c389tl c389tr (by decide +kernel) c389tl_closed c389tr_closed
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 12554757217
noncomputable def c390tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x16e0abee86e8b82afba100000abd85400000032810000a88ca040028006ba1ba300055ec117400157b0bdd00055ec000280157b00000000060000055511802dd00055ec005402b57b0
noncomputable def c390tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xba30001af84b7402afbe145d0001af8405402b265d2dd0001af86f740006be1bdd00049974b74001265d45d00049974002d6afba145ee0abee86f7b82afba1000a0049976e8c001265d
noncomputable def c390tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789068839841) c390tll c390tlr
noncomputable def c390trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2dee00550f917b801543e2a3000574aae8b800091a462e000246ae8b801543e000b554503918c0000302000a00010380540000302bdd00abef8405402babe1ba300000c0805b800091a
noncomputable def c390trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x11860000acb2a180056b2c0560000acb00000aaa2cc006001553fba180002b2ee8c0000c562dd000571591740000c56016e0ad50f805402aac46bdd00003158a8b801596a
noncomputable def c390tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3262967272510) c390trl c390trr
noncomputable def c390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1199372434401) c390tl c390tr
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x2b5002b55441550000), (unpackWindows 12 3 5 0xba317bdd17b96f7ba2e02def7422e82dd002a00028000), c390t⟩
theorem c390tll_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tll.values = true := by
  decide +kernel
theorem c390tlr_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tlr.values = true := by
  decide +kernel
theorem c390tl_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789068839841) c390tll c390tlr (by decide +kernel) c390tll_closed c390tlr_closed
theorem c390trl_closed : every (GhostNGram.checkLocal c390M c390S 2) c390trl.values = true := by
  decide +kernel
theorem c390trr_closed : every (GhostNGram.checkLocal c390M c390S 2) c390trr.values = true := by
  decide +kernel
theorem c390tr_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3262967272510) c390trl c390trr (by decide +kernel) c390trl_closed c390trr_closed
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 2) c390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1199372434401) c390tl c390tr (by decide +kernel) c390tl_closed c390tr_closed
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 25354757217
noncomputable def c391tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa001ae8400000032810000b88ca0400002af615bdd00055ec317400157b0000000006000005571180000a0055ec118d00157b0
noncomputable def c391tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a300abefa6f740006be1c5d0001af8518d0006be1bdd00049977174001265dc5ee0abee8518b82afba1000a004997518d001265d
noncomputable def c391tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3262970002337) c391tll c391tlr
noncomputable def c391trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc5ee00550fb1ab800091a2a3000574baf7b801543e000b55c503805b800091aba300000c0b1ac0000302000a000103ae8b800091a
noncomputable def c391trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x31a60000acb001800556fc0560000acbba180002b2d18d0000c5601500aaf11af740000c56c5d0000315800002ab8b3
noncomputable def c391tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1205677937726) c391trl c391trr
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22548579074) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x2b55c41558000), (unpackWindows 10 3 5 0x118d1518462f8bdef7be2e8bdd002a00028000), c391t⟩
theorem c391tll_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tll.values = true := by
  decide +kernel
theorem c391tlr_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tlr.values = true := by
  decide +kernel
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3262970002337) c391tll c391tlr (by decide +kernel) c391tll_closed c391tlr_closed
theorem c391trl_closed : every (GhostNGram.checkLocal c391M c391S 2) c391trl.values = true := by
  decide +kernel
theorem c391trr_closed : every (GhostNGram.checkLocal c391M c391S 2) c391trr.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1205677937726) c391trl c391trr (by decide +kernel) c391trl_closed c391trr_closed
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 2) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22548579074) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 8906757217
noncomputable def c392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0b0c2c00bc02cc080f13034c3100c03303cc4f0d
noncomputable def c392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff30f3f0f333cf3f33c3b033cf0bfc2303b333
noncomputable def c392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c392tl c392tr
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c392t⟩
theorem c392tl_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tl.values = true := by
  decide +kernel
theorem c392tr_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tr.values = true := by
  decide +kernel
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c392tl c392tr (by decide +kernel) c392tl_closed c392tr_closed
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 21706757217
noncomputable def c393tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x318c00105550001768ca040028006aa1000a00415540000003281000000006000004ded18000017bb46000003da3281
noncomputable def c393tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2cded40ec6300000c0b58c0000302000a00010391ac0006ae146b0004155718c0006ae1d630001ab840540000302
noncomputable def c393tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3679713297749) c393tlll c393tllr
noncomputable def c393tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa8d0013c3e01517bdf4db18c0013c3ed630004f0f8054026fd36016a000206b18a800081ad62a00020680543ef7d36
noncomputable def c393tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a3537df17b58c4df7c5e46b137df1791ac026fc5e46b0000313b18c026fc5ed63009bf17b18c4df7c5e
noncomputable def c393tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3404835327054) c393tlrl c393tlrr
noncomputable def c393tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 770626574) c393tll c393tlr
noncomputable def c393trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5ef769746b17bdf178a8d5ef7c5e000009bda5f18c5ef7c5ed630fbdf1791ac3ef7c5e2a34fbdf17b58c5ef7c5e
noncomputable def c393trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd614000270c05500009c3c614000270f58c00137ab000b7bdee8c00280137abc630004dead1ac00137ab
noncomputable def c393trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 737115043) c393trll c393trlr
noncomputable def c393trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x358c3ef7be346b137def8ca8d4df7be3c630fbdef8f18c4df7be3d63009bef8d1ac026fbe32a3409bef8f58c4df7be3
noncomputable def c393trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1517bdefac0544df7beb0150fbdefad1ac5ef7be32a34fbdef8f18c5ef7be3d6317bdef8ca8d5ef7be3
noncomputable def c393trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1214468029411) c393trrl c393trrr
noncomputable def c393tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3404837878755) c393trl c393trr
noncomputable def c393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3404901350494) c393tl c393tr
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbdeefbde6fb801304df7bb66f68000), (unpackWindows 7 3 5 0x54691ac6b18c63002a00028000), c393t⟩
theorem c393tlll_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tlll.values = true := by
  decide +kernel
theorem c393tllr_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tllr.values = true := by
  decide +kernel
theorem c393tll_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3679713297749) c393tlll c393tllr (by decide +kernel) c393tlll_closed c393tllr_closed
theorem c393tlrl_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tlrl.values = true := by
  decide +kernel
theorem c393tlrr_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tlrr.values = true := by
  decide +kernel
theorem c393tlr_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3404835327054) c393tlrl c393tlrr (by decide +kernel) c393tlrl_closed c393tlrr_closed
theorem c393tl_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 770626574) c393tll c393tlr (by decide +kernel) c393tll_closed c393tlr_closed
theorem c393trll_closed : every (GhostNGram.checkLocal c393M c393S 2) c393trll.values = true := by
  decide +kernel
theorem c393trlr_closed : every (GhostNGram.checkLocal c393M c393S 2) c393trlr.values = true := by
  decide +kernel
theorem c393trl_closed : every (GhostNGram.checkLocal c393M c393S 2) c393trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 737115043) c393trll c393trlr (by decide +kernel) c393trll_closed c393trlr_closed
theorem c393trrl_closed : every (GhostNGram.checkLocal c393M c393S 2) c393trrl.values = true := by
  decide +kernel
theorem c393trrr_closed : every (GhostNGram.checkLocal c393M c393S 2) c393trrr.values = true := by
  decide +kernel
theorem c393trr_closed : every (GhostNGram.checkLocal c393M c393S 2) c393trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1214468029411) c393trrl c393trrr (by decide +kernel) c393trrl_closed c393trrr_closed
theorem c393tr_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3404837878755) c393trl c393trr (by decide +kernel) c393trl_closed c393trr_closed
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 2) c393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3404901350494) c393tl c393tr (by decide +kernel) c393tl_closed c393tr_closed
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 74773297
noncomputable def c394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c00bc0230380f100c000c30c4c0d
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c394t⟩
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  decide +kernel
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 266773297
noncomputable def c395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c00bc0230380f100c000c30c4c0d
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c395t⟩
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  decide +kernel
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 586773297
noncomputable def c396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c00bc0230380f100c000c30c4c0d
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c396t⟩
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  decide +kernel
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 714773297
noncomputable def c397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0d03340f130c4f313034cf03fc033000c0c303cc000c
noncomputable def c397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc333ff08c0e3c3b0c2f30b302c00bc02fc0b3c2
noncomputable def c397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c397tl c397tr
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c397t⟩
theorem c397tl_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tl.values = true := by
  decide +kernel
theorem c397tr_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tr.values = true := by
  decide +kernel
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c397tl c397tr (by decide +kernel) c397tl_closed c397tr_closed
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 906773297
noncomputable def c398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f130c7c3103c4c0c00c000cc033c0c
noncomputable def c398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf03330ccc0ef037002f008033
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c398t⟩
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tl.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tr.values = true := by
  decide +kernel
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 1226773297
noncomputable def c399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fcfc02303803303c4c0d00c000c30c7002
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c399t⟩
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  decide +kernel
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 74773397
noncomputable def c400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c00bc0230380f100c000c30c4c0d
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c400t⟩
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 1) c400t.values = true := by
  decide +kernel
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 138773397
noncomputable def c401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038003c008c02f0080f1003403100c000c30c4c0d
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c401t⟩
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  decide +kernel
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 202773397
noncomputable def c402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e000cc02000b002f0080f1003403100c000c30c4c0d
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c402t⟩
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  decide +kernel
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 266773397
noncomputable def c403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c00bc0230380f100c000c30c4c0d
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c403t⟩
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  decide +kernel
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 394773397
noncomputable def c404t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c00bc0230380f100c000c30c4c0d
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c404t⟩
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 1) c404t.values = true := by
  decide +kernel
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 458773397
noncomputable def c405t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038003c008c02f0080f1003403100c000c30c4c0d
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c405t⟩
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 1) c405t.values = true := by
  decide +kernel
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 522773397
noncomputable def c406t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e000cc02000b002f0080f1003403100c000c30c4c0d
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c406t⟩
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  decide +kernel
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 586773397
noncomputable def c407t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c00bc0230380f100c000c30c4c0d
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c407t⟩
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 1) c407t.values = true := by
  decide +kernel
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 714773397
noncomputable def c408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c34f3103c4c0d3cc000c00c0c300cc0c31
noncomputable def c408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f308c0e3c3bf02c00bc02cc0b0c2
noncomputable def c408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c408tl c408tr
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c408t⟩
theorem c408tl_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tl.values = true := by
  decide +kernel
theorem c408tr_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tr.values = true := by
  decide +kernel
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c408tl c408tr (by decide +kernel) c408tl_closed c408tr_closed
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 778773397
noncomputable def c409t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c00bc0230380f100c000c30c4c0d
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c409t⟩
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  decide +kernel
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 842773397
noncomputable def c410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e00cf002300bc0203c400d00c000c30c4c0d
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c410t⟩
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  decide +kernel
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 906773397
noncomputable def c411t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0cff0330c03800330c0cc300d300083031000c0000c003c4f002
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c411t⟩
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 2) c411t.values = true := by
  decide +kernel
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 1034773397
noncomputable def c412tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c4c0310c0c4cc31003c0000c000c0303000cc00c0c
noncomputable def c412tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcd330343c0d0cc34c00d003c40cf100fc4300d
noncomputable def c412tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c412tll c412tlr
noncomputable def c412trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc08fc02c0c08c302c3008cc023000b30023c00b3c02
noncomputable def c412trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f038330e0c338300e30308f0c230038cc0e
noncomputable def c412tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62210) c412trl c412trr
noncomputable def c412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196610) c412tl c412tr
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c412t⟩
theorem c412tll_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tll.values = true := by
  decide +kernel
theorem c412tlr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tlr.values = true := by
  decide +kernel
theorem c412tl_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c412tll c412tlr (by decide +kernel) c412tll_closed c412tlr_closed
theorem c412trl_closed : every (GhostNGram.checkLocal c412M c412S 2) c412trl.values = true := by
  decide +kernel
theorem c412trr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412trr.values = true := by
  decide +kernel
theorem c412tr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62210) c412trl c412trr (by decide +kernel) c412trl_closed c412trr_closed
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 2) c412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196610) c412tl c412tr (by decide +kernel) c412tl_closed c412tr_closed
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 1098773397
noncomputable def c413t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c00bc0230380f100c000c30c4c0d
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c413t⟩
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  decide +kernel
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 1162773397
noncomputable def c414tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc008c0d0c34f0d0cc4f3100c000c30c40f1
noncomputable def c414tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f308c0e3c3b0c2cc0bf020308cc2
noncomputable def c414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c414tl c414tr
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c414t⟩
theorem c414tl_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tl.values = true := by
  decide +kernel
theorem c414tr_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tr.values = true := by
  decide +kernel
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 1) c414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c414tl c414tr (by decide +kernel) c414tl_closed c414tr_closed
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 1226773397
noncomputable def c415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fcfc02303803303c4c0d00c000c30c7002
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c415t⟩
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 1) c415t.values = true := by
  decide +kernel
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 74773497
noncomputable def c416tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf130c7c3103c4c3c00c303000f3c3c
noncomputable def c416tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fc0e300fc023037c0dc008c0e
noncomputable def c416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c416tl c416tr
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c416t⟩
theorem c416tl_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tl.values = true := by
  decide +kernel
theorem c416tr_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tr.values = true := by
  decide +kernel
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 1) c416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c416tl c416tr (by decide +kernel) c416tl_closed c416tr_closed
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 266773497
noncomputable def c417t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003300cc0ec00bc02000c0f1c3c703c00c003c30c4c0d
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c417t⟩
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 1) c417t.values = true := by
  decide +kernel
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 714773497
noncomputable def c418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3103c4f3cfcf0c3130f3c3c00c3c3000f033c
noncomputable def c418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccc33f0cccf3c00bc02f034ccdf334c0e
noncomputable def c418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c418tl c418tr
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c418t⟩
theorem c418tl_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tl.values = true := by
  decide +kernel
theorem c418tr_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tr.values = true := by
  decide +kernel
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 1) c418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c418tl c418tr (by decide +kernel) c418tl_closed c418tr_closed
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 906773497
noncomputable def c419t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc33f00bc0dc008c0e03c4c31f0c4c3c00c003cf0f0c0d
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c419t⟩
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 1) c419t.values = true := by
  decide +kernel
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 74773597
noncomputable def c420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3c00bc0230380f100c003c30c4c0d
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c420t⟩
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 1) c420t.values = true := by
  decide +kernel
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 138773597
noncomputable def c421t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f002f008c0e03c400d00c003c30c4c0d
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c421t⟩
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 1) c421t.values = true := by
  decide +kernel
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 202773597
noncomputable def c422t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30380c3f00b002300800e30340f1003403100c003c30c4002
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c422t⟩
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 1) c422t.values = true := by
  decide +kernel
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 394773597
noncomputable def c423tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c340f13034c3100c033000f0f31
noncomputable def c423tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0e3c3b0c2f00b302fc0bcc2
noncomputable def c423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c423tl c423tr
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c423t⟩
theorem c423tl_closed : every (GhostNGram.checkLocal c423M c423S 1) c423tl.values = true := by
  decide +kernel
theorem c423tr_closed : every (GhostNGram.checkLocal c423M c423S 1) c423tr.values = true := by
  decide +kernel
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 1) c423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c423tl c423tr (by decide +kernel) c423tl_closed c423tr_closed
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 458773597
noncomputable def c424tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d03c4c0d0c3433100c003c30c4f31
noncomputable def c424tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f308c0e3c3b0c2f00b302fc08cc2
noncomputable def c424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c424tl c424tr
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c424t⟩
theorem c424tl_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tl.values = true := by
  decide +kernel
theorem c424tr_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tr.values = true := by
  decide +kernel
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c424tl c424tr (by decide +kernel) c424tl_closed c424tr_closed
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 522773597
noncomputable def c425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00800d3034f0d30c4f3100c003c00c40f1
noncomputable def c425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcc23038f0e3c0bf02f008302cc0b0c2
noncomputable def c425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c425tl c425tr
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c425t⟩
theorem c425tl_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tl.values = true := by
  decide +kernel
theorem c425tr_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tr.values = true := by
  decide +kernel
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c425tl c425tr (by decide +kernel) c425tl_closed c425tr_closed
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 586773597
noncomputable def c426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c023034f0dc008f3100c003c30c40f1
noncomputable def c426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c0030c0cc0efc0b0c2f308f0e
noncomputable def c426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c426tl c426tr
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c426t⟩
theorem c426tl_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tl.values = true := by
  decide +kernel
theorem c426tr_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tr.values = true := by
  decide +kernel
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c426tl c426tr (by decide +kernel) c426tl_closed c426tr_closed
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 778773597
noncomputable def c427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c00bc0230380f100c003c30c4c0d
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c427t⟩
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 1) c427t.values = true := by
  decide +kernel
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 842773597
noncomputable def c428t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c00bc0230380f100c003c30c4c0d
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c428t⟩
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  decide +kernel
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c429M : Machine 4 := unpackMachine4 1098773597
noncomputable def c429tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc43031330c43c31000f00c3c000c0303000cc0c031
noncomputable def c429tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300020f034330d00334300d033c403f130034cc0d
noncomputable def c429tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c429tll c429tlr
noncomputable def c429trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333023f00b030230c08cc02cc008f002c300b3c02
noncomputable def c429trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf30f038330e0c338300e30308f0c230038cc0e
noncomputable def c429tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62210) c429trl c429trr
noncomputable def c429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c429tl c429tr
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c429t⟩
theorem c429tll_closed : every (GhostNGram.checkLocal c429M c429S 2) c429tll.values = true := by
  decide +kernel
theorem c429tlr_closed : every (GhostNGram.checkLocal c429M c429S 2) c429tlr.values = true := by
  decide +kernel
theorem c429tl_closed : every (GhostNGram.checkLocal c429M c429S 2) c429tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c429tll c429tlr (by decide +kernel) c429tll_closed c429tlr_closed
theorem c429trl_closed : every (GhostNGram.checkLocal c429M c429S 2) c429trl.values = true := by
  decide +kernel
theorem c429trr_closed : every (GhostNGram.checkLocal c429M c429S 2) c429trr.values = true := by
  decide +kernel
theorem c429tr_closed : every (GhostNGram.checkLocal c429M c429S 2) c429tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62210) c429trl c429trr (by decide +kernel) c429trl_closed c429trr_closed
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 2) c429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c429tl c429tr (by decide +kernel) c429tl_closed c429tr_closed
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 1162773597
noncomputable def c430tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3002f008c0d0c34f0d0cc4f3100c003c30c40f1
noncomputable def c430tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0e03ccfc2ff08c0ef3083c2fc0b0c2330b3c2
noncomputable def c430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c430tl c430tr
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c430t⟩
theorem c430tl_closed : every (GhostNGram.checkLocal c430M c430S 1) c430tl.values = true := by
  decide +kernel
theorem c430tr_closed : every (GhostNGram.checkLocal c430M c430S 1) c430tr.values = true := by
  decide +kernel
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 1) c430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c430tl c430tr (by decide +kernel) c430tl_closed c430tr_closed
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 1226773597
noncomputable def c431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc0230380f303c4c0d00c003c30c7002
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c431t⟩
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  decide +kernel
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 1290797217
noncomputable def c432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc023038c0d00c0c3103c7002
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c432t⟩
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  decide +kernel
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 2954797217
noncomputable def c433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00f300bc02303800d3034c3100c003103c7002
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c433t⟩
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  decide +kernel
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 4234797217
noncomputable def c434t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003fc02c008c02303800d3034c3100c003103c4002
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c434t⟩
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  decide +kernel
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 5514797217
noncomputable def c435t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff008c0e000cc0d00c0c3103c7002
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c435t⟩
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  decide +kernel
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 5834797217
noncomputable def c436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf00cc333f0083cdc008c0e3034c3103c4cf000c0c303fc00cd
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c436t⟩
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  decide +kernel
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 7690797217
noncomputable def c437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc023038c0d00c0c3103c7002
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c437t⟩
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  decide +kernel
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 9354797217
noncomputable def c438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00f300bc02303800d3034c3100c003103c7002
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c438t⟩
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  decide +kernel
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 10634797217
noncomputable def c439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003fc02c008c02303800d3034c3100c003103c4002
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c439t⟩
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  decide +kernel
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 11914797217
noncomputable def c440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff008c0e000cc0d00c0c3103c7002
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c440t⟩
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  decide +kernel
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 14346797217
noncomputable def c441t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c03ff008c0e0c0cc0d0334c3100c0c3003c7002
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c441t⟩
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  decide +kernel
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 14474797217
noncomputable def c442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd03c4c0d3c34c3100c0c303cc0f31
noncomputable def c442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3038f0e0c0f0c2f00b302fc0bcc2
noncomputable def c442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c442tl c442tr
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c442t⟩
theorem c442tl_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tl.values = true := by
  decide +kernel
theorem c442tr_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tr.values = true := by
  decide +kernel
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 1) c442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c442tl c442tr (by decide +kernel) c442tl_closed c442tr_closed
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 15306797217
noncomputable def c443tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3002f008c0d3c340cd30c4f3100c0c303cc00f1
noncomputable def c443tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f300fcf0e0ccc0f3cf0bfc2fc0b0c2f308c0e
noncomputable def c443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c443tl c443tr
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c443t⟩
theorem c443tl_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tl.values = true := by
  decide +kernel
theorem c443tr_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tr.values = true := by
  decide +kernel
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 1) c443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c443tl c443tr (by decide +kernel) c443tl_closed c443tr_closed
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 15370797217
noncomputable def c444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc023038c0d00c0c3103c7002
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c444t⟩
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  decide +kernel
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 17034797217
noncomputable def c445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300fcc02f008c0e0034c0d00c0c3103c7002
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c445t⟩
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 1) c445t.values = true := by
  decide +kernel
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 20618797217
noncomputable def c446tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03403f1300343031000c000f0300c400f1
noncomputable def c446tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc30ce0c00cc00e3000b30023c008300e
noncomputable def c446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196610) c446tl c446tr
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c446t⟩
theorem c446tl_closed : every (GhostNGram.checkLocal c446M c446S 2) c446tl.values = true := by
  decide +kernel
theorem c446tr_closed : every (GhostNGram.checkLocal c446M c446S 2) c446tr.values = true := by
  decide +kernel
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 2) c446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196610) c446tl c446tr (by decide +kernel) c446tl_closed c446tr_closed
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 20682797217
noncomputable def c447tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03403f1300343031000c000f0300c400f1
noncomputable def c447tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc30ce0c00cc00e3000b30023c008300e
noncomputable def c447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196610) c447tl c447tr
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c447t⟩
theorem c447tl_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tl.values = true := by
  decide +kernel
theorem c447tr_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tr.values = true := by
  decide +kernel
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 2) c447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196610) c447tl c447tr (by decide +kernel) c447tl_closed c447tr_closed
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 20746797217
noncomputable def c448tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb463d43805c8000a1a01540a433c40550000302000a00014380028006ca9000a0051994000000328100000000600000518f1800000c78ca040550294665
noncomputable def c448tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x352b0000b532ea40052d4c000028c797000b4a334ac05d0294933b210000100ed64000040301540a338f8aac8014a424210000100e56b0000403
noncomputable def c448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733902620722) c448tl c448tr
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x2940029463c1460000), (unpackWindows 10 3 5 0x5d4ad6d4ac5d480555ac8b21084200028000), c448t⟩
theorem c448tl_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tl.values = true := by
  decide +kernel
theorem c448tr_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tr.values = true := by
  decide +kernel
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 2) c448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733902620722) c448tl c448tr (by decide +kernel) c448tl_closed c448tr_closed
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 20938797217
noncomputable def c449tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03403f100034c00d300c43031000c000f0000c400f1
noncomputable def c449tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc30ce0000c30033c008c00e300083002cc008300e
noncomputable def c449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196610) c449tl c449tr
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c449t⟩
theorem c449tl_closed : every (GhostNGram.checkLocal c449M c449S 2) c449tl.values = true := by
  decide +kernel
theorem c449tr_closed : every (GhostNGram.checkLocal c449M c449S 2) c449tr.values = true := by
  decide +kernel
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 2) c449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196610) c449tl c449tr (by decide +kernel) c449tl_closed c449tr_closed
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 21002797217
noncomputable def c450tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300d0000803f100034c00d300c43031000c000f0000c400f1
noncomputable def c450tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3003000fc300e0c33800033c008000e300083002cc008c00e
noncomputable def c450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196610) c450tl c450tr
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c450t⟩
theorem c450tl_closed : every (GhostNGram.checkLocal c450M c450S 2) c450tl.values = true := by
  decide +kernel
theorem c450tr_closed : every (GhostNGram.checkLocal c450M c450S 2) c450tr.values = true := by
  decide +kernel
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 2) c450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196610) c450tl c450tr (by decide +kernel) c450tl_closed c450tr_closed
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 21066797217
noncomputable def c451tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03403f1300343031000c000f0300c400f1
noncomputable def c451tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc30ce0c00cc00e3000b30023c008300e
noncomputable def c451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196610) c451tl c451tr
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c451t⟩
theorem c451tl_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tl.values = true := by
  decide +kernel
theorem c451tr_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tr.values = true := by
  decide +kernel
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 2) c451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196610) c451tl c451tr (by decide +kernel) c451tl_closed c451tr_closed
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 21194797217
noncomputable def c452tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc000830cd0f334300d00fc4c00d30c34c331300c43031003c000303c0c0f330033c000f1
noncomputable def c452tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f0f0cc003f0f338c30e0c33830333003b0cc2cf30b00c2cc008f002cc308300e
noncomputable def c452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c452tl c452tr
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c452t⟩
theorem c452tl_closed : every (GhostNGram.checkLocal c452M c452S 2) c452tl.values = true := by
  decide +kernel
theorem c452tr_closed : every (GhostNGram.checkLocal c452M c452S 2) c452tr.values = true := by
  decide +kernel
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 2) c452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c452tl c452tr (by decide +kernel) c452tl_closed c452tr_closed
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 21322797217
noncomputable def c453tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03403f1300343031000c000f0300c400f1
noncomputable def c453tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc30ce0c0ccc00e3000b30023c008300e
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196610) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c453t⟩
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tl.values = true := by
  decide +kernel
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tr.values = true := by
  decide +kernel
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 2) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196610) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 21386797217
noncomputable def c454tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000200fc4c00d0c0343031000c000f0300c400f1
noncomputable def c454tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0c0ccf033fc0cc300ecc008f0023003830ce
noncomputable def c454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c454tl c454tr
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3300), c454t⟩
theorem c454tl_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tl.values = true := by
  decide +kernel
theorem c454tr_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tr.values = true := by
  decide +kernel
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 2) c454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c454tl c454tr (by decide +kernel) c454tl_closed c454tr_closed
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 21578797217
noncomputable def c455tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc43331003c40cf10c0c4cc31000c000f0300c43c31
noncomputable def c455tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf002c0008c002cc008330d0c034cc0d0f03400cd
noncomputable def c455tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c455tll c455tlr
noncomputable def c455trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0c2ccc08f3023030b03023300b3c023f008c302
noncomputable def c455trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f0c0cc0333000fc330e0c038cc0e0f03830ce
noncomputable def c455tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c455trl c455trr
noncomputable def c455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199682) c455tl c455tr
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c455t⟩
theorem c455tll_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tll.values = true := by
  decide +kernel
theorem c455tlr_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tlr.values = true := by
  decide +kernel
theorem c455tl_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c455tll c455tlr (by decide +kernel) c455tll_closed c455tlr_closed
theorem c455trl_closed : every (GhostNGram.checkLocal c455M c455S 2) c455trl.values = true := by
  decide +kernel
theorem c455trr_closed : every (GhostNGram.checkLocal c455M c455S 2) c455trr.values = true := by
  decide +kernel
theorem c455tr_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c455trl c455trr (by decide +kernel) c455trl_closed c455trr_closed
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 2) c455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199682) c455tl c455tr (by decide +kernel) c455tl_closed c455tr_closed
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 21642797217
noncomputable def c456tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc4000d0f0c40331003c43031030c40031000c000f0300c4cc31
noncomputable def c456tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0080c02300083002cc008030d00008cc0d0c0340c0d0f0370002
noncomputable def c456tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c456tll c456tlr
noncomputable def c456trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30830c20cc0b33023cc080302c0c0b3c02330083c023f008c302
noncomputable def c456trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc33000fc30ce000cc3033330383c0e30038300e0303800ce
noncomputable def c456tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c456trl c456trr
noncomputable def c456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199682) c456tl c456tr
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c456t⟩
theorem c456tll_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tll.values = true := by
  decide +kernel
theorem c456tlr_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tlr.values = true := by
  decide +kernel
theorem c456tl_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c456tll c456tlr (by decide +kernel) c456tll_closed c456tlr_closed
theorem c456trl_closed : every (GhostNGram.checkLocal c456M c456S 2) c456trl.values = true := by
  decide +kernel
theorem c456trr_closed : every (GhostNGram.checkLocal c456M c456S 2) c456trr.values = true := by
  decide +kernel
theorem c456tr_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c456trl c456trr (by decide +kernel) c456trl_closed c456trr_closed
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 2) c456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199682) c456tl c456tr (by decide +kernel) c456tl_closed c456tr_closed
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 21706797217
noncomputable def c457tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x462c0841534a8c021054db5ac0841534002801054d0150084153716b021054d0001568ca0400000032810000a68ca040002aad18000000000600000414d18000015ab460000280069a1
noncomputable def c457tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xa8c420e9d90150083a78716b420e9d92a30083a766d6b420e9d9462d083a766d6b020e9d9c5ac083a76518b421054db5ad084153716b421054d2a31084153518b020e9d9
noncomputable def c457tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22617851213) c457tlll c457tllr
noncomputable def c457tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x316b021072a462c0841ca8a8c001072ac5ac0041ca918b001072ab5ac0841ca8002d6ad40e01660002068002c14d40e01500000c08002800040e000aaab503ad6b001072a
noncomputable def c457tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3169801083a462600420e8a89801083a0150aad70d805456b5c36b5a600420e8054020ac360151082b0d918b421072ab5ad0841cab16b421072a2a310841ca80544155c36
noncomputable def c457tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724777895722) c457tlrl c457tlrr
noncomputable def c457tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22617844193) c457tll c457tlr
noncomputable def c457trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2d6b420ab56c5ad082ad5918b020ab56b5ac082ad5b16b020ab562a30082ad5ad69c21083ac5a708420e9189821083ab5a608420eb169821083a2a2708420e9189c21083a
noncomputable def c457trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x118b56b5b562a315ad6d5ad6b56b5b56462caad6d58a8c2ab5b56c5ad5ad6d58a8c4155b56b5acaad6d5b16b4155b562a31082ad5ad6b4155b56462d0556d5b16b2ab5b56
noncomputable def c457trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1205612882774) c457trll c457trlr
noncomputable def c457trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2d6b4155adbc5ad0556b6d18b420aadbb5ad082ab6f16b420aadb2a31082ab6c002c155aa3000aaad6a8c00056b569700010555a5c0002ab5697000b082aa8c002d6b5aa3
noncomputable def c457trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x542ab5ae301515ad6b8c054420aae3462d5ad6b6ca8c56b5adb01510556b8ca8c2ab5adbb5ad5ad6b6f16b2ab5adb2a310556b6ed6b2ab5adb462caad6b6f16b56b5adb
noncomputable def c457trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1205612141275) c457trrl c457trrr
noncomputable def c457tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2139799) c457trl c457trr
noncomputable def c457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724106807354) c457tl c457tr
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xad6aaad60aac21004200042b56aaad829b08281050000), (unpackWindows 7 3 5 0x546118b62d6b5ac02a00028000), c457t⟩
theorem c457tlll_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tlll.values = true := by
  decide +kernel
theorem c457tllr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tllr.values = true := by
  decide +kernel
theorem c457tll_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22617851213) c457tlll c457tllr (by decide +kernel) c457tlll_closed c457tllr_closed
theorem c457tlrl_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tlrl.values = true := by
  decide +kernel
theorem c457tlrr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tlrr.values = true := by
  decide +kernel
theorem c457tlr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724777895722) c457tlrl c457tlrr (by decide +kernel) c457tlrl_closed c457tlrr_closed
theorem c457tl_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22617844193) c457tll c457tlr (by decide +kernel) c457tll_closed c457tlr_closed
theorem c457trll_closed : every (GhostNGram.checkLocal c457M c457S 2) c457trll.values = true := by
  decide +kernel
theorem c457trlr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457trlr.values = true := by
  decide +kernel
theorem c457trl_closed : every (GhostNGram.checkLocal c457M c457S 2) c457trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1205612882774) c457trll c457trlr (by decide +kernel) c457trll_closed c457trlr_closed
theorem c457trrl_closed : every (GhostNGram.checkLocal c457M c457S 2) c457trrl.values = true := by
  decide +kernel
theorem c457trrr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457trrr.values = true := by
  decide +kernel
theorem c457trr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1205612141275) c457trrl c457trrr (by decide +kernel) c457trrl_closed c457trrr_closed
theorem c457tr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2139799) c457trl c457trr (by decide +kernel) c457trl_closed c457trr_closed
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 2) c457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724106807354) c457tl c457tr (by decide +kernel) c457tl_closed c457tr_closed
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 21770797217
noncomputable def c458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc023038c0d00c0c3103c7002
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c458t⟩
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 1) c458t.values = true := by
  decide +kernel
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 23434797217
noncomputable def c459tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00830d3c370023cc40f100c0c310cc4c0d
noncomputable def c459tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3038f0e000ccc2fc080c2c30bcc2
noncomputable def c459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c459tl c459tr
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c459t⟩
theorem c459tl_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tl.values = true := by
  decide +kernel
theorem c459tr_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tr.values = true := by
  decide +kernel
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c459tl c459tr (by decide +kernel) c459tl_closed c459tr_closed
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 24714797217
noncomputable def c460tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc008c0d3c34f3100c033030c40f1
noncomputable def c460tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf0e030fcc2cc0bf02c308c0e
noncomputable def c460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c460tl c460tr
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c460t⟩
theorem c460tl_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tl.values = true := by
  decide +kernel
theorem c460tr_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tr.values = true := by
  decide +kernel
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 1) c460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c460tl c460tr (by decide +kernel) c460tl_closed c460tr_closed
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 394837337
noncomputable def c461t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00f002f008c0e30c40f100c000c3030c3d
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c461t⟩
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 1) c461t.values = true := by
  decide +kernel
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 1034837337
noncomputable def c462tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3002f0080f130f4f3d3f30c3100c030c3330f31
noncomputable def c462tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3ffccf0ef0cff33cf0bfc2fc0b0c2f308c0e
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c462t⟩
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tl.values = true := by
  decide +kernel
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tr.values = true := by
  decide +kernel
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 1) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 1034837537
noncomputable def c463tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x429400562f000000032812a1400562f328502b1ba8000a00562f328500158bcce500ac6ea0b9402b1ba846500ac6ea000002b169400000000600000562d18001500ac6ea0a8502b1ba8
noncomputable def c463tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa0049f94a8500127e5465158df2a40545637ca92e5158df2a73945637ca9467358df28728cd637ca12e7358df28405cd637ca1000a001b284002d637ca12a3358df28739cd637ca1
noncomputable def c463tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73020033) c463tll c463tlr
noncomputable def c463trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1500ac54d8b94001554642b20002468002d62d40e017200024694ac800091a52b40000c08054000030242b40000c0b2850006ce942940049f94a850006ce94294001b3a4002800040e
noncomputable def c463trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x10a78000acb529e0002b2f39c82b145e2e720ac517919c82b145e015e0002b2c05c82b145e2a320ac517b2850000d56ce500055518a8500155464294000355b28c82b145e
noncomputable def c463tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1207959639366) c463trl c463trr
noncomputable def c463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3471675828197) c463tl c463tr
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x2a0ac6b168000), (unpackWindows 15 3 5 0x19ce519c9739ca32546405ca14aca14542b39423282e5002a00028000), c463t⟩
theorem c463tll_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tll.values = true := by
  decide +kernel
theorem c463tlr_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tlr.values = true := by
  decide +kernel
theorem c463tl_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73020033) c463tll c463tlr (by decide +kernel) c463tll_closed c463tlr_closed
theorem c463trl_closed : every (GhostNGram.checkLocal c463M c463S 2) c463trl.values = true := by
  decide +kernel
theorem c463trr_closed : every (GhostNGram.checkLocal c463M c463S 2) c463trr.values = true := by
  decide +kernel
theorem c463tr_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1207959639366) c463trl c463trr (by decide +kernel) c463trl_closed c463trr_closed
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 2) c463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3471675828197) c463tl c463tr (by decide +kernel) c463tl_closed c463tr_closed
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 1290853297
noncomputable def c464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc00bc0230380f100c00cc30c4c3d
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c464t⟩
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  decide +kernel
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 14090853297
noncomputable def c465tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x268f2a77686b8ca9dda18ef59756063bc65d580aef5975606a3ca9dda00035951282bb0004cc0003774a140000000c00000c74a140004e544a0aef197560
noncomputable def c465tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x583777da863b000c720580c77da8a9fde9de62a58c77da8a96dddf6a057f2a7798a9fca9de61ae37a77686a3de9dda268f7a77689b8de9dda057f7a7798
noncomputable def c465tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 167019968360) c465tlll c465tllr
noncomputable def c465tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x20aa9ddd7d00577d7e040169ddd7d5aa77d7d660a9df5f595aaa7775f40025445010050063c858ef7a58dc63bca96370aef7a58dc0000031404014031d3d
noncomputable def c465tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x38680ca3e18daa778f85f980523e15aa006b6e60a801adb98da0328f85f9a9de98d5aa00c76d636a9de98de1a032a635f980ca98de1aa77a6360a8031db5
noncomputable def c465tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 152069515661) c465tlrl c465tlrr
noncomputable def c465tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 46962202844) c465tll c465tlr
noncomputable def c465trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x15396046005c65811aab4000c1a005000203853c000c1a9b800050cbb625d65ed148000180bb600c65ed7e6a778f8402804e5ed00a97597b6ab8000602
noncomputable def c465trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x23680cb8a6e1a032e29aa5a5d6a96a96031aa585800c6a96160975aa59f9a9df876a96013aa5a68c0032525aa000b93a0a8002e4e7e600ce1d858004ea96
noncomputable def c465trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 391733318) c465trll c465trlr
noncomputable def c465trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x1a8f2a5ade9a3ca96b796ab5956d65aac655b5a0ab1956d682ad655b59ae00032ca5aa4e55b5a0a8002ec6e1aa77e2996a8002ec66a3000cb2a0a93956d6
noncomputable def c465trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x3b600cbba7ed8a77ee9c028033b7715fddd9bdaa7f7766f600aa77edde6e37a5ade15f31d9bda68f7a5ade9b8ca96b79a8f7a5ade6b8de96b7aa7cc766f6
noncomputable def c465trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 115480353502) c465trrl c465trrr
noncomputable def c465tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 152112593062) c465trl c465trr
noncomputable def c465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 242306900961) c465tl c465tr
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 2 6 0xa77975032031de9ca9d65c654e5ddd31d01300c000), (unpackWindows 19 2 6 0x63b2bb9b86b882a5aa7e69a36a3160a9f15fe1a8daed8a9600a005000), c465t⟩
theorem c465tlll_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tlll.values = true := by
  decide +kernel
theorem c465tllr_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tllr.values = true := by
  decide +kernel
theorem c465tll_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 167019968360) c465tlll c465tllr (by decide +kernel) c465tlll_closed c465tllr_closed
theorem c465tlrl_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tlrl.values = true := by
  decide +kernel
theorem c465tlrr_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tlrr.values = true := by
  decide +kernel
theorem c465tlr_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 152069515661) c465tlrl c465tlrr (by decide +kernel) c465tlrl_closed c465tlrr_closed
theorem c465tl_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 46962202844) c465tll c465tlr (by decide +kernel) c465tll_closed c465tlr_closed
theorem c465trll_closed : every (GhostNGram.checkLocal c465M c465S 1) c465trll.values = true := by
  decide +kernel
theorem c465trlr_closed : every (GhostNGram.checkLocal c465M c465S 1) c465trlr.values = true := by
  decide +kernel
theorem c465trl_closed : every (GhostNGram.checkLocal c465M c465S 1) c465trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 391733318) c465trll c465trlr (by decide +kernel) c465trll_closed c465trlr_closed
theorem c465trrl_closed : every (GhostNGram.checkLocal c465M c465S 1) c465trrl.values = true := by
  decide +kernel
theorem c465trrr_closed : every (GhostNGram.checkLocal c465M c465S 1) c465trrr.values = true := by
  decide +kernel
theorem c465trr_closed : every (GhostNGram.checkLocal c465M c465S 1) c465trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 115480353502) c465trrl c465trrr (by decide +kernel) c465trrl_closed c465trrr_closed
theorem c465tr_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 152112593062) c465trl c465trr (by decide +kernel) c465trl_closed c465trr_closed
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 1) c465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 242306900961) c465tl c465tr (by decide +kernel) c465tl_closed c465tr_closed
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 74853397
noncomputable def c466tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32ac8291ba8caa40a46ea0aac8291ba892b20a46ea0aa90291ba80000000060000046f118000000a45c524a90291ba8
noncomputable def c466tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x328192b31bc6ea32acc6f1ba800100a45ae32a946f1ba8000b1bc6ea0aa946f1ba892a51bc6ea0aacc6f1ba8
noncomputable def c466tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3626572712) c466tlll c466tllr
noncomputable def c466tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15955237cc906d400533240555237cc9549548df3255250014cc9000178de254000522dda1000a001b2a55950014cc9
noncomputable def c466tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x549548de3941b500148e5015548de39552500148e5549578df3255955e37cc9000a005239559500148e5
noncomputable def c466tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22915808457) c466tlrl c466tlrr
noncomputable def c466tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98710145) c466tll c466tlr
noncomputable def c466trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xd8291536000a0001438002c6f150e0172000286800052378ed015578de3955255e378e5565578de3940550000302
noncomputable def c466trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x565578de5180555e37946549578de5195255237946565400525181b50014946015548de5195955237946
noncomputable def c466trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1453041207622) c466trll c466trlr
noncomputable def c466trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaac829155e2aa40a4557a4a9029155ecaa40a4557b2ac8000a52caa4000294b6a90000a5292b2000294b6ac8000a52
noncomputable def c466trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x148b900e4acc6f155ecab31bc557b2a946f155ecab20a45578aa946f155e92a51bc5578aacc6f155e
noncomputable def c466trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2520208971102) c466trrl c466trrr
noncomputable def c466tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2519266757202) c466trl c466trr
noncomputable def c466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1483192105189) c466tl c466tr
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2f1bd23700291bc41488000), (unpackWindows 13 3 5 0x1bcab32564aace55292a455481b52b2a549402a80028000), c466t⟩
theorem c466tlll_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tlll.values = true := by
  decide +kernel
theorem c466tllr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tllr.values = true := by
  decide +kernel
theorem c466tll_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3626572712) c466tlll c466tllr (by decide +kernel) c466tlll_closed c466tllr_closed
theorem c466tlrl_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tlrl.values = true := by
  decide +kernel
theorem c466tlrr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tlrr.values = true := by
  decide +kernel
theorem c466tlr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22915808457) c466tlrl c466tlrr (by decide +kernel) c466tlrl_closed c466tlrr_closed
theorem c466tl_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98710145) c466tll c466tlr (by decide +kernel) c466tll_closed c466tlr_closed
theorem c466trll_closed : every (GhostNGram.checkLocal c466M c466S 2) c466trll.values = true := by
  decide +kernel
theorem c466trlr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466trlr.values = true := by
  decide +kernel
theorem c466trl_closed : every (GhostNGram.checkLocal c466M c466S 2) c466trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1453041207622) c466trll c466trlr (by decide +kernel) c466trll_closed c466trlr_closed
theorem c466trrl_closed : every (GhostNGram.checkLocal c466M c466S 2) c466trrl.values = true := by
  decide +kernel
theorem c466trrr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466trrr.values = true := by
  decide +kernel
theorem c466trr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2520208971102) c466trrl c466trrr (by decide +kernel) c466trrl_closed c466trrr_closed
theorem c466tr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2519266757202) c466trl c466trr (by decide +kernel) c466trl_closed c466trr_closed
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 2) c466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1483192105189) c466tl c466tr (by decide +kernel) c466tl_closed c466tr_closed
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 138853397
noncomputable def c467t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303c00bc0230380f100c00cc30c4c3d
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c467t⟩
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 1) c467t.values = true := by
  decide +kernel
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 202853397
noncomputable def c468tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2aa51a46ea24a94691ba8cab20a46ea0aac8291ba892b20a46ea0002c691ba892a40a46ea00028291ba82aa40a46ea000046f118000000000600000469118000000a45c532a90291ba8
noncomputable def c468tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1788ca0400052378950000000ca064acc6f1ba8cab31bc6ea00005223281caa51bc6ea0aa946f1ba892a51bc6ea32acc691ba82ab31a46ea24acc691ba8000b1bc6ea0aacc6f1ba8
noncomputable def c468tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3481413426088) c468tlll c468tllr
noncomputable def c468tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x549578df3255955e37cc9565548df3240555237cc9549548df3240555e37cc9549548d33255950014cc9015548d33240550014cc9000148b36840028006ca9549400533255955234cc9
noncomputable def c468tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x15955e378e5000148d23b40555e378e5549548de39559552378e5549578de39552552348e5565548d239559500148e50154005239552500148e5015548d239405552378e5
noncomputable def c468tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671172837) c468tlrl c468tlrr
noncomputable def c468tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98793621) c468tll c468tlr
noncomputable def c468trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x15548d2519525523494654940052518004469163a01540052519595001494600371a468c805c8000a1a00360a468c8002c69150e000a0001438002829150e000b1bc5438004029163a
noncomputable def c468trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2aa40a4694a4a90291a5292b2000294b2a90000a522ab2000294b2ac8000a522aa400029495255e37946565578de5195955237946015548de5195255237946015578de51a4a90000a52
noncomputable def c468trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1483192092998) c468trll c468trlr
noncomputable def c468trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2ab20a4557a4ac829155e92a40a4557b2acc691a522aa40a4557b2a9029155e2ab31a4694a4a94691a52caa51a4694b2ac8291a522ab20a4694a4ac8291a522aa51a4694a4acc691a52
noncomputable def c468trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32acc6f155e000148b900caacc6f155e92a51bc557b2a946f155e92b31bc557a4acc69155ecab31a4557b2a9469155e2aa51a4557a4a9469155e2ab31a45578aa946f155e
noncomputable def c468trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3482281645406) c468trrl c468trrr
noncomputable def c468tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3481342122578) c468trl c468trr
noncomputable def c468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014530) c468tl c468tr
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbc6f48de91a00148de31a441488000), (unpackWindows 11 3 5 0x195664ac9559caa52548aa92b2a549402a80028000), c468t⟩
theorem c468tlll_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tlll.values = true := by
  decide +kernel
theorem c468tllr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tllr.values = true := by
  decide +kernel
theorem c468tll_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3481413426088) c468tlll c468tllr (by decide +kernel) c468tlll_closed c468tllr_closed
theorem c468tlrl_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tlrl.values = true := by
  decide +kernel
theorem c468tlrr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tlrr.values = true := by
  decide +kernel
theorem c468tlr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671172837) c468tlrl c468tlrr (by decide +kernel) c468tlrl_closed c468tlrr_closed
theorem c468tl_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98793621) c468tll c468tlr (by decide +kernel) c468tll_closed c468tlr_closed
theorem c468trll_closed : every (GhostNGram.checkLocal c468M c468S 2) c468trll.values = true := by
  decide +kernel
theorem c468trlr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468trlr.values = true := by
  decide +kernel
theorem c468trl_closed : every (GhostNGram.checkLocal c468M c468S 2) c468trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1483192092998) c468trll c468trlr (by decide +kernel) c468trll_closed c468trlr_closed
theorem c468trrl_closed : every (GhostNGram.checkLocal c468M c468S 2) c468trrl.values = true := by
  decide +kernel
theorem c468trrr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468trrr.values = true := by
  decide +kernel
theorem c468trr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3482281645406) c468trrl c468trrr (by decide +kernel) c468trrl_closed c468trrr_closed
theorem c468tr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3481342122578) c468trl c468trr (by decide +kernel) c468trl_closed c468trr_closed
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 2) c468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014530) c468tl c468tr (by decide +kernel) c468tl_closed c468tr_closed
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 394853397
noncomputable def c469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cc0e3c3b0c2cc0bf02f30b00230f4f3d3cc40300330c3103c7c02
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c469t⟩
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  decide +kernel
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 458853397
noncomputable def c470tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xac93eaa0aa8324faa82aae093eaa20ab824faa8baae093eaa0aa8024faa882a0093eaa0000330f180000000006000003eaf1800000093d852ea8024faa8
noncomputable def c470tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbaaefabeaa00000003281baa0fabeaa0aabbeafaa882aefabeaa0002beafaa82aa0fabeaa20abb24faa8baa0c93eaa0aabb24faa8baaec93eaa20a83eafaa8
noncomputable def c470tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244173167272) c470tlll c470tllr
noncomputable def c470tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x55d4f64af0405549f5bc155d4004af040553d92bc15414f64af040003d98795000a001aea400049f57950001878ca040003d88281000157d5e555050012bc1
noncomputable def c470tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15753d927dd015527d5f7557500127dd0154f649f755053d927dd55d557d6f0400280127dd55d527d6f0405555f5bc1541557d6f0550500127dd
noncomputable def c470tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1444528741313) c470tlrl c470tlrr
noncomputable def c470tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90059393) c470tll c470tlr
noncomputable def c470trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5414004a0f9575001283e000acc3d43805b800091a000b27b30880550000302000a000143950555f57dd55d527d5f7405555f57dd55d557d5f74002beaf50e
noncomputable def c470trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x82ae000252aeab800094a0154f6620fa0a8000094abaa0000252805555f583e541557d60f950549f583e55d4f64a0f805549f583e55d527d60f957555f583e
noncomputable def c470trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1444515751998) c470trll c470trlr
noncomputable def c470trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2aa0c93d55a0a8324f5562aae093d55a0ab824f556baae093d558aa8024f55682a0093d55a0abc9ec94abaa127b2528aabc9ec94abaaf27b252aea8024f556
noncomputable def c470trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaa849ec962000127b100caabbeaf55682aefabd55aeabbeaf5562aa0fabd55a0a83eaf5562aaec93d55a0abb24f556baaec93d55aea83eaf556
noncomputable def c470trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3206245840214) c470trrl c470trrr
noncomputable def c470tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244197927242) c470trl c470trr
noncomputable def c470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1444528740317) c470tl c470tr
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xf662afac9f57b240049987beaf649e093e4f60000), (unpackWindows 11 3 5 0x1755e0ab9557baa10540aa82aea541402a80028000), c470t⟩
theorem c470tlll_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tlll.values = true := by
  decide +kernel
theorem c470tllr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tllr.values = true := by
  decide +kernel
theorem c470tll_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244173167272) c470tlll c470tllr (by decide +kernel) c470tlll_closed c470tllr_closed
theorem c470tlrl_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tlrl.values = true := by
  decide +kernel
theorem c470tlrr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tlrr.values = true := by
  decide +kernel
theorem c470tlr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1444528741313) c470tlrl c470tlrr (by decide +kernel) c470tlrl_closed c470tlrr_closed
theorem c470tl_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90059393) c470tll c470tlr (by decide +kernel) c470tll_closed c470tlr_closed
theorem c470trll_closed : every (GhostNGram.checkLocal c470M c470S 2) c470trll.values = true := by
  decide +kernel
theorem c470trlr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470trlr.values = true := by
  decide +kernel
theorem c470trl_closed : every (GhostNGram.checkLocal c470M c470S 2) c470trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1444515751998) c470trll c470trlr (by decide +kernel) c470trll_closed c470trlr_closed
theorem c470trrl_closed : every (GhostNGram.checkLocal c470M c470S 2) c470trrl.values = true := by
  decide +kernel
theorem c470trrr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470trrr.values = true := by
  decide +kernel
theorem c470trr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3206245840214) c470trrl c470trrr (by decide +kernel) c470trrl_closed c470trrr_closed
theorem c470tr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244197927242) c470trl c470trr (by decide +kernel) c470trl_closed c470trr_closed
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 2) c470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1444528740317) c470tl c470tr (by decide +kernel) c470tl_closed c470tr_closed
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 522853397
noncomputable def c471tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2a24faa82aa0893eaa20ab824faa8baa0093eaa0aab824faa8baae093eaa0002824faa82aa0093eaa00003eaf18000000000600000224f1800000093d8520a8024faa8
noncomputable def c471tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32810001278ca060abbeafaa8baa0fabeaa0aabbeafaa8baaefabeaa0002beafaa82aa0fabeaa20aba24faa8baa0893eaa0aaba24faa8baae893eaa20a83eafaa8
noncomputable def c471tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244156390056) c471tlll c471tllr
noncomputable def c471tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5549f5bc1541527d6f055053112bc155d4004af040553112bc155d4c44af040028006ba90154004af0400049f57950000c418a040003112795000157d5e555050012bc1
noncomputable def c471tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15527d5f7550549f57dd0154c449f7550531127dd55d4c449f7405500127dd54140049f7557555f5bc1015557d6f0550555f5bc1000a0049f7557500127dd
noncomputable def c471tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474593512385) c471tlrl c471tlrr
noncomputable def c471tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90059393) c471tll c471tlr
noncomputable def c471trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x55001283e5414004a0f805b800091a000a893d438002beaf50e000af6224680003d88302000a000143957555f57dd015557d5f7550555f57dd01540000c08002824f50e
noncomputable def c471trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2ea8000094a2aae0002528aa8000094a541557d60f957555f583e82a0000252950549f583e55d527d60f9575311283e0154c44a0f9505311283e015527d60f805555f583e
noncomputable def c471trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474516035646) c471trll c471trlr
noncomputable def c471trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x20ab824f556baae093d55aea8024f5562aa0093d55a0a8024f5562aae093d558aabbd8894a82aef62252a0a83d8894abaae0002528aa83d8894abaa0f62252aeabbd8894a
noncomputable def c471trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbaaefabd55800049ec403baa0fabd558aabbeaf55682aefabd55aeaba24f5562aa0fabd558aaba24f55682a0893d55aea8224f55682ae893d55a0a83eaf556
noncomputable def c471trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732327900502) c471trrl c471trrr
noncomputable def c471tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2245059938634) c471trl c471trr
noncomputable def c471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474593511389) c471tl c471tr
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2afac9f562240049f57a24f049f27b1ec40000), (unpackWindows 11 3 5 0x1755e0ab9557baa10540aa82aea541402a80028000), c471t⟩
theorem c471tlll_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tlll.values = true := by
  decide +kernel
theorem c471tllr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tllr.values = true := by
  decide +kernel
theorem c471tll_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244156390056) c471tlll c471tllr (by decide +kernel) c471tlll_closed c471tllr_closed
theorem c471tlrl_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tlrl.values = true := by
  decide +kernel
theorem c471tlrr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tlrr.values = true := by
  decide +kernel
theorem c471tlr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474593512385) c471tlrl c471tlrr (by decide +kernel) c471tlrl_closed c471tlrr_closed
theorem c471tl_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90059393) c471tll c471tlr (by decide +kernel) c471tll_closed c471tlr_closed
theorem c471trll_closed : every (GhostNGram.checkLocal c471M c471S 2) c471trll.values = true := by
  decide +kernel
theorem c471trlr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471trlr.values = true := by
  decide +kernel
theorem c471trl_closed : every (GhostNGram.checkLocal c471M c471S 2) c471trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474516035646) c471trll c471trlr (by decide +kernel) c471trll_closed c471trlr_closed
theorem c471trrl_closed : every (GhostNGram.checkLocal c471M c471S 2) c471trrl.values = true := by
  decide +kernel
theorem c471trrr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471trrr.values = true := by
  decide +kernel
theorem c471trr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732327900502) c471trrl c471trrr (by decide +kernel) c471trrl_closed c471trrr_closed
theorem c471tr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2245059938634) c471trl c471trr (by decide +kernel) c471trl_closed c471trr_closed
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 2) c471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474593511389) c471tl c471tr (by decide +kernel) c471tl_closed c471tr_closed
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 586853397
noncomputable def c472tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc008c3d3cf4f3100c00cc30c40f1
noncomputable def c472tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cf0e000fcc2cc0bf02c308c0e
noncomputable def c472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c472tl c472tr
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c472t⟩
theorem c472tl_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tl.values = true := by
  decide +kernel
theorem c472tr_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tr.values = true := by
  decide +kernel
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 1) c472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c472tl c472tr (by decide +kernel) c472tl_closed c472tr_closed
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c473M : Machine 4 := unpackMachine4 714853397
noncomputable def c473tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x24ac8291ba892a40a46ea32a90291ba82ab20a46ea000002917140000000060000046f1180000116ec600aa90291ba8
noncomputable def c473tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x120a45ae24acc6f1ba8cab31bc6ea32a946f1ba8000b1bc6ea0aa946f1ba892a51bc6ea0aacc6f1ba8
noncomputable def c473tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3482281647016) c473tlll c473tllr
noncomputable def c473tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15548df3255250014cc956540053324000522dda50001788ca040003763281000178de2540028006ca9
noncomputable def c473tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15548de39552500148e5565400523955955e37cc9565548df3240555e37cc9549578df32400280148e5
noncomputable def c473tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1453127335113) c473tlrl c473tlrr
noncomputable def c473tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c473tll c473tlr
noncomputable def c473trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5c8000a1a000a0001438002c6f150e000b16ed4395955e378e5565548de3940555e378e5549578de3940550000302
noncomputable def c473trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x565578de5180555e37946549578de5195255237946549400525195950014946015548de5195955237946
noncomputable def c473trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732563051830) c473trll c473trlr
noncomputable def c473trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x92b20a4557b2a9029155e2ab20a45578aa9029155ecaa4000294a4ac8000a52cab2000294a4a9029155e
noncomputable def c473trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x148b920f2acc6f155e015548b65b8aacc6f155e2aa51bc557a4a946f155ecaa51bc557a4acc6f155e
noncomputable def c473trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3482281645406) c473trrl c473trrr
noncomputable def c473tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2519266757202) c473trl c473trr
noncomputable def c473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1453127334117) c473tl c473tr
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x8b7778de91b80148de20a469168000), (unpackWindows 11 3 5 0x195664ac9559caa52548aa92b2a549402a80028000), c473t⟩
theorem c473tlll_closed : every (GhostNGram.checkLocal c473M c473S 2) c473tlll.values = true := by
  decide +kernel
theorem c473tllr_closed : every (GhostNGram.checkLocal c473M c473S 2) c473tllr.values = true := by
  decide +kernel
theorem c473tll_closed : every (GhostNGram.checkLocal c473M c473S 2) c473tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3482281647016) c473tlll c473tllr (by decide +kernel) c473tlll_closed c473tllr_closed
theorem c473tlrl_closed : every (GhostNGram.checkLocal c473M c473S 2) c473tlrl.values = true := by
  decide +kernel
theorem c473tlrr_closed : every (GhostNGram.checkLocal c473M c473S 2) c473tlrr.values = true := by
  decide +kernel
theorem c473tlr_closed : every (GhostNGram.checkLocal c473M c473S 2) c473tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1453127335113) c473tlrl c473tlrr (by decide +kernel) c473tlrl_closed c473tlrr_closed
theorem c473tl_closed : every (GhostNGram.checkLocal c473M c473S 2) c473tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c473tll c473tlr (by decide +kernel) c473tll_closed c473tlr_closed
theorem c473trll_closed : every (GhostNGram.checkLocal c473M c473S 2) c473trll.values = true := by
  decide +kernel
theorem c473trlr_closed : every (GhostNGram.checkLocal c473M c473S 2) c473trlr.values = true := by
  decide +kernel
theorem c473trl_closed : every (GhostNGram.checkLocal c473M c473S 2) c473trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732563051830) c473trll c473trlr (by decide +kernel) c473trll_closed c473trlr_closed
theorem c473trrl_closed : every (GhostNGram.checkLocal c473M c473S 2) c473trrl.values = true := by
  decide +kernel
theorem c473trrr_closed : every (GhostNGram.checkLocal c473M c473S 2) c473trrr.values = true := by
  decide +kernel
theorem c473trr_closed : every (GhostNGram.checkLocal c473M c473S 2) c473trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3482281645406) c473trrl c473trrr (by decide +kernel) c473trrl_closed c473trrr_closed
theorem c473tr_closed : every (GhostNGram.checkLocal c473M c473S 2) c473tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2519266757202) c473trl c473trr (by decide +kernel) c473trl_closed c473trr_closed
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 2) c473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1453127334117) c473tl c473tr (by decide +kernel) c473tl_closed c473tr_closed
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 842853397
noncomputable def c474tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xaa94691ba892a51a46ea32ac8291ba82ab20a46ea24ac8291ba8000b1a46ea0aa90291ba892a40a46ea0000459b1800000000060000046f118000000a45c532a90291ba8
noncomputable def c474tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xca040005e232812ab31bc6ea24acc6f1ba8cab31bc6ea0aa946f1ba892a51bc6ea32acc691ba82ab31a46ea24acc691ba8000b1bc6ea32a946f1ba8
noncomputable def c474tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3481413426088) c474tlll c474tllr
noncomputable def c474tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x15955237cc9015578df3240555237cc9549548d33255955234cc9549548df3255250014cc956540053324000522cda5000148de2540005e37895000a001b2a40555234cc9
noncomputable def c474tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15578de3955255e378e5015548de39552552378e5565548de39405552348e5549548d239552500148e5565578df32400280148e55654005239559552348e5
noncomputable def c474tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1453139918025) c474tlrl c474tlrr
noncomputable def c474tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 53883521) c474tll c474tlr
noncomputable def c474trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x15255234946565548d2519525001494600120a458e8004c69163a5654005251805c8000a1a2aa40a468c8002c6f150e01540000c08002800050e000b166d438aa94691a32
noncomputable def c474trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcaa40a46948aac8291a5292b2000294b2ac8000a5292a40a469495955e3794692a400029480555e37946549548de5195955237946549578de51b2a90000a52
noncomputable def c474trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22903224646) c474trll c474trlr
noncomputable def c474trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32ac829155e2aa51a45578aac829155e92a40a4557b2a9029155e92b20a4557a4acc691a52cab31a4694b2a94691a52cab20a4694a4a94691a522ab31a46948aa9029155e
noncomputable def c474trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15548b25b8000522e4832ab31bc557a4acc6f155ecab31bc5578aa946f155e92a51bc557a4acc69155ecaa51a45578aacc69155ecab31a4557b2a946f155e
noncomputable def c474trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2519340750174) c474trrl c474trrr
noncomputable def c474tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2520208972370) c474trl c474trr
noncomputable def c474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1483204688101) c474tl c474tr
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x22cdde37a46f48d000a46f18d220a469160000), (unpackWindows 11 3 5 0x195664ac9559caa52548aa92b2a549402a80028000), c474t⟩
theorem c474tlll_closed : every (GhostNGram.checkLocal c474M c474S 2) c474tlll.values = true := by
  decide +kernel
theorem c474tllr_closed : every (GhostNGram.checkLocal c474M c474S 2) c474tllr.values = true := by
  decide +kernel
theorem c474tll_closed : every (GhostNGram.checkLocal c474M c474S 2) c474tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3481413426088) c474tlll c474tllr (by decide +kernel) c474tlll_closed c474tllr_closed
theorem c474tlrl_closed : every (GhostNGram.checkLocal c474M c474S 2) c474tlrl.values = true := by
  decide +kernel
theorem c474tlrr_closed : every (GhostNGram.checkLocal c474M c474S 2) c474tlrr.values = true := by
  decide +kernel
theorem c474tlr_closed : every (GhostNGram.checkLocal c474M c474S 2) c474tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1453139918025) c474tlrl c474tlrr (by decide +kernel) c474tlrl_closed c474tlrr_closed
theorem c474tl_closed : every (GhostNGram.checkLocal c474M c474S 2) c474tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 53883521) c474tll c474tlr (by decide +kernel) c474tll_closed c474tlr_closed
theorem c474trll_closed : every (GhostNGram.checkLocal c474M c474S 2) c474trll.values = true := by
  decide +kernel
theorem c474trlr_closed : every (GhostNGram.checkLocal c474M c474S 2) c474trlr.values = true := by
  decide +kernel
theorem c474trl_closed : every (GhostNGram.checkLocal c474M c474S 2) c474trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22903224646) c474trll c474trlr (by decide +kernel) c474trll_closed c474trlr_closed
theorem c474trrl_closed : every (GhostNGram.checkLocal c474M c474S 2) c474trrl.values = true := by
  decide +kernel
theorem c474trrr_closed : every (GhostNGram.checkLocal c474M c474S 2) c474trrr.values = true := by
  decide +kernel
theorem c474trr_closed : every (GhostNGram.checkLocal c474M c474S 2) c474trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2519340750174) c474trrl c474trrr (by decide +kernel) c474trrl_closed c474trrr_closed
theorem c474tr_closed : every (GhostNGram.checkLocal c474M c474S 2) c474tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2520208972370) c474trl c474trr (by decide +kernel) c474trl_closed c474trr_closed
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 2) c474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1483204688101) c474tl c474tr (by decide +kernel) c474tl_closed c474tr_closed
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 1034853397
noncomputable def c475tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xaa94691ba892a51a46ea32ac8291ba82ab20a46ea24ac8291ba8000b1a46ea0aa90291ba892a40a46ea000046f11800000000060000045c918000000a45c532a90291ba8
noncomputable def c475tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xca0400039232812ab31bc6ea24acc6f1ba8cab31bc6ea0aa946f1ba892a51bc6ea32acc691ba82ab31a46ea24acc691ba8000b1bc6ea32a946f1ba8
noncomputable def c475tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3481413426088) c475tlll c475tllr
noncomputable def c475tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15578df3255255e37cc9015548df3255255237cc9565548df3255950014cc9549548d33240028006ca9000148de2540005e37895549400533255955234cc9
noncomputable def c475tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x549578de3955955e378e5549548de39559552378e5015578de39552552348e5565548d239559500148e5000a005239552500148e5015548d239405552378e5
noncomputable def c475tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1483204689097) c475tlrl c475tlrr
noncomputable def c475tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98710145) c475tll c475tlr
noncomputable def c475trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5494005251959500149462ab31a468c8aad029163a2ab51a458e805c8000a1a015548bb498002c5c950e01540000c08002800050e000b1bc5438aac8291a32
noncomputable def c475trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcab2000294a4a90291a5292a4000294b2a90000a5292b200029480555e37946549578de5195255237946565548d25180555237946565548de5195955e37946
noncomputable def c475trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1453127321926) c475trll c475trlr
noncomputable def c475trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x92b20a4557b2ac829155e92a40a4557b2a9029155e2ab20a4557a4acc691a52cab31a4694a4a94691a5292b20a4694b2ac8291a52caa51a46948aa9029155e
noncomputable def c475trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcab31bc5578000522e483caa51bc5578aacc6f155e92b31bc557b2acc69155e2aa51bc5578aacc69155e92a51a4557b2a9469155e92b31a4557a4a946f155e
noncomputable def c475trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732634355038) c475trrl c475trrr
noncomputable def c475tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3481342122578) c475trl c475trr
noncomputable def c475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22903180521) c475tl c475tr
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2f1bd237a4680052378c691052348ba2e48000), (unpackWindows 11 3 5 0x195664ac9559caa52548aa92b2a549402a80028000), c475t⟩
theorem c475tlll_closed : every (GhostNGram.checkLocal c475M c475S 2) c475tlll.values = true := by
  decide +kernel
theorem c475tllr_closed : every (GhostNGram.checkLocal c475M c475S 2) c475tllr.values = true := by
  decide +kernel
theorem c475tll_closed : every (GhostNGram.checkLocal c475M c475S 2) c475tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3481413426088) c475tlll c475tllr (by decide +kernel) c475tlll_closed c475tllr_closed
theorem c475tlrl_closed : every (GhostNGram.checkLocal c475M c475S 2) c475tlrl.values = true := by
  decide +kernel
theorem c475tlrr_closed : every (GhostNGram.checkLocal c475M c475S 2) c475tlrr.values = true := by
  decide +kernel
theorem c475tlr_closed : every (GhostNGram.checkLocal c475M c475S 2) c475tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1483204689097) c475tlrl c475tlrr (by decide +kernel) c475tlrl_closed c475tlrr_closed
theorem c475tl_closed : every (GhostNGram.checkLocal c475M c475S 2) c475tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98710145) c475tll c475tlr (by decide +kernel) c475tll_closed c475tlr_closed
theorem c475trll_closed : every (GhostNGram.checkLocal c475M c475S 2) c475trll.values = true := by
  decide +kernel
theorem c475trlr_closed : every (GhostNGram.checkLocal c475M c475S 2) c475trlr.values = true := by
  decide +kernel
theorem c475trl_closed : every (GhostNGram.checkLocal c475M c475S 2) c475trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1453127321926) c475trll c475trlr (by decide +kernel) c475trll_closed c475trlr_closed
theorem c475trrl_closed : every (GhostNGram.checkLocal c475M c475S 2) c475trrl.values = true := by
  decide +kernel
theorem c475trrr_closed : every (GhostNGram.checkLocal c475M c475S 2) c475trrr.values = true := by
  decide +kernel
theorem c475trr_closed : every (GhostNGram.checkLocal c475M c475S 2) c475trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732634355038) c475trrl c475trrr (by decide +kernel) c475trrl_closed c475trrr_closed
theorem c475tr_closed : every (GhostNGram.checkLocal c475M c475S 2) c475tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3481342122578) c475trl c475trr (by decide +kernel) c475trl_closed c475trr_closed
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 2) c475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22903180521) c475tl c475tr (by decide +kernel) c475tl_closed c475tr_closed
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 1098853397
noncomputable def c476t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccc0e3c3b0c2cc0bf02f30b00230f4f3d3cc40300330c3103c7c02
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c476t⟩
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 1) c476t.values = true := by
  decide +kernel
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 1162853397
noncomputable def c477tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2a64faa82aa0993eaa20ab824faa8baa0093eaa0aab824faa8baae093eaa0002824faa82aa0093eaa00003eaf18000000000600000264f1800000093d8520a8024faa8
noncomputable def c477tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32810001278ca060abbeafaa8baa0fabeaa0aabbeafaa8baaefabeaa0002beafaa82aa0fabeaa20aba64faa8baa0993eaa0aaba64faa8baae993eaa20a83eafaa8
noncomputable def c477tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244160584360) c477tlll c477tllr
noncomputable def c477tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5549f5bc1541527d6f055053132bc155d4004af040553132bc155d4c4caf040028006ba90154004af0400049f57950000c498a040003132795000157d5e555050012bc1
noncomputable def c477tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15527d5f7550549f57dd0154c4c9f7550531327dd55d4c4c9f7405500127dd54140049f7557555f5bc1015557d6f0550555f5bc1000a0049f7557500127dd
noncomputable def c477tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474593512385) c477tlrl c477tlrr
noncomputable def c477tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90059393) c477tll c477tlr
noncomputable def c477trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x55001283e5414004a0f805b800091a000a993d438002beaf50e000af6264680003d89302000a000143957555f57dd015557d5f7550555f57dd01540000c08002824f50e
noncomputable def c477trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2ea8000094a2aae0002528aa8000094a541557d60f957555f583e82a0000252950549f583e55d527d60f9575313283e0154c4ca0f9505313283e015527d60f805555f583e
noncomputable def c477trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474516035646) c477trll c477trlr
noncomputable def c477trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x20ab824f556baae093d55aea8024f5562aa0093d55a0a8024f5562aae093d558aabbd8994a82aef62652a0a83d8994abaae0002528aa83d8994abaa0f62652aeabbd8994a
noncomputable def c477trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbaaefabd55800049ec483baa0fabd558aabbeaf55682aefabd55aeaba64f5562aa0fabd558aaba64f55682a0993d55aea8264f55682ae993d55a0a83eaf556
noncomputable def c477trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732332094806) c477trrl c477trrr
noncomputable def c477tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2245059938634) c477trl c477trr
noncomputable def c477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474593511389) c477tl c477tr
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2afac9f562640049f57a64f049f27b1ec48000), (unpackWindows 11 3 5 0x1755e0ab9557baa10540aa82aea541402a80028000), c477t⟩
theorem c477tlll_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tlll.values = true := by
  decide +kernel
theorem c477tllr_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tllr.values = true := by
  decide +kernel
theorem c477tll_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244160584360) c477tlll c477tllr (by decide +kernel) c477tlll_closed c477tllr_closed
theorem c477tlrl_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tlrl.values = true := by
  decide +kernel
theorem c477tlrr_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tlrr.values = true := by
  decide +kernel
theorem c477tlr_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474593512385) c477tlrl c477tlrr (by decide +kernel) c477tlrl_closed c477tlrr_closed
theorem c477tl_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90059393) c477tll c477tlr (by decide +kernel) c477tll_closed c477tlr_closed
theorem c477trll_closed : every (GhostNGram.checkLocal c477M c477S 2) c477trll.values = true := by
  decide +kernel
theorem c477trlr_closed : every (GhostNGram.checkLocal c477M c477S 2) c477trlr.values = true := by
  decide +kernel
theorem c477trl_closed : every (GhostNGram.checkLocal c477M c477S 2) c477trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474516035646) c477trll c477trlr (by decide +kernel) c477trll_closed c477trlr_closed
theorem c477trrl_closed : every (GhostNGram.checkLocal c477M c477S 2) c477trrl.values = true := by
  decide +kernel
theorem c477trrr_closed : every (GhostNGram.checkLocal c477M c477S 2) c477trrr.values = true := by
  decide +kernel
theorem c477trr_closed : every (GhostNGram.checkLocal c477M c477S 2) c477trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732332094806) c477trrl c477trrr (by decide +kernel) c477trrl_closed c477trrr_closed
theorem c477tr_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2245059938634) c477trl c477trr (by decide +kernel) c477trl_closed c477trr_closed
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 2) c477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474593511389) c477tl c477tr (by decide +kernel) c477tl_closed c477tr_closed
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 1226853397
noncomputable def c478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc08f3dc00bc023cc40f100c00cc30c4c3d
noncomputable def c478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33c3833303cffc2c30bcc2cf08c0e
noncomputable def c478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c478tl c478tr
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c478t⟩
theorem c478tl_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tl.values = true := by
  decide +kernel
theorem c478tr_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tr.values = true := by
  decide +kernel
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 1) c478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c478tl c478tr (by decide +kernel) c478tl_closed c478tr_closed
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 1290853497
noncomputable def c479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf130c7c3103c4cfc00c303003f3cfc
noncomputable def c479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc0e303fc0230f7c3dc008c0e
noncomputable def c479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c479tl c479tr
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c479t⟩
theorem c479tl_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tl.values = true := by
  decide +kernel
theorem c479tr_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tr.values = true := by
  decide +kernel
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 1) c479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c479tl c479tr (by decide +kernel) c479tl_closed c479tr_closed
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 74853597
noncomputable def c480t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c00bc0230380f100c00fc30c4c3d
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c480t⟩
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 1) c480t.values = true := by
  decide +kernel
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 138853597
noncomputable def c481tllll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x9655200291ba82aa5200291ba89495200291ba82e55200291ba85655200291ba8000000522dda0000008de2dda000000a46f17940000000000180000000029179400000bc6f17945495200291ba8
noncomputable def c481tlllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x56552a46f1ba896552a46f1ba854952a46f1ba894952a46f1ba82e552a46f1ba85655900291ba89655900291ba85495900291ba89495900291ba82e55900291ba82aa5900291ba8
noncomputable def c481tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 794571643816) c481tllll c481tlllr
noncomputable def c481tllrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x2e552bc6f1ba856552bc6f1ba82aa59a46f1ba854952bc6f1ba894952bc6f1ba82e559a46f1ba856559a46f1ba8000b9a46f1ba854959a46f1ba894959a46f1ba896559a46f1ba8
noncomputable def c481tllrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0xaaa46f1bc8000aabc6f1bc896559bc6f1ba82aa59bc6f1ba8000aa00291bc894959bc6f1ba82e559bc6f1ba82aa52bc6f1ba8000b9bc6f1ba854959bc6f1ba856559bc6f1ba8
noncomputable def c481tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2644680813517736) c481tllrl c481tllrr
noncomputable def c481tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 750221876206504) c481tlll c481tllr
noncomputable def c481tlrll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0xcaa4a00014cc954a4a00014cc900008a46f16bd00008bc6f16bd92a4a00014cc90000505237ca9000058de37ca900000a45bb28100000bc5bb2810000500006ca900008002916bd
noncomputable def c481tlrlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0xcab2a05237cc954b2a05237cc954a4a05237cc90172a05237cc992b2a05237cc90155200014cc992a4a05237cc992b2a00014cc9cab2a00014cc954b2a00014cc9caa4a05237cc9
noncomputable def c481tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 25469156150473) c481tlrll c481tlrlr
noncomputable def c481tlrrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x92a4a000148e5caa4a000148e554b2a8de37cc9015528de37cc900005000148e50172a8de37cc992b2a8de37cc992a4a8de37cc9caa4a8de37cc954a4a8de37cc9cab2a8de37cc9
noncomputable def c481tlrrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x172a052378e592b2a052378e592a4a052378e5caa4a052378e554a4a052378e554b2a000148e501552000148e50172a000148e592b2a000148e5cab2a000148e500005052378e5
noncomputable def c481tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1489056571672805) c481tlrrl c481tlrrr
noncomputable def c481tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 23442017713353) c481tlrl c481tlrr
noncomputable def c481tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 12929) c481tll c481tlr
noncomputable def c481trlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x15528de378e5000aa0000030292b2a8de378e5cab2a8de378e554b2a8de378e5caa4a8de378e554a4a8de378e5000058de378e554b2a052378e501552052378e592a4a8de378e50172a8de378e5
noncomputable def c481trllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0xcab2a0001494654b2a0001494654a4a000149460172a0001494692b2a00014946000aabc6f193692a4a00014946000b900000a1a000aa00291936000aaa46f1936caa4a00014946
noncomputable def c481trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 21474837774) c481trlll c481trllr
noncomputable def c481trlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0xcaa4a8de3794654a4a8de3794654b2a05237946015520523794692a4a8de379460172a0523794692b2a0523794692a4a05237946caa4a0523794654a4a05237946cab2a05237946
noncomputable def c481trlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x2aa5200000a525495900000a522e55200000a525655200000a529655200000a52015528de379465495200000a5292b2a8de37946cab2a8de3794654b2a8de379469495200000a52
noncomputable def c481trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 25471536560454) c481trlrl c481trlrr
noncomputable def c481trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 23441931585862) c481trll c481trlr
noncomputable def c481trrll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x2aa520029155e000b90029155e2e5520029155e565520029155e965520029155e2aa5900000a52549520029155e2e55900000a525655900000a529655900000a52949520029155e
noncomputable def c481trrlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x96552a46f155e2aa52a46f155e94952a46f155e2e552a46f155e56552a46f155e965590029155e2aa590029155e949590029155e2e5590029155e565590029155e54952a46f155e
noncomputable def c481trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1488021487162718) c481trrll c481trrlr
noncomputable def c481trrrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x56552bc6f155e96552bc6f155e54952bc6f155e94952bc6f155e2e552bc6f155e56559a46f155e96559a46f155e54959a46f155e94959a46f155e2e559a46f155e2aa59a46f155e
noncomputable def c481trrrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x522f403000008de2f4032aa59bc6f155e000050522d56e000058de2d56e2e559bc6f155e56559bc6f155e000b9bc6f155e54959bc6f155e94959bc6f155e96559bc6f155e
noncomputable def c481trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 750222278858078) c481trrrl c481trrrr
noncomputable def c481trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 797327693150) c481trrl c481trrr
noncomputable def c481tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2613921391315538) c481trl c481trr
noncomputable def c481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3565896683714789) c481tl c481tr
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 4 5 0x8de370523700014bc6f1a46f1002918de2d0522d00000), (unpackWindows 24 4 5 0x2aa5996559565592e5599495954959000b92aa5296552565522e55294952549520155254b2acab2a92b2a0172a54a4acaa4a92a4a000aa0000500000), c481t⟩
theorem c481tllll_closed : every (GhostNGram.checkLocal c481M c481S 3) c481tllll.values = true := by
  decide +kernel
theorem c481tlllr_closed : every (GhostNGram.checkLocal c481M c481S 3) c481tlllr.values = true := by
  decide +kernel
theorem c481tlll_closed : every (GhostNGram.checkLocal c481M c481S 3) c481tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 794571643816) c481tllll c481tlllr (by decide +kernel) c481tllll_closed c481tlllr_closed
theorem c481tllrl_closed : every (GhostNGram.checkLocal c481M c481S 3) c481tllrl.values = true := by
  decide +kernel
theorem c481tllrr_closed : every (GhostNGram.checkLocal c481M c481S 3) c481tllrr.values = true := by
  decide +kernel
theorem c481tllr_closed : every (GhostNGram.checkLocal c481M c481S 3) c481tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2644680813517736) c481tllrl c481tllrr (by decide +kernel) c481tllrl_closed c481tllrr_closed
theorem c481tll_closed : every (GhostNGram.checkLocal c481M c481S 3) c481tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 750221876206504) c481tlll c481tllr (by decide +kernel) c481tlll_closed c481tllr_closed
theorem c481tlrll_closed : every (GhostNGram.checkLocal c481M c481S 3) c481tlrll.values = true := by
  decide +kernel
theorem c481tlrlr_closed : every (GhostNGram.checkLocal c481M c481S 3) c481tlrlr.values = true := by
  decide +kernel
theorem c481tlrl_closed : every (GhostNGram.checkLocal c481M c481S 3) c481tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 25469156150473) c481tlrll c481tlrlr (by decide +kernel) c481tlrll_closed c481tlrlr_closed
theorem c481tlrrl_closed : every (GhostNGram.checkLocal c481M c481S 3) c481tlrrl.values = true := by
  decide +kernel
theorem c481tlrrr_closed : every (GhostNGram.checkLocal c481M c481S 3) c481tlrrr.values = true := by
  decide +kernel
theorem c481tlrr_closed : every (GhostNGram.checkLocal c481M c481S 3) c481tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1489056571672805) c481tlrrl c481tlrrr (by decide +kernel) c481tlrrl_closed c481tlrrr_closed
theorem c481tlr_closed : every (GhostNGram.checkLocal c481M c481S 3) c481tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 23442017713353) c481tlrl c481tlrr (by decide +kernel) c481tlrl_closed c481tlrr_closed
theorem c481tl_closed : every (GhostNGram.checkLocal c481M c481S 3) c481tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 12929) c481tll c481tlr (by decide +kernel) c481tll_closed c481tlr_closed
theorem c481trlll_closed : every (GhostNGram.checkLocal c481M c481S 3) c481trlll.values = true := by
  decide +kernel
theorem c481trllr_closed : every (GhostNGram.checkLocal c481M c481S 3) c481trllr.values = true := by
  decide +kernel
theorem c481trll_closed : every (GhostNGram.checkLocal c481M c481S 3) c481trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 21474837774) c481trlll c481trllr (by decide +kernel) c481trlll_closed c481trllr_closed
theorem c481trlrl_closed : every (GhostNGram.checkLocal c481M c481S 3) c481trlrl.values = true := by
  decide +kernel
theorem c481trlrr_closed : every (GhostNGram.checkLocal c481M c481S 3) c481trlrr.values = true := by
  decide +kernel
theorem c481trlr_closed : every (GhostNGram.checkLocal c481M c481S 3) c481trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 25471536560454) c481trlrl c481trlrr (by decide +kernel) c481trlrl_closed c481trlrr_closed
theorem c481trl_closed : every (GhostNGram.checkLocal c481M c481S 3) c481trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 23441931585862) c481trll c481trlr (by decide +kernel) c481trll_closed c481trlr_closed
theorem c481trrll_closed : every (GhostNGram.checkLocal c481M c481S 3) c481trrll.values = true := by
  decide +kernel
theorem c481trrlr_closed : every (GhostNGram.checkLocal c481M c481S 3) c481trrlr.values = true := by
  decide +kernel
theorem c481trrl_closed : every (GhostNGram.checkLocal c481M c481S 3) c481trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1488021487162718) c481trrll c481trrlr (by decide +kernel) c481trrll_closed c481trrlr_closed
theorem c481trrrl_closed : every (GhostNGram.checkLocal c481M c481S 3) c481trrrl.values = true := by
  decide +kernel
theorem c481trrrr_closed : every (GhostNGram.checkLocal c481M c481S 3) c481trrrr.values = true := by
  decide +kernel
theorem c481trrr_closed : every (GhostNGram.checkLocal c481M c481S 3) c481trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 750222278858078) c481trrrl c481trrrr (by decide +kernel) c481trrrl_closed c481trrrr_closed
theorem c481trr_closed : every (GhostNGram.checkLocal c481M c481S 3) c481trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 797327693150) c481trrl c481trrr (by decide +kernel) c481trrl_closed c481trrr_closed
theorem c481tr_closed : every (GhostNGram.checkLocal c481M c481S 3) c481tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2613921391315538) c481trl c481trr (by decide +kernel) c481trl_closed c481trr_closed
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 3) c481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3565896683714789) c481tl c481tr (by decide +kernel) c481tl_closed c481tr_closed
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c482M : Machine 4 := unpackMachine4 202853597
noncomputable def c482tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x360a46ea0aac8291ba892b20a46ea32ac8291ba82aa40a46ea24a90291ba80000000060000046f118000000a45e532a90291ba8
noncomputable def c482tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5e23281cab31bc6ea00040291bb00000000ca04aacc6f1ba82aa51bc6ea24a946f1ba8caa51bc6ea24acc6f1ba8
noncomputable def c482tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 745479080) c482tlll c482tllr
noncomputable def c482tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15578df3240555237cc9549548df3255955237cc9565400533241b50014cc9000148df6840028006ca9549400533240860014cc9
noncomputable def c482tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x159552378e50218005239405552378e5549548de39559500148e5565578df32400280148e5549400523941b500148e5
noncomputable def c482tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1453139918025) c482tlrl c482tlrr
noncomputable def c482tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98793621) c482tll c482tlr
noncomputable def c482trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5654005251805c8000a1a00100a458f9525001494601540000c08002800050e549578de3955955e378e5000148de3b4002c6f150e
noncomputable def c482trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32a90000a52549578de5195955e3794692a400029495955237946021800525180555237946549548de5180555e37946
noncomputable def c482trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 117306378566) c482trll c482trlr
noncomputable def c482trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaac829155e2aa40a4557a4a9029155ecaa40a4557b6ac8000a524324000294a4ac8000a52cab200029490cc8000a52
noncomputable def c482trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x522f4032ab31bc557a4acc6f155ecab31bc557a4a946f155ecab20a4557800d829155e2aa51bc557b2a946f155e
noncomputable def c482trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2520208971102) c482trrl c482trrr
noncomputable def c482tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3756217338450) c482trl c482trr
noncomputable def c482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22915807461) c482tl c482tr
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2f1bd23700291bc41488000), (unpackWindows 15 3 5 0x6f2acc9592ab3954a4a9155202180da95952a4a015400200028000), c482t⟩
theorem c482tlll_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tlll.values = true := by
  decide +kernel
theorem c482tllr_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tllr.values = true := by
  decide +kernel
theorem c482tll_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 745479080) c482tlll c482tllr (by decide +kernel) c482tlll_closed c482tllr_closed
theorem c482tlrl_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tlrl.values = true := by
  decide +kernel
theorem c482tlrr_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tlrr.values = true := by
  decide +kernel
theorem c482tlr_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1453139918025) c482tlrl c482tlrr (by decide +kernel) c482tlrl_closed c482tlrr_closed
theorem c482tl_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98793621) c482tll c482tlr (by decide +kernel) c482tll_closed c482tlr_closed
theorem c482trll_closed : every (GhostNGram.checkLocal c482M c482S 2) c482trll.values = true := by
  decide +kernel
theorem c482trlr_closed : every (GhostNGram.checkLocal c482M c482S 2) c482trlr.values = true := by
  decide +kernel
theorem c482trl_closed : every (GhostNGram.checkLocal c482M c482S 2) c482trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 117306378566) c482trll c482trlr (by decide +kernel) c482trll_closed c482trlr_closed
theorem c482trrl_closed : every (GhostNGram.checkLocal c482M c482S 2) c482trrl.values = true := by
  decide +kernel
theorem c482trrr_closed : every (GhostNGram.checkLocal c482M c482S 2) c482trrr.values = true := by
  decide +kernel
theorem c482trr_closed : every (GhostNGram.checkLocal c482M c482S 2) c482trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2520208971102) c482trrl c482trrr (by decide +kernel) c482trrl_closed c482trrr_closed
theorem c482tr_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3756217338450) c482trl c482trr (by decide +kernel) c482trl_closed c482trr_closed
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 2) c482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22915807461) c482tl c482tr (by decide +kernel) c482tl_closed c482tr_closed
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 394853597
noncomputable def c483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300203c4c3d3cf4c3100c033003f0f31
noncomputable def c483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff08c0e3c3bcc2cc0bf02c30b3c2
noncomputable def c483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c483tl c483tr
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c483t⟩
theorem c483tl_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tl.values = true := by
  decide +kernel
theorem c483tr_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tr.values = true := by
  decide +kernel
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c483tl c483tr (by decide +kernel) c483tl_closed c483tr_closed
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 458853597
noncomputable def c484tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xad93eaa0aa8364faa82aae093eaa20ab824faa8baae093eaa0aa8024faa882a0093eaa0000370f180000000006000003eaf1800000093da52ea8024faa8
noncomputable def c484tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbaaefabeaa00000003281baa0fabeaa0aabbeafaa882aefabeaa0002beafaa82aa0fabeaa20abb64faa8baa0d93eaa0aabb64faa8baaed93eaa20a83eafaa8
noncomputable def c484tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244177361576) c484tlll c484tllr
noncomputable def c484tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x55d4f6caf0405549f5bc155d4004af040553db2bc15414f6caf040003db8795000a001aea400049f57950001878ca040003da8281000157d5e555050012bc1
noncomputable def c484tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15753db27dd015527d5f7557500127dd0154f6c9f755053db27dd55d557d6f0400280127dd55d527d6f0405555f5bc1541557d6f0550500127dd
noncomputable def c484tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1444528741313) c484tlrl c484tlrr
noncomputable def c484tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90059393) c484tll c484tlr
noncomputable def c484trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5414004a0f9575001283e000adc3d43805b800091a000b27b70880550000302000a000143950555f57dd55d527d5f7405555f57dd55d557d5f74002beaf50e
noncomputable def c484trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x82ae000252aeab800094a0154f6e20fa0a8000094abaa0000252805555f583e541557d60f950549f583e55d4f6ca0f805549f583e55d527d60f957555f583e
noncomputable def c484trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1444515883070) c484trll c484trlr
noncomputable def c484trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2aa0d93d55a0a8364f5562aae093d55a0ab824f556baae093d558aa8024f55682a0093d55a0abc9ed94abaa127b6528aabc9ed94abaaf27b652aea8024f556
noncomputable def c484trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaa849ed962000127b500caabbeaf55682aefabd55aeabbeaf5562aa0fabd55a0a83eaf5562aaed93d55a0abb64f556baaed93d55aea83eaf556
noncomputable def c484trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3206250034518) c484trrl c484trrr
noncomputable def c484tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244197931338) c484trl c484trr
noncomputable def c484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1444528740317) c484tl c484tr
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xf6e2afac9f57b640049b87beaf6c9e093e4f68000), (unpackWindows 11 3 5 0x1755e0ab9557baa10540aa82aea541402a80028000), c484t⟩
theorem c484tlll_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tlll.values = true := by
  decide +kernel
theorem c484tllr_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tllr.values = true := by
  decide +kernel
theorem c484tll_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244177361576) c484tlll c484tllr (by decide +kernel) c484tlll_closed c484tllr_closed
theorem c484tlrl_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tlrl.values = true := by
  decide +kernel
theorem c484tlrr_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tlrr.values = true := by
  decide +kernel
theorem c484tlr_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1444528741313) c484tlrl c484tlrr (by decide +kernel) c484tlrl_closed c484tlrr_closed
theorem c484tl_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90059393) c484tll c484tlr (by decide +kernel) c484tll_closed c484tlr_closed
theorem c484trll_closed : every (GhostNGram.checkLocal c484M c484S 2) c484trll.values = true := by
  decide +kernel
theorem c484trlr_closed : every (GhostNGram.checkLocal c484M c484S 2) c484trlr.values = true := by
  decide +kernel
theorem c484trl_closed : every (GhostNGram.checkLocal c484M c484S 2) c484trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1444515883070) c484trll c484trlr (by decide +kernel) c484trll_closed c484trlr_closed
theorem c484trrl_closed : every (GhostNGram.checkLocal c484M c484S 2) c484trrl.values = true := by
  decide +kernel
theorem c484trrr_closed : every (GhostNGram.checkLocal c484M c484S 2) c484trrr.values = true := by
  decide +kernel
theorem c484trr_closed : every (GhostNGram.checkLocal c484M c484S 2) c484trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3206250034518) c484trrl c484trrr (by decide +kernel) c484trrl_closed c484trrr_closed
theorem c484tr_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244197931338) c484trl c484trr (by decide +kernel) c484trl_closed c484trr_closed
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 2) c484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1444528740317) c484tl c484tr (by decide +kernel) c484tl_closed c484tr_closed
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 522853597
noncomputable def c485tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2a24faa82aa0893eaa20ab824faa8baa0093eaa0aab824faa8baae093eaa0002824faa82aa0093eaa00003eaf18000000000600000224f1800000093da520a8024faa8
noncomputable def c485tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32810001278ca060abbeafaa8baa0fabeaa0aabbeafaa8baaefabeaa0002beafaa82aa0fabeaa20aba24faa8baa0893eaa0aaba24faa8baae893eaa20a83eafaa8
noncomputable def c485tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244156390056) c485tlll c485tllr
noncomputable def c485tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5549f5bc1541527d6f055053512bc155d4004af040553512bc155d4d44af040028006ba90154004af0400049f57950000d418a040003512795000157d5e555050012bc1
noncomputable def c485tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15527d5f7550549f57dd0154d449f7550535127dd55d4d449f7405500127dd54140049f7557555f5bc1015557d6f0550555f5bc1000a0049f7557500127dd
noncomputable def c485tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474593512385) c485tlrl c485tlrr
noncomputable def c485tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90059393) c485tll c485tlr
noncomputable def c485trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x55001283e5414004a0f805b800091a000a893d438002beaf50e000af6a24680003da8302000a000143957555f57dd015557d5f7550555f57dd01540000c08002824f50e
noncomputable def c485trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2ea8000094a2aae0002528aa8000094a541557d60f957555f583e82a0000252950549f583e55d527d60f9575351283e0154d44a0f9505351283e015527d60f805555f583e
noncomputable def c485trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474516035646) c485trll c485trlr
noncomputable def c485trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x20ab824f556baae093d55aea8024f5562aa0093d55a0a8024f5562aae093d558aabbda894a82aef6a252a0a83da894abaae0002528aa83da894abaa0f6a252aeabbda894a
noncomputable def c485trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbaaefabd55800049ed403baa0fabd558aabbeaf55682aefabd55aeaba24f5562aa0fabd558aaba24f55682a0893d55aea8224f55682ae893d55a0a83eaf556
noncomputable def c485trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732327900502) c485trrl c485trrr
noncomputable def c485tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2245059938634) c485trl c485trr
noncomputable def c485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474593511389) c485tl c485tr
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2afac9f56a240049f57a24f049f27b5ed40000), (unpackWindows 11 3 5 0x1755e0ab9557baa10540aa82aea541402a80028000), c485t⟩
theorem c485tlll_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tlll.values = true := by
  decide +kernel
theorem c485tllr_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tllr.values = true := by
  decide +kernel
theorem c485tll_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244156390056) c485tlll c485tllr (by decide +kernel) c485tlll_closed c485tllr_closed
theorem c485tlrl_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tlrl.values = true := by
  decide +kernel
theorem c485tlrr_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tlrr.values = true := by
  decide +kernel
theorem c485tlr_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474593512385) c485tlrl c485tlrr (by decide +kernel) c485tlrl_closed c485tlrr_closed
theorem c485tl_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90059393) c485tll c485tlr (by decide +kernel) c485tll_closed c485tlr_closed
theorem c485trll_closed : every (GhostNGram.checkLocal c485M c485S 2) c485trll.values = true := by
  decide +kernel
theorem c485trlr_closed : every (GhostNGram.checkLocal c485M c485S 2) c485trlr.values = true := by
  decide +kernel
theorem c485trl_closed : every (GhostNGram.checkLocal c485M c485S 2) c485trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474516035646) c485trll c485trlr (by decide +kernel) c485trll_closed c485trlr_closed
theorem c485trrl_closed : every (GhostNGram.checkLocal c485M c485S 2) c485trrl.values = true := by
  decide +kernel
theorem c485trrr_closed : every (GhostNGram.checkLocal c485M c485S 2) c485trrr.values = true := by
  decide +kernel
theorem c485trr_closed : every (GhostNGram.checkLocal c485M c485S 2) c485trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732327900502) c485trrl c485trrr (by decide +kernel) c485trrl_closed c485trrr_closed
theorem c485tr_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2245059938634) c485trl c485trr (by decide +kernel) c485trl_closed c485trr_closed
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 2) c485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474593511389) c485tl c485tr (by decide +kernel) c485tl_closed c485tr_closed
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 586853597
noncomputable def c486tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc08f3dc00bc023cc40f100c00fc30c4c3d
noncomputable def c486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33c380030c0ffc2c30bcc2cf08c0e
noncomputable def c486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c486tl c486tr
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c486t⟩
theorem c486tl_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tl.values = true := by
  decide +kernel
theorem c486tr_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tr.values = true := by
  decide +kernel
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 1) c486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c486tl c486tr (by decide +kernel) c486tl_closed c486tr_closed
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 778853597
noncomputable def c487t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30383f33ff7002f0080f130f43fc00c00fc30c4cfd
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c487t⟩
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  decide +kernel
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 842853597
noncomputable def c488tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x24ac8291ba892a40a46ea32a90291ba82ab20a46ea000002917940000000060000046f118000011bec600aa90291ba8
noncomputable def c488tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x328192b31bc6ea32acc6f1ba800120a46ec32a946f1ba8000b1bc6ea0aa946f1ba892a51bc6ea0aacc6f1ba8
noncomputable def c488tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3482281647016) c488tlll c488tllr
noncomputable def c488tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15255237cc9565400533240960014cc9015548df3240028006ca900017d8ca040005e37895000148df6955250014cc9
noncomputable def c488tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x152552378e55654005239409600148e5015548de39400280148e5015578df3255255e37cc9565578df32552500148e5
noncomputable def c488tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1483192106185) c488tlrl c488tlrr
noncomputable def c488tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98710145) c488tll c488tlr
noncomputable def c488trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4829163e000b1bc5438002c6fb50e017200028680550000302015578de3955255e378e5565578de394002800050e
noncomputable def c488trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x24a90000a52015578de5195255e37946565578de5195255237946565400525180960014946015548de5195955237946
noncomputable def c488trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1453041207622) c488trll c488trlr
noncomputable def c488trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x24ac829155e92a40a4557b2a9029155e2ab20a455792cc8000a524b24000294a4ac8000a52cab20002948aa9029155e
noncomputable def c488trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x522f483cab31bc5578055523796e015578de5b8aacc6f155e2aa51bc557a4a946f155ecaa51bc557a4acc6f155e
noncomputable def c488trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3482281645406) c488trrl c488trrr
noncomputable def c488tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3481339431506) c488trl c488trr
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1483192105189) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x11beef1bd23700291bc41488000), (unpackWindows 13 3 5 0x655992b255672a949522aa404b15952a4a015400240028000), c488t⟩
theorem c488tlll_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tlll.values = true := by
  decide +kernel
theorem c488tllr_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tllr.values = true := by
  decide +kernel
theorem c488tll_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3482281647016) c488tlll c488tllr (by decide +kernel) c488tlll_closed c488tllr_closed
theorem c488tlrl_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tlrl.values = true := by
  decide +kernel
theorem c488tlrr_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tlrr.values = true := by
  decide +kernel
theorem c488tlr_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1483192106185) c488tlrl c488tlrr (by decide +kernel) c488tlrl_closed c488tlrr_closed
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98710145) c488tll c488tlr (by decide +kernel) c488tll_closed c488tlr_closed
theorem c488trll_closed : every (GhostNGram.checkLocal c488M c488S 2) c488trll.values = true := by
  decide +kernel
theorem c488trlr_closed : every (GhostNGram.checkLocal c488M c488S 2) c488trlr.values = true := by
  decide +kernel
theorem c488trl_closed : every (GhostNGram.checkLocal c488M c488S 2) c488trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1453041207622) c488trll c488trlr (by decide +kernel) c488trll_closed c488trlr_closed
theorem c488trrl_closed : every (GhostNGram.checkLocal c488M c488S 2) c488trrl.values = true := by
  decide +kernel
theorem c488trrr_closed : every (GhostNGram.checkLocal c488M c488S 2) c488trrr.values = true := by
  decide +kernel
theorem c488trr_closed : every (GhostNGram.checkLocal c488M c488S 2) c488trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3482281645406) c488trrl c488trrr (by decide +kernel) c488trrl_closed c488trrr_closed
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3481339431506) c488trl c488trr (by decide +kernel) c488trl_closed c488trr_closed
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 2) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1483192105189) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 1034853597
noncomputable def c489tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x24ac8291ba892a40a46ea32a90291ba82ab20a46ea000002917940000000060000045e918000011bc4600aa90291ba8
noncomputable def c489tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x328192b31bc6ea32acc6f1ba82ab40a46ec32a946f1ba8000b1bc6ea0aa946f1ba892a51bc6ea0aacc6f1ba8
noncomputable def c489tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3482281647016) c489tlll c489tllr
noncomputable def c489tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15955237cc9569800533240555237cc9549548df3255250014cc90001788ca040005e37895000a001b2a55950014cc9
noncomputable def c489tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x159552378e55698005239405552378e5549548de39552500148e5549578df3255955e37cc9000a005239559500148e5
noncomputable def c489tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22915808457) c489tlrl c489tlrr
noncomputable def c489tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 64107137) c489tll c489tlr
noncomputable def c489trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x55522fd26000b17a5438002c6f150e017200028680550000302549578de3955955e378e5015548df3a4002800050e
noncomputable def c489trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15955e37946565548de5180555e37946549578de5180555237946549400525195950014946569800525195255237946
noncomputable def c489trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733636793918) c489trll c489trlr
noncomputable def c489trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaac829155e2aa40a4557a4a9029155ecaa40a4557b2ac8000a52caa4000294b4c90000a5292b2000294b4cc8000a52
noncomputable def c489trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x148bd20e4acc6f155ecab31bc557b2a946f155ecab20a45578aa946f155e92a51bc5578aacc6f155e
noncomputable def c489trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2520208971102) c489trrl c489trrr
noncomputable def c489tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2519266757202) c489trl c489trr
noncomputable def c489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22915807461) c489tl c489tr
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbc6f48dc00a46f1052348be2f48000), (unpackWindows 13 3 5 0x155acab32564aace55292a455495a62b2a549402a80028000), c489t⟩
theorem c489tlll_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tlll.values = true := by
  decide +kernel
theorem c489tllr_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tllr.values = true := by
  decide +kernel
theorem c489tll_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3482281647016) c489tlll c489tllr (by decide +kernel) c489tlll_closed c489tllr_closed
theorem c489tlrl_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tlrl.values = true := by
  decide +kernel
theorem c489tlrr_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tlrr.values = true := by
  decide +kernel
theorem c489tlr_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22915808457) c489tlrl c489tlrr (by decide +kernel) c489tlrl_closed c489tlrr_closed
theorem c489tl_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 64107137) c489tll c489tlr (by decide +kernel) c489tll_closed c489tlr_closed
theorem c489trll_closed : every (GhostNGram.checkLocal c489M c489S 2) c489trll.values = true := by
  decide +kernel
theorem c489trlr_closed : every (GhostNGram.checkLocal c489M c489S 2) c489trlr.values = true := by
  decide +kernel
theorem c489trl_closed : every (GhostNGram.checkLocal c489M c489S 2) c489trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733636793918) c489trll c489trlr (by decide +kernel) c489trll_closed c489trlr_closed
theorem c489trrl_closed : every (GhostNGram.checkLocal c489M c489S 2) c489trrl.values = true := by
  decide +kernel
theorem c489trrr_closed : every (GhostNGram.checkLocal c489M c489S 2) c489trrr.values = true := by
  decide +kernel
theorem c489trr_closed : every (GhostNGram.checkLocal c489M c489S 2) c489trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2520208971102) c489trrl c489trrr (by decide +kernel) c489trrl_closed c489trrr_closed
theorem c489tr_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2519266757202) c489trl c489trr (by decide +kernel) c489trl_closed c489trr_closed
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 2) c489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22915807461) c489tl c489tr (by decide +kernel) c489tl_closed c489tr_closed
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 1098853597
noncomputable def c490tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32a946f1ba8d3251bc6ea34cc8291ba892b20a46ea32ac8291ba892a51bc6ea32a90291ba8d3240a46ea000046f179400000000600000029179492a40a46ea005c8291ba8
noncomputable def c490tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x15950014cc9665400533259250014cc9000a001b2a55250014cc92e54005332405d46f1bb00000000ca074ccc6f1ba892b31bc6ea32acc6f1ba801740a46ec000045e9281
noncomputable def c490tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24904670120) c490tlll c490tllr
noncomputable def c490tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xba65e37cc9000a00523955955e37cc9649578df324b955e37cc9665578df3259955237cc92e9948df324b955237cc9549548df3259255237cc9565548df3255255e37cc9
noncomputable def c490tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xba652378e5000b78de39559552378e5649548de394b9552378e5665548de394ba600148e5000b48de39559500148e564940052394b9500148e56654005239552552378e5
noncomputable def c490tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1453041207525) c490tlrl c490tlrr
noncomputable def c490tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 800474614985) c490tll c490tlr
noncomputable def c490trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2de2fd2601740a458f805c8000a1a01540000c08002800050e000b48bf498ba65e378e5000b48df3a55955e378e5649578de394b955e378e5665578de394002de37ce9
noncomputable def c490trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xba65237946549578de5195955237946649548de518b955237946665548de51999500149462e980052518b950014946549400525199250014946565400525195255237946
noncomputable def c490trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 25038886462) c490trll c490trlr
noncomputable def c490trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32a9029155ed3240a4557b4cc8000a5292b2000294b2ac8000a5292a40a4557a4a90000a52caa400029499955e379462e5578de5195955e379462e9978de51b4c90000a52
noncomputable def c490trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x148bd20c0005e2f48392b31bc557b2acc6f155ed3331bc557b2a946f155ed3251bc557b4cc829155e92b20a4557b2ac829155e92a51bc557805cc6f155e
noncomputable def c490trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24832972126) c490trrl c490trrr
noncomputable def c490tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1728017824070) c490trl c490trr
noncomputable def c490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1453139917029) c490tl c490tr
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbc6f48dc00a46f1052378be9178000), (unpackWindows 16 3 5 0x175a6672acc9590173a64b2a949522e98cca9595172a6494a9280028000), c490t⟩
theorem c490tlll_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tlll.values = true := by
  decide +kernel
theorem c490tllr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tllr.values = true := by
  decide +kernel
theorem c490tll_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24904670120) c490tlll c490tllr (by decide +kernel) c490tlll_closed c490tllr_closed
theorem c490tlrl_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tlrl.values = true := by
  decide +kernel
theorem c490tlrr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tlrr.values = true := by
  decide +kernel
theorem c490tlr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1453041207525) c490tlrl c490tlrr (by decide +kernel) c490tlrl_closed c490tlrr_closed
theorem c490tl_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 800474614985) c490tll c490tlr (by decide +kernel) c490tll_closed c490tlr_closed
theorem c490trll_closed : every (GhostNGram.checkLocal c490M c490S 2) c490trll.values = true := by
  decide +kernel
theorem c490trlr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490trlr.values = true := by
  decide +kernel
theorem c490trl_closed : every (GhostNGram.checkLocal c490M c490S 2) c490trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 25038886462) c490trll c490trlr (by decide +kernel) c490trll_closed c490trlr_closed
theorem c490trrl_closed : every (GhostNGram.checkLocal c490M c490S 2) c490trrl.values = true := by
  decide +kernel
theorem c490trrr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490trrr.values = true := by
  decide +kernel
theorem c490trr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24832972126) c490trrl c490trrr (by decide +kernel) c490trrl_closed c490trrr_closed
theorem c490tr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1728017824070) c490trl c490trr (by decide +kernel) c490trl_closed c490trr_closed
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 2) c490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1453139917029) c490tl c490tr (by decide +kernel) c490tl_closed c490tr_closed
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 1162853597
noncomputable def c491tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2a64faa82aa0993eaa20ab824faa8baa0093eaa0aab824faa8baae093eaa0002824faa82aa0093eaa00003eaf18000000000600000264f1800000093da520a8024faa8
noncomputable def c491tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32810001278ca060abbeafaa8baa0fabeaa0aabbeafaa8baaefabeaa0002beafaa82aa0fabeaa20aba64faa8baa0993eaa0aaba64faa8baae993eaa20a83eafaa8
noncomputable def c491tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244160584360) c491tlll c491tllr
noncomputable def c491tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5549f5bc1541527d6f055053532bc155d4004af040553532bc155d4d4caf040028006ba90154004af0400049f57950000d498a040003532795000157d5e555050012bc1
noncomputable def c491tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15527d5f7550549f57dd0154d4c9f7550535327dd55d4d4c9f7405500127dd54140049f7557555f5bc1015557d6f0550555f5bc1000a0049f7557500127dd
noncomputable def c491tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474593512385) c491tlrl c491tlrr
noncomputable def c491tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90059393) c491tll c491tlr
noncomputable def c491trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x55001283e5414004a0f805b800091a000a993d438002beaf50e000af6a64680003da9302000a000143957555f57dd015557d5f7550555f57dd01540000c08002824f50e
noncomputable def c491trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2ea8000094a2aae0002528aa8000094a541557d60f957555f583e82a0000252950549f583e55d527d60f9575353283e0154d4ca0f9505353283e015527d60f805555f583e
noncomputable def c491trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474516035646) c491trll c491trlr
noncomputable def c491trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x20ab824f556baae093d55aea8024f5562aa0093d55a0a8024f5562aae093d558aabbda994a82aef6a652a0a83da994abaae0002528aa83da994abaa0f6a652aeabbda994a
noncomputable def c491trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbaaefabd55800049ed483baa0fabd558aabbeaf55682aefabd55aeaba64f5562aa0fabd558aaba64f55682a0993d55aea8264f55682ae993d55a0a83eaf556
noncomputable def c491trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732332094806) c491trrl c491trrr
noncomputable def c491tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2245059938634) c491trl c491trr
noncomputable def c491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474593511389) c491tl c491tr
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2afac9f56a640049f57a64f049f27b5ed48000), (unpackWindows 11 3 5 0x1755e0ab9557baa10540aa82aea541402a80028000), c491t⟩
theorem c491tlll_closed : every (GhostNGram.checkLocal c491M c491S 2) c491tlll.values = true := by
  decide +kernel
theorem c491tllr_closed : every (GhostNGram.checkLocal c491M c491S 2) c491tllr.values = true := by
  decide +kernel
theorem c491tll_closed : every (GhostNGram.checkLocal c491M c491S 2) c491tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244160584360) c491tlll c491tllr (by decide +kernel) c491tlll_closed c491tllr_closed
theorem c491tlrl_closed : every (GhostNGram.checkLocal c491M c491S 2) c491tlrl.values = true := by
  decide +kernel
theorem c491tlrr_closed : every (GhostNGram.checkLocal c491M c491S 2) c491tlrr.values = true := by
  decide +kernel
theorem c491tlr_closed : every (GhostNGram.checkLocal c491M c491S 2) c491tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474593512385) c491tlrl c491tlrr (by decide +kernel) c491tlrl_closed c491tlrr_closed
theorem c491tl_closed : every (GhostNGram.checkLocal c491M c491S 2) c491tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90059393) c491tll c491tlr (by decide +kernel) c491tll_closed c491tlr_closed
theorem c491trll_closed : every (GhostNGram.checkLocal c491M c491S 2) c491trll.values = true := by
  decide +kernel
theorem c491trlr_closed : every (GhostNGram.checkLocal c491M c491S 2) c491trlr.values = true := by
  decide +kernel
theorem c491trl_closed : every (GhostNGram.checkLocal c491M c491S 2) c491trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474516035646) c491trll c491trlr (by decide +kernel) c491trll_closed c491trlr_closed
theorem c491trrl_closed : every (GhostNGram.checkLocal c491M c491S 2) c491trrl.values = true := by
  decide +kernel
theorem c491trrr_closed : every (GhostNGram.checkLocal c491M c491S 2) c491trrr.values = true := by
  decide +kernel
theorem c491trr_closed : every (GhostNGram.checkLocal c491M c491S 2) c491trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732332094806) c491trrl c491trrr (by decide +kernel) c491trrl_closed c491trrr_closed
theorem c491tr_closed : every (GhostNGram.checkLocal c491M c491S 2) c491tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2245059938634) c491trl c491trr (by decide +kernel) c491trl_closed c491trr_closed
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 2) c491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474593511389) c491tl c491tr (by decide +kernel) c491tl_closed c491tr_closed
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 1226853597
noncomputable def c492t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c00bc0230380f100c00fc30c4c3d
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c492t⟩
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 1) c492t.values = true := by
  decide +kernel
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 1290877237
noncomputable def c493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc00bc0230380f100c000c30c4c3d
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c493t⟩
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 1) c493t.values = true := by
  decide +kernel
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 1290877337
noncomputable def c494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc00bc0230380f100c000c30c4c3d
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c494t⟩
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 1) c494t.values = true := by
  decide +kernel
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 1290877457
noncomputable def c495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc00bc0230380f100c003c30c4c3d
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c495t⟩
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 1) c495t.values = true := by
  decide +kernel
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 1290877557
noncomputable def c496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc00bc0230380f100c003c30c4c3d
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c496t⟩
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 1) c496t.values = true := by
  decide +kernel
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 2954877217
noncomputable def c497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d00f4c3d0cf4f3100c033030c40f1
noncomputable def c497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3038f0e030f0c2f00b302fc0bcc2
noncomputable def c497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c497tl c497tr
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c497t⟩
theorem c497tl_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tl.values = true := by
  decide +kernel
theorem c497tr_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tr.values = true := by
  decide +kernel
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 1) c497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c497tl c497tr (by decide +kernel) c497tl_closed c497tr_closed
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 3594877217
noncomputable def c498tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x700148b50000dddda540028006ca90000d48ca055ccddbbba80000000ca0400047e3281000b76eeea15c951bbba8573346eeea0000523f180000000006000005da9180000b46eeea15c95dbbba8
noncomputable def c498tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1540000c08002800050e92b8ddddb972ae00146e52ab8ddddb972ae37776e52ab80051b972ae3777cc9000a0051b94aae3777cc992b800533272ae0014cc992b8dddf3264ae00146e5
noncomputable def c498tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733902621897) c498tll c498tlr
noncomputable def c498trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x573346ed5795c95dbb55e57320002948aae0014946572400029495c951bb55e92b8ddde4db2ae00149362ab8ddde4d80556eede26000b48fd43805c8000a1a92b800524db2ae3777936
noncomputable def c498trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xe495bbb77cf9956eeddf3e6540a377cc055028ddf3e4940a377cc0556eeddf300000a35c5c0550291e7e0001bbb520f9256eede6ee4940a379bb995028de6ee655bbb79b80000291fbb
noncomputable def c498tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1498102347102) c498trl c498trr
noncomputable def c498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 769299726) c498tl c498tr
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x291fddbba376dddc00a0291ddda0a36ed48000), (unpackWindows 10 3 5 0x32ae495c2ab8ae655c9732ae49402a80028000), c498t⟩
theorem c498tll_closed : every (GhostNGram.checkLocal c498M c498S 2) c498tll.values = true := by
  decide +kernel
theorem c498tlr_closed : every (GhostNGram.checkLocal c498M c498S 2) c498tlr.values = true := by
  decide +kernel
theorem c498tl_closed : every (GhostNGram.checkLocal c498M c498S 2) c498tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733902621897) c498tll c498tlr (by decide +kernel) c498tll_closed c498tlr_closed
theorem c498trl_closed : every (GhostNGram.checkLocal c498M c498S 2) c498trl.values = true := by
  decide +kernel
theorem c498trr_closed : every (GhostNGram.checkLocal c498M c498S 2) c498trr.values = true := by
  decide +kernel
theorem c498tr_closed : every (GhostNGram.checkLocal c498M c498S 2) c498tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1498102347102) c498trl c498trr (by decide +kernel) c498trl_closed c498trr_closed
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 2) c498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 769299726) c498tl c498tr (by decide +kernel) c498tl_closed c498tr_closed
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 4234877217
noncomputable def c499tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc008c023cf4c3d0cf400203c43313cc403100c033030c403d
noncomputable def c499tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c0cf0c3800e3038f0e33080c2c308f020c0b302fc0bcc2
noncomputable def c499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c499tl c499tr
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c499t⟩
theorem c499tl_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tl.values = true := by
  decide +kernel
theorem c499tr_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tr.values = true := by
  decide +kernel
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 1) c499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c499tl c499tr (by decide +kernel) c499tl_closed c499tr_closed
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 4874877217
noncomputable def c500tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2ab4004af040028006ba9001c004af0400037a32810000000ca0400035232810000dcd5a555a855b9aa856af26e6aa0002d5b9aa8000b26e6aa00000000180000156a460000049bd18056a126e6aa15abd5b9aa8
noncomputable def c500tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2d5a950e01540000c08002800050e82b4dcd5b76ead00126dd2ab4dcd5b76ead37356dd2ab40049b7400280126dd001c0049b760ad3735bc1bab4004af04aad3735bc1bab4dcd6f060ad00126dd
noncomputable def c500tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2245462666177) c500tll c500tlr
noncomputable def c500trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x15abc9b955656ae00025295a849b955656a0000252aead373583603a000025280eb800094a2ab4dcd60da0ad0012836bab4004a0d80070012836016e000246805566add262ab4004a0da0ad3735836
noncomputable def c500trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x357566adceb01559ab73af50566adcebd41409373ac000024debb015409373af575024dceb00019ab520f57566add66015409375db575024dd6656af56e555b505024dd66d4159ab7598000024d717
noncomputable def c500tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1488296056150) c500trl c500trr
noncomputable def c500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 748410126) c500tl c500tr
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x49bdab7326e5b9a8012cd5a0936ad48000), (unpackWindows 11 3 5 0x1756a0ad155a56aead400076aead41402a80028000), c500t⟩
theorem c500tll_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tll.values = true := by
  decide +kernel
theorem c500tlr_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tlr.values = true := by
  decide +kernel
theorem c500tl_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2245462666177) c500tll c500tlr (by decide +kernel) c500tll_closed c500tlr_closed
theorem c500trl_closed : every (GhostNGram.checkLocal c500M c500S 2) c500trl.values = true := by
  decide +kernel
theorem c500trr_closed : every (GhostNGram.checkLocal c500M c500S 2) c500trr.values = true := by
  decide +kernel
theorem c500tr_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1488296056150) c500trl c500trr (by decide +kernel) c500trl_closed c500trr_closed
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 2) c500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 748410126) c500tl c500tr (by decide +kernel) c500tl_closed c500tr_closed
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 5194877217
noncomputable def c501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc0e000c00f30f700200c0c3103c7c02
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c501t⟩
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  decide +kernel
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 5514877217
noncomputable def c502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc0e000c00f30f700200c0c3103c7c02
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c502t⟩
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 1) c502t.values = true := by
  decide +kernel
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 7690877217
noncomputable def c503t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cc0e3c3b0c2cc0bf02f30b00230f4f3d3cc40300cc0c3103c7c02
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c503t⟩
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 1) c503t.values = true := by
  decide +kernel
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 9354877217
noncomputable def c504tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc008c3d0cf4f3d0cc4f3100c033030c40f1
noncomputable def c504tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3038f0e030ccc2cc0bf02c30bcc2
noncomputable def c504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c504tl c504tr
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c504t⟩
theorem c504tl_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tl.values = true := by
  decide +kernel
theorem c504tr_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tr.values = true := by
  decide +kernel
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 1) c504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c504tl c504tr (by decide +kernel) c504tl_closed c504tr_closed
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c505M : Machine 4 := unpackMachine4 9994877217
noncomputable def c505tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca04002d5b9aa856a156e6aa15abd5b9aa8000b26e6aa15a849b9aa80000000060000055a91800001c6a46015abc9b9aa8
noncomputable def c505tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20ad49b2bc182b4004af06ead0012bc12ab526caf040028006ba9000126b8a040003735695000126f1a54aad0012bc1
noncomputable def c505tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 55718529) c505tlll c505tllr
noncomputable def c505tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20ad49b26dd82b40049b76ead00126dd2ab526c9b7400280126dd2ab4dcd6f060ad3735bc1bab4dcd6f04aad00126dd
noncomputable def c505tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5566add26000b56a5438002f1a950e016e000246805500003022ab4dcd5b760ad37356ddbab4dcd5b74002800050e
noncomputable def c505tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3207612540637) c505tlrl c505tlrr
noncomputable def c505tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3207612541889) c505tll c505tlr
noncomputable def c505trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xad9378eaead37358362ab526f20d8002824de3abab526ca0d8aad373583682b4004a0daead001283682b526ca0da0ad3735836
noncomputable def c505trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15abd5b955656a126e55595abc9b955656a156e55595a8364d94a56ae00025295a8024d94a56ae09365295abb64d94a
noncomputable def c505trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1488206170442) c505trll c505trlr
noncomputable def c505trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x378d48356a009365c95a8364d97200019ab520f50566add66d5d4093759b505364dd66d5d4d93759b57566add66
noncomputable def c505trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x357566adcebd5d4d9373ac05566adcebd4159ab73ac055364dceb015409373af505024dcebd5d409373af505364dceb
noncomputable def c505trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2414359) c505trrl c505trrr
noncomputable def c505tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3643476860262) c505trl c505trr
noncomputable def c505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22875266342) c505tl c505tr
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x49bcab7326e5b9ac9b20024de37356b64d049bc6a6ad48000), (unpackWindows 10 3 5 0x2ead415a2ab4ad5d5a86aead41402a80028000), c505t⟩
theorem c505tlll_closed : every (GhostNGram.checkLocal c505M c505S 2) c505tlll.values = true := by
  decide +kernel
theorem c505tllr_closed : every (GhostNGram.checkLocal c505M c505S 2) c505tllr.values = true := by
  decide +kernel
theorem c505tll_closed : every (GhostNGram.checkLocal c505M c505S 2) c505tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 55718529) c505tlll c505tllr (by decide +kernel) c505tlll_closed c505tllr_closed
theorem c505tlrl_closed : every (GhostNGram.checkLocal c505M c505S 2) c505tlrl.values = true := by
  decide +kernel
theorem c505tlrr_closed : every (GhostNGram.checkLocal c505M c505S 2) c505tlrr.values = true := by
  decide +kernel
theorem c505tlr_closed : every (GhostNGram.checkLocal c505M c505S 2) c505tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3207612540637) c505tlrl c505tlrr (by decide +kernel) c505tlrl_closed c505tlrr_closed
theorem c505tl_closed : every (GhostNGram.checkLocal c505M c505S 2) c505tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3207612541889) c505tll c505tlr (by decide +kernel) c505tll_closed c505tlr_closed
theorem c505trll_closed : every (GhostNGram.checkLocal c505M c505S 2) c505trll.values = true := by
  decide +kernel
theorem c505trlr_closed : every (GhostNGram.checkLocal c505M c505S 2) c505trlr.values = true := by
  decide +kernel
theorem c505trl_closed : every (GhostNGram.checkLocal c505M c505S 2) c505trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1488206170442) c505trll c505trlr (by decide +kernel) c505trll_closed c505trlr_closed
theorem c505trrl_closed : every (GhostNGram.checkLocal c505M c505S 2) c505trrl.values = true := by
  decide +kernel
theorem c505trrr_closed : every (GhostNGram.checkLocal c505M c505S 2) c505trrr.values = true := by
  decide +kernel
theorem c505trr_closed : every (GhostNGram.checkLocal c505M c505S 2) c505trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2414359) c505trrl c505trrr (by decide +kernel) c505trrl_closed c505trrr_closed
theorem c505tr_closed : every (GhostNGram.checkLocal c505M c505S 2) c505tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3643476860262) c505trl c505trr (by decide +kernel) c505trl_closed c505trr_closed
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 2) c505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22875266342) c505tl c505tr (by decide +kernel) c505tl_closed c505tr_closed
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 10634877217
noncomputable def c506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3002300803d30f4f3d30c4f3100c033000c40f1
noncomputable def c506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc0e3c380c3fc0b0c20c0b3023c0bcc2
noncomputable def c506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c506tl c506tr
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c506t⟩
theorem c506tl_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tl.values = true := by
  decide +kernel
theorem c506tr_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tr.values = true := by
  decide +kernel
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c506tl c506tr (by decide +kernel) c506tl_closed c506tr_closed
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 11274877217
noncomputable def c507tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15abd5b9aa856af26e6aa0002d5b9aa856a156e6aa0002c9b9aa80000000060000049a9180000156a46015a849b9aa8
noncomputable def c507tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaad35d2bc12ab4004af060ad0012bc1bab4004af0400037356950000d48ca0400035c62810000d749a540028006ba9
noncomputable def c507tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c507tlll c507tllr
noncomputable def c507tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaad35d26dd2ab40049b760ad00126ddbab40049b76ead3735bc1bab4d74af04aad3735bc182b4dcd6f0400280126dd
noncomputable def c507tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2d5a950e000126b8c08002800050e000b26a543aead37356ddbab4d749b74aad37356dd82b4dcd5b740550000302
noncomputable def c507tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2245519025885) c507tlrl c507tlrr
noncomputable def c507tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2245519027137) c507tll c507tlr
noncomputable def c507trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20ad35d283682b4004a0daead00128362ab4d74a0d805566add26000b26ba468055024dd260154e937498aad0012836
noncomputable def c507trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15abc9b955656a126ba5295abc9ae94a56a126e55595a8000094a2ab4dcd60da0ad3735836bab4dcd60d95ab800094a
noncomputable def c507trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3207591700534) c507trll c507trlr
noncomputable def c507trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x66ad483d4159ab759b57566add660000e93520f5053a4dd6656af56e555b505024dd66d5d4093759b5753a4dd66
noncomputable def c507trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x357566adcebd5d4e9373ac05566adcebd4159ab73ac0553a4dceb015409373af505024dcebd5d409373af5053a4dceb
noncomputable def c507trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2414359) c507trrl c507trrr
noncomputable def c507tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1488296056150) c507trl c507trr
noncomputable def c507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24561846554) c507tl c507tr
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xab7326e5b9ab5d2002526bb356ba4d049b56a64d48000), (unpackWindows 10 3 5 0x2ead415a2ab4ad5d5a86aead41402a80028000), c507t⟩
theorem c507tlll_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tlll.values = true := by
  decide +kernel
theorem c507tllr_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tllr.values = true := by
  decide +kernel
theorem c507tll_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c507tlll c507tllr (by decide +kernel) c507tlll_closed c507tllr_closed
theorem c507tlrl_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tlrl.values = true := by
  decide +kernel
theorem c507tlrr_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tlrr.values = true := by
  decide +kernel
theorem c507tlr_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2245519025885) c507tlrl c507tlrr (by decide +kernel) c507tlrl_closed c507tlrr_closed
theorem c507tl_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2245519027137) c507tll c507tlr (by decide +kernel) c507tll_closed c507tlr_closed
theorem c507trll_closed : every (GhostNGram.checkLocal c507M c507S 2) c507trll.values = true := by
  decide +kernel
theorem c507trlr_closed : every (GhostNGram.checkLocal c507M c507S 2) c507trlr.values = true := by
  decide +kernel
theorem c507trl_closed : every (GhostNGram.checkLocal c507M c507S 2) c507trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3207591700534) c507trll c507trlr (by decide +kernel) c507trll_closed c507trlr_closed
theorem c507trrl_closed : every (GhostNGram.checkLocal c507M c507S 2) c507trrl.values = true := by
  decide +kernel
theorem c507trrr_closed : every (GhostNGram.checkLocal c507M c507S 2) c507trrr.values = true := by
  decide +kernel
theorem c507trr_closed : every (GhostNGram.checkLocal c507M c507S 2) c507trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2414359) c507trrl c507trrr (by decide +kernel) c507trrl_closed c507trrr_closed
theorem c507tr_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1488296056150) c507trl c507trr (by decide +kernel) c507trl_closed c507trr_closed
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 2) c507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24561846554) c507tl c507tr (by decide +kernel) c507tl_closed c507tr_closed
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 11914877217
noncomputable def c508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cf0e0c0fcc2fc0b0c2303bc023cf700203c403030c4f3130f7302
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c508t⟩
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  decide +kernel
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 14090877237
noncomputable def c509tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c40f133c7c0c00c30303030c31
noncomputable def c509tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc0ef0f7002f00bc0e
noncomputable def c509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c509tl c509tr
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c509t⟩
theorem c509tl_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tl.values = true := by
  decide +kernel
theorem c509tr_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tr.values = true := by
  decide +kernel
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c509tl c509tr (by decide +kernel) c509tl_closed c509tr_closed
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 14090877277
noncomputable def c510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc00bc0230380f100c0c0c30c4c3d
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c510t⟩
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  decide +kernel
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 14090877337
noncomputable def c511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff002f008c0e30c40f100c000c3030c3d
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c511t⟩
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 1) c511t.values = true := by
  decide +kernel
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 14090877437
noncomputable def c512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f4c31f0c40f1f0f0cfc00c3c3030f3cfc
noncomputable def c512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff30380fff3f7002f008cff
noncomputable def c512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c512tl c512tr
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c512t⟩
theorem c512tl_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tl.values = true := by
  decide +kernel
theorem c512tr_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tr.values = true := by
  decide +kernel
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c512tl c512tr (by decide +kernel) c512tl_closed c512tr_closed
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 14090877457
noncomputable def c513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff303b002f0080ff30f7c3103c7c3c00c0c3c30c7c3d
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c513t⟩
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  decide +kernel
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 14090877477
noncomputable def c514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc00bc0230380f100c0c3c30c4c3d
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c514t⟩
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 1) c514t.values = true := by
  decide +kernel
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 14090877597
noncomputable def c515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc00bc0230380f100c0c3c30c4c3d
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c515t⟩
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 1) c515t.values = true := by
  decide +kernel
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 15370877217
noncomputable def c516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc023038c3d00c0c3103c7002
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c516t⟩
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  decide +kernel
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 16650877217
noncomputable def c517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc023038c3d00c0c3103c7002
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c517t⟩
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  decide +kernel
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 17994877217
noncomputable def c518tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d33c7cf130f7c3100c303030c40f1
noncomputable def c518tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0fc0ff33ffc03f008c0ef038c3f
noncomputable def c518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c518tl c518tr
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c518t⟩
theorem c518tl_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tl.values = true := by
  decide +kernel
theorem c518tr_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tr.values = true := by
  decide +kernel
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c518tl c518tr (by decide +kernel) c518tl_closed c518tr_closed
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 18634877217
noncomputable def c519tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00bc3d33f7cfdf0c40f100c3c3030c4c3d
noncomputable def c519tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff303bc3330fccff
noncomputable def c519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c519tl c519tr
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c519t⟩
theorem c519tl_closed : every (GhostNGram.checkLocal c519M c519S 1) c519tl.values = true := by
  decide +kernel
theorem c519tr_closed : every (GhostNGram.checkLocal c519M c519S 1) c519tr.values = true := by
  decide +kernel
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 1) c519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c519tl c519tr (by decide +kernel) c519tl_closed c519tr_closed
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 20618877217
noncomputable def c520tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa8d00125d501500000c08a8c00127bd2a34004ab0400280125d50000b68ca040028006aa100000000600000496d1800000000ca04a8b00127ad
noncomputable def c520tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x150092edac000024b6970150093f16c054024fc630150092f4d91a8000094a000b25b503805a800091a2a34004a0b91aa800094a
noncomputable def c520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089678) c520tl c520tr
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x2525b41258000), (unpackWindows 4 3 5 0x2a3402a00028000), c520t⟩
theorem c520tl_closed : every (GhostNGram.checkLocal c520M c520S 2) c520tl.values = true := by
  decide +kernel
theorem c520tr_closed : every (GhostNGram.checkLocal c520M c520S 2) c520tr.values = true := by
  decide +kernel
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 2) c520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089678) c520tl c520tr (by decide +kernel) c520tl_closed c520tr_closed
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 20682877217
noncomputable def c521tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2c16d40e01500000c08002800040e2a2c004173400280105cd2a280041734a8c00105cd2a2c00426e400280069a12a2800426e4000000328100000000600000416d1800000b68ca04a8c00109b9
noncomputable def c521tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x150082ed6c054020ba630000082da5d169800084246260002108054020bb53461c00021091470000842459c0002108a8c001072e2a280041cb8a8b001072e0150082f0d91498000842
noncomputable def c521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24024975386) c521tl c521tr
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x2105b41058000), (unpackWindows 6 3 5 0xa8c15162a2802a00028000), c521t⟩
theorem c521tl_closed : every (GhostNGram.checkLocal c521M c521S 2) c521tl.values = true := by
  decide +kernel
theorem c521tr_closed : every (GhostNGram.checkLocal c521M c521S 2) c521tr.values = true := by
  decide +kernel
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 2) c521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24024975386) c521tl c521tr (by decide +kernel) c521tl_closed c521tr_closed
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c523M : Machine 4 := unpackMachine4 20874877217
noncomputable def c523tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28006ba90000d40ca0400035e32810000dc55a54002c9b8aa80000000060000055a8180000126bc6000000003281
noncomputable def c523tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa0001438aae55b26dd01540000c08aae00126dd2ab8004af04aae55b2bc1000a0049b74002d5b26dd
noncomputable def c523tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 760982441) c523tll c523tlr
noncomputable def c523trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x57200002528055024de3e0154d9378f8aae0012836000b26bd43805b800091a01558ab7488aae55b2836
noncomputable def c523trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x154d9371cc000364d797015409371cc00062ad40357218ab65295cbe2ad94a016f8ab65a8000024d797
noncomputable def c523tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1497735629130) c523trl c523trr
noncomputable def c523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 760907022) c523tl c523tr
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x24dc3715ab64004a4d7e2ad6c9a0936ad40000), (unpackWindows 4 3 5 0x2ab802a80028000), c523t⟩
theorem c523tll_closed : every (GhostNGram.checkLocal c523M c523S 2) c523tll.values = true := by
  decide +kernel
theorem c523tlr_closed : every (GhostNGram.checkLocal c523M c523S 2) c523tlr.values = true := by
  decide +kernel
theorem c523tl_closed : every (GhostNGram.checkLocal c523M c523S 2) c523tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 760982441) c523tll c523tlr (by decide +kernel) c523tll_closed c523tlr_closed
theorem c523trl_closed : every (GhostNGram.checkLocal c523M c523S 2) c523trl.values = true := by
  decide +kernel
theorem c523trr_closed : every (GhostNGram.checkLocal c523M c523S 2) c523trr.values = true := by
  decide +kernel
theorem c523tr_closed : every (GhostNGram.checkLocal c523M c523S 2) c523tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1497735629130) c523trl c523trr (by decide +kernel) c523trl_closed c523trr_closed
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 2) c523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 760907022) c523tl c523tr (by decide +kernel) c523tl_closed c523tr_closed
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 20938877217
noncomputable def c524tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa8c41709b9000a001a684002c1749a12a3000426e4000000328100000000600000416d180000165b46000002da3281
noncomputable def c524tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa8c001072e000b05b5038002d96d40e0166000206805400003022a300041734a8c41705cd000b05d9734002800040e
noncomputable def c524tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671155661) c524tll c524tlr
noncomputable def c524trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x11872e0b84246260002109187020b8424626082e1080542ecbc362a3105d9cb8054020bc360150b82f0d91870000842
noncomputable def c524trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x150b82e98c0002ecb6970150082e98d1872e0b85a0166082ed48059ae0bb52461c082e168000020b697
noncomputable def c524tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1205189261378) c524trl c524trr
noncomputable def c524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724844349230) c524tl c524tr
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x417682e00042cb6c16d5d96b82c1058000), (unpackWindows 4 3 5 0x2a3002a00028000), c524t⟩
theorem c524tll_closed : every (GhostNGram.checkLocal c524M c524S 2) c524tll.values = true := by
  decide +kernel
theorem c524tlr_closed : every (GhostNGram.checkLocal c524M c524S 2) c524tlr.values = true := by
  decide +kernel
theorem c524tl_closed : every (GhostNGram.checkLocal c524M c524S 2) c524tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671155661) c524tll c524tlr (by decide +kernel) c524tll_closed c524tlr_closed
theorem c524trl_closed : every (GhostNGram.checkLocal c524M c524S 2) c524trl.values = true := by
  decide +kernel
theorem c524trr_closed : every (GhostNGram.checkLocal c524M c524S 2) c524trr.values = true := by
  decide +kernel
theorem c524tr_closed : every (GhostNGram.checkLocal c524M c524S 2) c524tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1205189261378) c524trl c524trr (by decide +kernel) c524trl_closed c524trr_closed
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 2) c524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724844349230) c524tl c524tr (by decide +kernel) c524tl_closed c524tr_closed
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 21002877217
noncomputable def c525tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaad0012ac10000d449a540003716695000a001aaa400035e32810000000060000049af1800000000ca040003506281
noncomputable def c525tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb26bd43800059a8302000a00014380550000302000a0049b54aad00126d52ab4d449b5400049a8302
noncomputable def c525tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733689752257) c525tll c525tlr
noncomputable def c525trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15aa800094a015409374f8055224dd3e56a00002528aad0012836000b26a2468002d9a891a000b26e2ca8aad3512836
noncomputable def c525trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15489371ac000024d797015409371ac000224d40356ab26a25295a859a894a56ab66a252800062cd403
noncomputable def c525tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1488283404618) c525trl c525trr
noncomputable def c525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24293411098) c525tl c525tr
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x126e1b8b3512002526bf166a24d049b66a24d40000), (unpackWindows 4 3 5 0x2ab402a80028000), c525t⟩
theorem c525tll_closed : every (GhostNGram.checkLocal c525M c525S 2) c525tll.values = true := by
  decide +kernel
theorem c525tlr_closed : every (GhostNGram.checkLocal c525M c525S 2) c525tlr.values = true := by
  decide +kernel
theorem c525tl_closed : every (GhostNGram.checkLocal c525M c525S 2) c525tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733689752257) c525tll c525tlr (by decide +kernel) c525tll_closed c525tlr_closed
theorem c525trl_closed : every (GhostNGram.checkLocal c525M c525S 2) c525trl.values = true := by
  decide +kernel
theorem c525trr_closed : every (GhostNGram.checkLocal c525M c525S 2) c525trr.values = true := by
  decide +kernel
theorem c525tr_closed : every (GhostNGram.checkLocal c525M c525S 2) c525tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1488283404618) c525trl c525trr (by decide +kernel) c525trl_closed c525trr_closed
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 2) c525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24293411098) c525tl c525tr (by decide +kernel) c525tl_closed c525tr_closed
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 21066877217
noncomputable def c526tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xa8c41705cd2a30004173405441705cd2a30ba426e4a8c00109b92a3105c26e400280105cd0001468ca0400000032810000b68ca040002e8d18000000000600000416d18000014a3460000280069a1
noncomputable def c526tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x150082f0d80542e0bc362a3105c1cb8059800081a2a300041cb8a8c2e9072e000aba35038002800040e000b05b50380542e969e12a30ba4173405441769e101500000c08002d28d40e
noncomputable def c526tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22597404109) c526tll c526tlr
noncomputable def c526trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2a30082ed48a8c2e0bb52461d05d2109187520b8424627482e109189c174842461cb82e109187020b8424626082e1091870000842015105d30d80542e94c3646260002109189ae0b842
noncomputable def c526trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x150b82e98c054520ba63000b05d288c002ae0ba23000b482e88c054020ba63000105d1a5ca89c17485a0000082da5ca89ae0b85a2a3105d2d48a89820b85a2a27482e1680002e94697
noncomputable def c526tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724861762386) c526trl c526trr
noncomputable def c526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22634609718) c526tl c526tr
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x5d2905d1748417000214a35746c16da416b82c1058000), (unpackWindows 4 3 5 0x2a3002a00028000), c526t⟩
theorem c526tll_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tll.values = true := by
  decide +kernel
theorem c526tlr_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tlr.values = true := by
  decide +kernel
theorem c526tl_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22597404109) c526tll c526tlr (by decide +kernel) c526tll_closed c526tlr_closed
theorem c526trl_closed : every (GhostNGram.checkLocal c526M c526S 2) c526trl.values = true := by
  decide +kernel
theorem c526trr_closed : every (GhostNGram.checkLocal c526M c526S 2) c526trr.values = true := by
  decide +kernel
theorem c526tr_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724861762386) c526trl c526trr (by decide +kernel) c526trl_closed c526trr_closed
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 2) c526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22634609718) c526tl c526tr (by decide +kernel) c526tl_closed c526tr_closed
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 21258877217
noncomputable def c527tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15ecde3dba857b348f6ea0002de3dba857a578f6ea0002d23dba80000000060000051af180000178f46015e9523dba8
noncomputable def c527tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x131ede2d64ad80148b5cab600522d40028006ca90000d78ca0400047a328100011edda54aad80148b5
noncomputable def c527tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c527tlll c527tllr
noncomputable def c527tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x280146e52abd1edf3264af47b7cc9cabd1edf3264af0014cc992b71ede2d72adc7b78b52abc00533272af0014cc9
noncomputable def c527tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb46bd4380550000302000a000143a4af47b76e592bc0051b972af00146e52abd1eddb972af47b76e5
noncomputable def c527tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 734171055845) c527tlrl c527tlrr
noncomputable def c527tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733843519669) c527tll c527tlr
noncomputable def c527trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x24af47b794692bc005251b2af00149462abd1ede518055028df3e000b78f543805c8000a1a2abc00524d8aaf0014946
noncomputable def c527trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf4940a47dd95ecde3d55e01540a47dd95ecd23d55e57a400029495ec8000a5257a548f55795e95e3d55e
noncomputable def c527trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3483025242438) c527trll c527trlr
noncomputable def c527trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3d950291eef0001dbc7a9c0550291eeff4940a47bbc00076ed4830155dbc7ddbd2576f1f76f655dbc7dd8000028d797
noncomputable def c527trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf655dbb77ec05576eddfbf495dbb77efd25028ddfbf495dbc7bbfd9576f1eef01540a377efd95028ddfb
noncomputable def c527trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22941736687) c527trrl c527trrr
noncomputable def c527tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4231887658870) c527trl c527trr
noncomputable def c527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 757323022) c527tl c527tr
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5e3da47b1edc00a76f1052346bc1468000), (unpackWindows 10 3 5 0x32af495e2abcaf655e97b2af49402a80028000), c527t⟩
theorem c527tlll_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tlll.values = true := by
  decide +kernel
theorem c527tllr_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tllr.values = true := by
  decide +kernel
theorem c527tll_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c527tlll c527tllr (by decide +kernel) c527tlll_closed c527tllr_closed
theorem c527tlrl_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tlrl.values = true := by
  decide +kernel
theorem c527tlrr_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tlrr.values = true := by
  decide +kernel
theorem c527tlr_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 734171055845) c527tlrl c527tlrr (by decide +kernel) c527tlrl_closed c527tlrr_closed
theorem c527tl_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733843519669) c527tll c527tlr (by decide +kernel) c527tll_closed c527tlr_closed
theorem c527trll_closed : every (GhostNGram.checkLocal c527M c527S 2) c527trll.values = true := by
  decide +kernel
theorem c527trlr_closed : every (GhostNGram.checkLocal c527M c527S 2) c527trlr.values = true := by
  decide +kernel
theorem c527trl_closed : every (GhostNGram.checkLocal c527M c527S 2) c527trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3483025242438) c527trll c527trlr (by decide +kernel) c527trll_closed c527trlr_closed
theorem c527trrl_closed : every (GhostNGram.checkLocal c527M c527S 2) c527trrl.values = true := by
  decide +kernel
theorem c527trrr_closed : every (GhostNGram.checkLocal c527M c527S 2) c527trrr.values = true := by
  decide +kernel
theorem c527trr_closed : every (GhostNGram.checkLocal c527M c527S 2) c527trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22941736687) c527trrl c527trrr (by decide +kernel) c527trrl_closed c527trrr_closed
theorem c527tr_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4231887658870) c527trl c527trr (by decide +kernel) c527trl_closed c527trr_closed
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 2) c527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 757323022) c527tl c527tr (by decide +kernel) c527tl_closed c527tr_closed
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 21322877217
noncomputable def c528tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x566f56eeaa15c855bbaa8026f56eeaa009855bbaa8572f26eeaa0002d5bbaa8566156eeaa009bc9bbaa8566126eeaa15c849bbaa8000b26eeaa00000000180000126bc60000055bb180026126eeaa159bc9bbaa8
noncomputable def c528tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2eacb775bc12ab2ddd6f060acb775bc1bab8004af04aae0012bc182b8004af04004b775bc182b2004af040028006ba92ab2004af0400037632810000000ca0400035e32810000ddd5a56eac8012bc1
noncomputable def c528tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1497825524392) c528tlll c528tllr
noncomputable def c528tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xbab8ddd5b74aae37756dd82b8ddd5b760acb7756dd0012ddd5b74aacb7756ddbab2ddd5b760ae00126ddbab20049b74aae00126dd2ab20049b760ae3775bc1bab8ddd6f0400280126dd82b20049b76eae00126dd
noncomputable def c528tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2eacb7758362ab2ddd60da0acb775836bab8004a0d8aae001283682b8004a0d8004b77583682b2004a0d805b800091a2ab2004a0d8002c9bb50e000a0001438002c9af50e000b56ed43aeac8012836
noncomputable def c528tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014530) c528tlrl c528tlrr
noncomputable def c528tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733960690625) c528tll c528tlr
noncomputable def c528trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x572156ed55809855bb556566156ed55959bc9bb556572126ed55809bc9bb556572f26ed55809849bb556566e00025295cb800094a5660000252a0ae3775836bab8ddd60d8055024de3e5720000252959849bb556
noncomputable def c528trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x33756eade6ee415bab79b93756eade6e4c15bab79bb975024de6e0155bab79bb3056eade6e4dd409379bb305024de6ee41409379b8055024de6e566f56ed5595cbd5bb5564c1409379bb375024de6e
noncomputable def c528trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41831609686) c528trll c528trlr
noncomputable def c528trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x13756eadde7cc15bab779f9056eadde70155bab779f375024dde7e5d4093779d3056eadde7e414093779d305024dde7cc14093779c0006eadda70001bab520c000024d7970154093779d375024dde7
noncomputable def c528trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x39756eadcf34dd5bab73cf3756eadcf3cc15bab73cc0556eadcf34c15bab73cf9056eadcf3cdd409373cf905024dcf34dd409373cd305024dcf3e5d5bab779c055024dcf3cc1409373cf975024dcf3
noncomputable def c528trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3536216317415) c528trrl c528trrr
noncomputable def c528tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3948533177966) c528trl c528trr
noncomputable def c528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733960689718) c528tl c528tr
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xab7726edbba8012935fbab41268000), (unpackWindows 22 3 5 0x2eae415c2ab975660ac9559572eacdc09bab90566004c397566ea4dd5c82b305260a015400240028000), c528t⟩
theorem c528tlll_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tlll.values = true := by
  decide +kernel
theorem c528tllr_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tllr.values = true := by
  decide +kernel
theorem c528tll_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1497825524392) c528tlll c528tllr (by decide +kernel) c528tlll_closed c528tllr_closed
theorem c528tlrl_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tlrl.values = true := by
  decide +kernel
theorem c528tlrr_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tlrr.values = true := by
  decide +kernel
theorem c528tlr_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014530) c528tlrl c528tlrr (by decide +kernel) c528tlrl_closed c528tlrr_closed
theorem c528tl_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733960690625) c528tll c528tlr (by decide +kernel) c528tll_closed c528tlr_closed
theorem c528trll_closed : every (GhostNGram.checkLocal c528M c528S 2) c528trll.values = true := by
  decide +kernel
theorem c528trlr_closed : every (GhostNGram.checkLocal c528M c528S 2) c528trlr.values = true := by
  decide +kernel
theorem c528trl_closed : every (GhostNGram.checkLocal c528M c528S 2) c528trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41831609686) c528trll c528trlr (by decide +kernel) c528trll_closed c528trlr_closed
theorem c528trrl_closed : every (GhostNGram.checkLocal c528M c528S 2) c528trrl.values = true := by
  decide +kernel
theorem c528trrr_closed : every (GhostNGram.checkLocal c528M c528S 2) c528trrr.values = true := by
  decide +kernel
theorem c528trr_closed : every (GhostNGram.checkLocal c528M c528S 2) c528trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3536216317415) c528trrl c528trrr (by decide +kernel) c528trrl_closed c528trrr_closed
theorem c528tr_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3948533177966) c528trl c528trr (by decide +kernel) c528trl_closed c528trr_closed
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 2) c528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733960689718) c528tl c528tr (by decide +kernel) c528tl_closed c528tr_closed
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 21514877217
noncomputable def c529tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xaad0012bc10000dcd5a540028006ba90000d48ca055abd5b9aa80000000ca0400035e3281000b56e6aa15a849b9aa856af26e6aa000049af1800000000060000055a9180000b26e6aa15a855b9aa8
noncomputable def c529tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2800050ebab4dcd5b7405500003022ab4dcd5b76ead00126dd2ab80049b760ad37356dd2ab40049b76ead3735bc1000a0049b74aad3735bc1bab4004af04aae0012bc182b4dcd6f060ad00126dd
noncomputable def c529tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2245462666177) c529tll c529tlr
noncomputable def c529trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x15a849b955656ae00025295cb800094a56a0000252aead3735836015409378f95c8000094a2ab4dcd60daead00128362ab8004a0d805566add26000b26bd43805b800091a82b4004a0da0ad3735836
noncomputable def c529trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x55024dcf3d4159ab73af57566adcebd5d409373ac055024dcebd41409373ac05566adceb00019ab520f50566add66d5d59ab759b505024dd6656a156e55595abd5b9556d5d40937598000024d797
noncomputable def c529tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1489222997334) c529trl c529trr
noncomputable def c529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 760911118) c529tl c529tr
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x55b99372dcd400949afcd5a0936ad48000), (unpackWindows 11 3 5 0x5572ead415a2ab4ad5d5a86aead41402a80028000), c529t⟩
theorem c529tll_closed : every (GhostNGram.checkLocal c529M c529S 2) c529tll.values = true := by
  decide +kernel
theorem c529tlr_closed : every (GhostNGram.checkLocal c529M c529S 2) c529tlr.values = true := by
  decide +kernel
theorem c529tl_closed : every (GhostNGram.checkLocal c529M c529S 2) c529tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2245462666177) c529tll c529tlr (by decide +kernel) c529tll_closed c529tlr_closed
theorem c529trl_closed : every (GhostNGram.checkLocal c529M c529S 2) c529trl.values = true := by
  decide +kernel
theorem c529trr_closed : every (GhostNGram.checkLocal c529M c529S 2) c529trr.values = true := by
  decide +kernel
theorem c529tr_closed : every (GhostNGram.checkLocal c529M c529S 2) c529tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1489222997334) c529trl c529trr (by decide +kernel) c529trl_closed c529trr_closed
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 2) c529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 760911118) c529tl c529tr (by decide +kernel) c529tl_closed c529tr_closed
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 21578877217
noncomputable def c530tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2d3b00109b9c4ec00426e70eb00109b9000b55d6686ceb00109b92cec00426e40002da3281000a001a684000556d18000000000600000416d1800000000ca04002c1759a1
noncomputable def c530tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xa8c55759b9000a0041736d3b55759b9c3ad55d66e4b3b55759b9c4ed55d66e713b41759b92a3105d66e4b3b41759b9b3ad05d66e70eb41759b9b4ed05d66e6ceb55759b9
noncomputable def c530tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724775799225) c530tlll c530tllr
noncomputable def c530tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xa8c41755cd000b55d5736d3b41755cdc3ad05d5734b3b41755cdc4ed05d5734a8c00105cd000b05d5736d3b00105cdc3ac0041734b3b00105cdc4ec0041736ceb41755cd
noncomputable def c530tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x30eb001072e2cec0041cb8059800081a000b05b5038002d56d40eb3ac0041cb8a8c55755cd01500000c0ad3b55755cdc3ad55d5734b3b55755cdc4ed55d5734002800040e
noncomputable def c530tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3086828918221) c530tlrl c530tlrr
noncomputable def c530tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3086739375565) c530tll c530tlr
noncomputable def c530trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2d3b557572ec4ed55d5cbb0eb557572e2a3105d5cbaceb557572e2ced55d5cb8b3b417572eb4ed05d5cbaceb417572ec4ec0041cb8a8c001072ec3ad05d5cbb13b417572e
noncomputable def c530trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x59820bb5675a6082ed5a767020bb5646260002109d67020bb56461c082ed59187000084275a60002109d6700008420150082f0d80542eabc369d9c000210a7698000842
noncomputable def c530trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724865341230) c530trll c530trlr
noncomputable def c530trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2767020badb461c082eb6c0002eab6974626baaed58000020b697759c082eb6c059aeabb5675a6baaed5a7672eabb564626082ed59d672eabb56461cbaaed5a769aeabb56
noncomputable def c530trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x150082eb8c0542eabae375a6baaeb6e769aeabadb4626baaeb6e7672eabadb461cbaaeb6d189820badb75a6082eb6e769820badb759cbaaeb6c059aeabadb
noncomputable def c530trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24027118299) c530trrl c530trrr
noncomputable def c530tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2708381678422) c530trl c530trr
noncomputable def c530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3108214212398) c530tl c530tr
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xaaeb05d4008556d82dabaac1058000), (unpackWindows 16 3 5 0x2a3189dad3b1676c3ad6759189ced375a602cd1874ece759c02a00028000), c530t⟩
theorem c530tlll_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tlll.values = true := by
  decide +kernel
theorem c530tllr_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tllr.values = true := by
  decide +kernel
theorem c530tll_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724775799225) c530tlll c530tllr (by decide +kernel) c530tlll_closed c530tllr_closed
theorem c530tlrl_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tlrl.values = true := by
  decide +kernel
theorem c530tlrr_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tlrr.values = true := by
  decide +kernel
theorem c530tlr_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3086828918221) c530tlrl c530tlrr (by decide +kernel) c530tlrl_closed c530tlrr_closed
theorem c530tl_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3086739375565) c530tll c530tlr (by decide +kernel) c530tll_closed c530tlr_closed
theorem c530trll_closed : every (GhostNGram.checkLocal c530M c530S 2) c530trll.values = true := by
  decide +kernel
theorem c530trlr_closed : every (GhostNGram.checkLocal c530M c530S 2) c530trlr.values = true := by
  decide +kernel
theorem c530trl_closed : every (GhostNGram.checkLocal c530M c530S 2) c530trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724865341230) c530trll c530trlr (by decide +kernel) c530trll_closed c530trlr_closed
theorem c530trrl_closed : every (GhostNGram.checkLocal c530M c530S 2) c530trrl.values = true := by
  decide +kernel
theorem c530trrr_closed : every (GhostNGram.checkLocal c530M c530S 2) c530trrr.values = true := by
  decide +kernel
theorem c530trr_closed : every (GhostNGram.checkLocal c530M c530S 2) c530trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24027118299) c530trrl c530trrr (by decide +kernel) c530trrl_closed c530trrr_closed
theorem c530tr_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2708381678422) c530trl c530trr (by decide +kernel) c530trl_closed c530trr_closed
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 2) c530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3108214212398) c530tl c530tr (by decide +kernel) c530tl_closed c530tr_closed
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 21642877217
noncomputable def c531tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaad0012ac10000d4c9a540003736695000a001aaa400035e32810000000060000049af1800000000ca040003526281
noncomputable def c531tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb26bd43800059a9302000a00014380550000302000a0049b54aad00126d52ab4d4c9b5400049a9302
noncomputable def c531tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733689883329) c531tll c531tlr
noncomputable def c531trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15aa800094a015409374f8055264dd3e56a00002528aad0012836000b26a6468002d9a991a000b26e6ca8aad3532836
noncomputable def c531trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15499373ac000024d797015409373ac000264d48356ab26a65295a859a994a56ab66a652800066cd483
noncomputable def c531tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1488283408714) c531trl c531trr
noncomputable def c531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24293411098) c531tl c531tr
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x126e5b9b3532002526bf366a64d049b66a64d48000), (unpackWindows 4 3 5 0x2ab402a80028000), c531t⟩
theorem c531tll_closed : every (GhostNGram.checkLocal c531M c531S 2) c531tll.values = true := by
  decide +kernel
theorem c531tlr_closed : every (GhostNGram.checkLocal c531M c531S 2) c531tlr.values = true := by
  decide +kernel
theorem c531tl_closed : every (GhostNGram.checkLocal c531M c531S 2) c531tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733689883329) c531tll c531tlr (by decide +kernel) c531tll_closed c531tlr_closed
theorem c531trl_closed : every (GhostNGram.checkLocal c531M c531S 2) c531trl.values = true := by
  decide +kernel
theorem c531trr_closed : every (GhostNGram.checkLocal c531M c531S 2) c531trr.values = true := by
  decide +kernel
theorem c531tr_closed : every (GhostNGram.checkLocal c531M c531S 2) c531tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1488283408714) c531trl c531trr (by decide +kernel) c531trl_closed c531trr_closed
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 2) c531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24293411098) c531tl c531tr (by decide +kernel) c531tl_closed c531tr_closed
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 21706877217
noncomputable def c532tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa0001038a8c00105cd01500000c0ad6b00105cd2a3000426e400280105cdc5ac0041736d6b00109b90001568ca0400280069a10000000ca040000000180000105b460000056ad1800000b68ca0716b00109b9
noncomputable def c532tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xb5ad05d6d5b16b020bb56462c082ed591898000842461c000210ad698000842b5ac082ed5805456b5c360150082f0d80542eb5c36c5ac0041cb8002d6ad40e0166000206ad6b001072e2a300041cbad670000842
noncomputable def c532tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 739693582) c532tll c532tlr
noncomputable def c532trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xb5ac082eb6c002c175aa3000b5ad6a8c0002eb56972a315ad6d58000020b69700015ad5a5f16b56b5b562a30bad6d5ad6b56b5b56c5acbad6d5918b4175b562a3105d6d5ad6b2eb5b56462cbad6d5918b56b5b56
noncomputable def c532trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1515ad6b8c054020bae30150bad6b8d18b56b5adbb5ad5ad6b6f16b56b5adb2a315ad6b6d18b2eb5adbb5acbad6b6f16b2eb5adb462d05d6b6d18b020badbb5ad05d6b6f16b4175adb2a3105d6b6ca8c2eb5adb
noncomputable def c532tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3395979098843) c532trl c532trr
noncomputable def c532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3396045593430) c532tl c532tr
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xad6abad60ba8010ad5b05b41058000), (unpackWindows 7 3 5 0x546118b62d6b5ac02a00028000), c532t⟩
theorem c532tll_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tll.values = true := by
  decide +kernel
theorem c532tlr_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tlr.values = true := by
  decide +kernel
theorem c532tl_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 739693582) c532tll c532tlr (by decide +kernel) c532tll_closed c532tlr_closed
theorem c532trl_closed : every (GhostNGram.checkLocal c532M c532S 2) c532trl.values = true := by
  decide +kernel
theorem c532trr_closed : every (GhostNGram.checkLocal c532M c532S 2) c532trr.values = true := by
  decide +kernel
theorem c532tr_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3395979098843) c532trl c532trr (by decide +kernel) c532trl_closed c532trr_closed
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 2) c532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3396045593430) c532tl c532tr (by decide +kernel) c532tl_closed c532tr_closed
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 23434877217
noncomputable def c533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00b3020cf4f3dc008f3103c4c3100c03300cc4c3d
noncomputable def c533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc303fffc23038f0e0f0b3c2c308cc2f308fc2
noncomputable def c533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c533tl c533tr
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c533t⟩
theorem c533tl_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tl.values = true := by
  decide +kernel
theorem c533tr_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tr.values = true := by
  decide +kernel
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c533tl c533tr (by decide +kernel) c533tl_closed c533tr_closed
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 24074877217
noncomputable def c534tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15abd5b9aa856af26e6aa0002d5b9aa856a156e6aa0002c9b9aa80000000060000049a9180000156a46015a849b9aa8
noncomputable def c534tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaad35f2bc12ab4004af060ad0012bc1bab4004af0400037356950000d48ca0400035e62810000d7c9a540028006ba9
noncomputable def c534tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c534tlll c534tllr
noncomputable def c534tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaad35f26dd2ab40049b760ad00126ddbab40049b76ead3735bc1bab4d7caf04aad3735bc182b4dcd6f0400280126dd
noncomputable def c534tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2d5a950e000126bcc08002800050e000b26a543aead37356ddbab4d7c9b74aad37356dd82b4dcd5b740550000302
noncomputable def c534tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2245519156957) c534tlrl c534tlrr
noncomputable def c534tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2245519158209) c534tll c534tlr
noncomputable def c534trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20ad35f283682b4004a0daead00128362ab4d7ca0d805566add26000b26be468055024dd260154f937498aad0012836
noncomputable def c534trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15abc9b955656a126be5295abc9af94a56a126e55595a8000094a2ab4dcd60da0ad3735836bab4dcd60d95ab800094a
noncomputable def c534trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3207591831606) c534trll c534trlr
noncomputable def c534trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x66ad483d4159ab759b57566add660000f93520f5053e4dd6656af56e555b505024dd66d5d4093759b5753e4dd66
noncomputable def c534trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x357566adcebd5d4f9373ac05566adcebd4159ab73ac0553e4dceb015409373af505024dcebd5d409373af5053e4dceb
noncomputable def c534trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2414487) c534trrl c534trrr
noncomputable def c534tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1488296056150) c534trl c534trr
noncomputable def c534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24561846554) c534tl c534tr
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xab7326e5b9ab5f2002526bf356be4d049b56a64d48000), (unpackWindows 10 3 5 0x2ead415a2ab4ad5d5a86aead41402a80028000), c534t⟩
theorem c534tlll_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tlll.values = true := by
  decide +kernel
theorem c534tllr_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tllr.values = true := by
  decide +kernel
theorem c534tll_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c534tlll c534tllr (by decide +kernel) c534tlll_closed c534tllr_closed
theorem c534tlrl_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tlrl.values = true := by
  decide +kernel
theorem c534tlrr_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tlrr.values = true := by
  decide +kernel
theorem c534tlr_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2245519156957) c534tlrl c534tlrr (by decide +kernel) c534tlrl_closed c534tlrr_closed
theorem c534tl_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2245519158209) c534tll c534tlr (by decide +kernel) c534tll_closed c534tlr_closed
theorem c534trll_closed : every (GhostNGram.checkLocal c534M c534S 2) c534trll.values = true := by
  decide +kernel
theorem c534trlr_closed : every (GhostNGram.checkLocal c534M c534S 2) c534trlr.values = true := by
  decide +kernel
theorem c534trl_closed : every (GhostNGram.checkLocal c534M c534S 2) c534trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3207591831606) c534trll c534trlr (by decide +kernel) c534trll_closed c534trlr_closed
theorem c534trrl_closed : every (GhostNGram.checkLocal c534M c534S 2) c534trrl.values = true := by
  decide +kernel
theorem c534trrr_closed : every (GhostNGram.checkLocal c534M c534S 2) c534trrr.values = true := by
  decide +kernel
theorem c534trr_closed : every (GhostNGram.checkLocal c534M c534S 2) c534trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2414487) c534trrl c534trrr (by decide +kernel) c534trrl_closed c534trrr_closed
theorem c534tr_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1488296056150) c534trl c534trr (by decide +kernel) c534trl_closed c534trr_closed
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 2) c534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24561846554) c534tl c534tr (by decide +kernel) c534tl_closed c534tr_closed
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 24714877217
noncomputable def c535tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0230f4f3dc008f3100c033030c40f1
noncomputable def c535tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3038f0e0f0f3c2fc0b0c2f30bfc2
noncomputable def c535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c535tl c535tr
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c535t⟩
theorem c535tl_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tl.values = true := by
  decide +kernel
theorem c535tr_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tr.values = true := by
  decide +kernel
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c535tl c535tr (by decide +kernel) c535tl_closed c535tr_closed
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c536M : Machine 4 := unpackMachine4 25354877217
noncomputable def c536tllll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x82b57049b9aa856b90049b9aa8000b7049b9aa882b50049b9aa8000000000018000000935e918000000ab5e9180bab50049b9aa8
noncomputable def c536tlllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x56b97cd5b9aa882b57cd5b9aa8bab57cd5b9aa856b90cd5b9aa856b97049b9aa882b50cd5b9aa8bab50cd5b9aa8000b7cd5b9aa8
noncomputable def c536tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3284614971628200) c536tllll c536tlllr
noncomputable def c536tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0xd5d5a93735bc1e415a93735bc12dd5a93735bc12ab5c00012bc1d5d5a00012bc1e5d5a00012bc1d415a93735bc1e415a00012bc100005ab735ba9d415a00012bc10000500006ba9000aacd5b9ae80000000003281000006bd232810000593735ba92dd5a00012bc1
noncomputable def c536tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 730221746920) c536tlll c536tllr
noncomputable def c536tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0xd415a937356dd2ab5c000126dd00005937356ddd5d5a000126dde415a000126dd2dd5a000126dde5d5a000126dd00005000126dde5d5aab735bc12ab5cab735bc12dd5aab735bc12ab5c93735bc1d415aab735bc1e415aab735bc1d5d5aab735bc1d415a000126dd
noncomputable def c536tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0xb70000091a00005935e950e00005ab5e950e000aa00000302e5d5aab7356dd2ab5cab7356dd000050000050e2dd5aab7356ddd415aab7356dde415aab7356dd2ab5c937356dd2dd5a937356ddd5d5a937356dde5d5a937356dd00005ab7356ddd5d5aab7356dd
noncomputable def c536tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 4012506950620893) c536tlrl c536tlrr
noncomputable def c536tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 4043293276199873) c536tll c536tlr
noncomputable def c536trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x2dd5aab735836d415aab735836e415aab735836e5d5a937358362dd5a93735836d5d5a937358362ab5c93735836d415a93735836e5d5a000128362ab5c000128362dd5a00012836000aacd5afd26d415a00012836e415a00012836d5d5a00012836e415a93735836
noncomputable def c536trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0xbab57049b9556000b7049b955682b57049b9556bab50049b955656b970000094a82b50049b955656b90049b955682b570000094abab500000094a56b900000094a0155a6e6ade3ee5d5aab7358362ab5cab7358360155a0024de3e82b500000094abab570000094a
noncomputable def c536trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3761818702141494) c536trll c536trlr
noncomputable def c536trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x56aea6e6add66d720a6e6add66016ea6e6add66d72ea0024dd66016ea0024dd6656aea0024dd6656a0a6e6add6656a0a0024dd66bab57cd5b955656b97cd5b9556000b7cd5b955682b50cd5b9556bab50cd5b955656b90cd5b955682b57cd5b9556d720a0024dd66
noncomputable def c536trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x155a6e6adcf3d72ea6e6adceb0155a0024dcf3016ea6e6adceb56a0a6e6adcebd720a6e6adceb56aea6e6adceb56aea0024dcebd720a0024dceb016ea0024dceb000006e6ad79700000049af48300000cd5af483000000024d79756a0a0024dcebd72ea0024dceb
noncomputable def c536trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3785525897649510) c536trrl c536trrr
noncomputable def c536tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1525671245092182) c536trl c536trr
noncomputable def c536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 730221706534) c536tl c536tr
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 4 5 0xcd5b9049b9ab7359373500012cd5af049af6e6ad0024dab5e9935e900000), (unpackWindows 22 4 5 0x2ab5ce5d5ad5d5a2dd5ae415ad415a0155a56b97bab5782b57000b756b90bab5082b50d72ea56aea016ead720a56a0a000aa0000500000), c536t⟩
theorem c536tllll_closed : every (GhostNGram.checkLocal c536M c536S 3) c536tllll.values = true := by
  decide +kernel
theorem c536tlllr_closed : every (GhostNGram.checkLocal c536M c536S 3) c536tlllr.values = true := by
  decide +kernel
theorem c536tlll_closed : every (GhostNGram.checkLocal c536M c536S 3) c536tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3284614971628200) c536tllll c536tlllr (by decide +kernel) c536tllll_closed c536tlllr_closed
theorem c536tllr_closed : every (GhostNGram.checkLocal c536M c536S 3) c536tllr.values = true := by
  decide +kernel
theorem c536tll_closed : every (GhostNGram.checkLocal c536M c536S 3) c536tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 730221746920) c536tlll c536tllr (by decide +kernel) c536tlll_closed c536tllr_closed
theorem c536tlrl_closed : every (GhostNGram.checkLocal c536M c536S 3) c536tlrl.values = true := by
  decide +kernel
theorem c536tlrr_closed : every (GhostNGram.checkLocal c536M c536S 3) c536tlrr.values = true := by
  decide +kernel
theorem c536tlr_closed : every (GhostNGram.checkLocal c536M c536S 3) c536tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 4012506950620893) c536tlrl c536tlrr (by decide +kernel) c536tlrl_closed c536tlrr_closed
theorem c536tl_closed : every (GhostNGram.checkLocal c536M c536S 3) c536tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 4043293276199873) c536tll c536tlr (by decide +kernel) c536tll_closed c536tlr_closed
theorem c536trll_closed : every (GhostNGram.checkLocal c536M c536S 3) c536trll.values = true := by
  decide +kernel
theorem c536trlr_closed : every (GhostNGram.checkLocal c536M c536S 3) c536trlr.values = true := by
  decide +kernel
theorem c536trl_closed : every (GhostNGram.checkLocal c536M c536S 3) c536trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3761818702141494) c536trll c536trlr (by decide +kernel) c536trll_closed c536trlr_closed
theorem c536trrl_closed : every (GhostNGram.checkLocal c536M c536S 3) c536trrl.values = true := by
  decide +kernel
theorem c536trrr_closed : every (GhostNGram.checkLocal c536M c536S 3) c536trrr.values = true := by
  decide +kernel
theorem c536trr_closed : every (GhostNGram.checkLocal c536M c536S 3) c536trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3785525897649510) c536trrl c536trrr (by decide +kernel) c536trrl_closed c536trrr_closed
theorem c536tr_closed : every (GhostNGram.checkLocal c536M c536S 3) c536tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1525671245092182) c536trl c536trr (by decide +kernel) c536trl_closed c536trr_closed
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 3) c536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 730221706534) c536tl c536tr (by decide +kernel) c536tl_closed c536tr_closed
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 7819061217
noncomputable def c537tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3700dc3c4cf1f3c4031c0c4c3000c3030f0c00f1
noncomputable def c537tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03fc0e300fc03c008c02c334ccdf334c0e
noncomputable def c537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c537tl c537tr
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c537t⟩
theorem c537tl_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tl.values = true := by
  decide +kernel
theorem c537tr_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tr.values = true := by
  decide +kernel
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c537tl c537tr (by decide +kernel) c537tl_closed c537tr_closed
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 7819069217
noncomputable def c538tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cd3337cf1c3c4cf10334031c0c4c3000c3030f0c00f1
noncomputable def c538tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc03cc03000f003f00f00e3038c02000b002003bc0e
noncomputable def c538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c538tl c538tr
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c538t⟩
theorem c538tl_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tl.values = true := by
  decide +kernel
theorem c538tr_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tr.values = true := by
  decide +kernel
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 1) c538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c538tl c538tr (by decide +kernel) c538tl_closed c538tr_closed
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 7819077217
noncomputable def c539tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3370f133c7cf1f0c303100c303030c00f1
noncomputable def c539tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cc03f00c00f3008c0e3337ccdc00bc0e
noncomputable def c539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c539tl c539tr
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c539t⟩
theorem c539tl_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tl.values = true := by
  decide +kernel
theorem c539tr_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tr.values = true := by
  decide +kernel
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 1) c539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c539tl c539tr (by decide +kernel) c539tl_closed c539tr_closed
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 7819093217
noncomputable def c540tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303340ccd333c4c0f1033c400cd300c43330cccc33030000c0303000cc000f1
noncomputable def c540tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333033003f3003ccc3830030cc0c300ecc038c0c23000b300233308330e
noncomputable def c540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c540tl c540tr
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c540t⟩
theorem c540tl_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tl.values = true := by
  decide +kernel
theorem c540tr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tr.values = true := by
  decide +kernel
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 2) c540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c540tl c540tr (by decide +kernel) c540tl_closed c540tr_closed
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 7819101217
noncomputable def c541tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330023300800cd30cc400f130008c031330c40c30000c030300f0c00331
noncomputable def c541tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3cc30f0f00cc00f3303c300e0f03830c230c0b3302cc3083003
noncomputable def c541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211970) c541tl c541tr
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c541t⟩
theorem c541tl_closed : every (GhostNGram.checkLocal c541M c541S 2) c541tl.values = true := by
  decide +kernel
theorem c541tr_closed : every (GhostNGram.checkLocal c541M c541S 2) c541tr.values = true := by
  decide +kernel
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 2) c541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211970) c541tl c541tr (by decide +kernel) c541tl_closed c541tr_closed
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 7819109217
noncomputable def c542tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3300b3c023000800f100337300200cc4c031330c40c30000c030300f0c0c331
noncomputable def c542tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f30c3cc00f0300c3c033303c300e0f03830c230c0b3302cc3083003
noncomputable def c542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c542tl c542tr
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c542t⟩
theorem c542tl_closed : every (GhostNGram.checkLocal c542M c542S 2) c542tl.values = true := by
  decide +kernel
theorem c542tr_closed : every (GhostNGram.checkLocal c542M c542S 2) c542tr.values = true := by
  decide +kernel
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 2) c542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c542tl c542tr (by decide +kernel) c542tl_closed c542tr_closed
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 7819117217
noncomputable def c543t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3033003f30020c0383003003c400cd000c03030300c4c002
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c543t⟩
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 2) c543t.values = true := by
  decide +kernel
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 7819149217
noncomputable def c544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f70f133c7cf1f0c303100c303030c00f1
noncomputable def c544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cc03f00c00f3008c0e33f7cfdc00bc0e
noncomputable def c544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c544tl c544tr
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c544t⟩
theorem c544tl_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tl.values = true := by
  decide +kernel
theorem c544tr_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tr.values = true := by
  decide +kernel
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 1) c544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c544tl c544tr (by decide +kernel) c544tl_closed c544tr_closed
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 7819173217
noncomputable def c545tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xa87336baa0721ccdaea82e8baeabaa02a2ebaaea81c8baeabaa0000acdaea80a872eabaa0721cbaaea80000336b180000000006000002eab180000abaaea82e872eabaa0
noncomputable def c545tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x55632810001b58ca06e8b824cde02a2e0933781c8b824cde00000000ca04a87024cde0721c0933782e8bb36baa02a2ecdaea81c8bb36baa0000a0333782e87024cde0
noncomputable def c545tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3197388634784) c545tlll c545tllr
noncomputable def c545tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1174499bbb9015155d5774054499bbb94391b5d6ee51746d75bb94391266eee50e45575bb945d155d6ee405c00008990001b5d5654000199b595015155d6ee40546d75bb9
noncomputable def c545tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1500000c08b88800030243b0001a3c50ec00128f145f0004a3c4054499b5dd4391266d7750e46d755dd45d155d57740546d755dd45d1b5d5775174499b5dd
noncomputable def c545tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1160804521437) c545tlrl c545tlrr
noncomputable def c545tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89609621) c545tll c545tlr
noncomputable def c545trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1174199b72e0151266dcb8054199b72e4391b5d5cb91746d7572e4390666dcb90e4557572e45d155d5cb9d88800091a000abaad038002b36b40e015155d5cb80546d7572e
noncomputable def c545trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2e8baeab4562a1ccdad158a8baeab456721cbaad15ae872eab456722ebaad159d88800094abe2200025290e40012e3245d1266dcb90e40006e3245d0004b8c8a872eab456
noncomputable def c545trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1160792094510) c545trll c545trlr
noncomputable def c545trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1c8b824c46eba2e09311bae87024c46e2a1c09311b9c87024c46e2a2e09311b8a8700cc46e721c03311b9c8bb36b456ba1ccdad158a8bb36b456ba2ecdad15ae8700cc46e
noncomputable def c545trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x43b0004991d17c0012647722e097308ee8b825cc230170001991dc87025cc23ba1c097308ee8700dcc232a1c037308dc8700dcc232a1c097308ca8b825cc23
noncomputable def c545trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671116323) c545trrl c545trrr
noncomputable def c545tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1960438051926) c545trl c545trr
noncomputable def c545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089678) c545tl c545tr
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1266cccded75aaea004812600cc66d6baac0030000), (unpackWindows 14 3 5 0x117c21d80171745dc8b9517ba1ce438a8722e8439002a00028000), c545t⟩
theorem c545tlll_closed : every (GhostNGram.checkLocal c545M c545S 2) c545tlll.values = true := by
  decide +kernel
theorem c545tllr_closed : every (GhostNGram.checkLocal c545M c545S 2) c545tllr.values = true := by
  decide +kernel
theorem c545tll_closed : every (GhostNGram.checkLocal c545M c545S 2) c545tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3197388634784) c545tlll c545tllr (by decide +kernel) c545tlll_closed c545tllr_closed
theorem c545tlrl_closed : every (GhostNGram.checkLocal c545M c545S 2) c545tlrl.values = true := by
  decide +kernel
theorem c545tlrr_closed : every (GhostNGram.checkLocal c545M c545S 2) c545tlrr.values = true := by
  decide +kernel
theorem c545tlr_closed : every (GhostNGram.checkLocal c545M c545S 2) c545tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1160804521437) c545tlrl c545tlrr (by decide +kernel) c545tlrl_closed c545tlrr_closed
theorem c545tl_closed : every (GhostNGram.checkLocal c545M c545S 2) c545tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89609621) c545tll c545tlr (by decide +kernel) c545tll_closed c545tlr_closed
theorem c545trll_closed : every (GhostNGram.checkLocal c545M c545S 2) c545trll.values = true := by
  decide +kernel
theorem c545trlr_closed : every (GhostNGram.checkLocal c545M c545S 2) c545trlr.values = true := by
  decide +kernel
theorem c545trl_closed : every (GhostNGram.checkLocal c545M c545S 2) c545trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1160792094510) c545trll c545trlr (by decide +kernel) c545trll_closed c545trlr_closed
theorem c545trrl_closed : every (GhostNGram.checkLocal c545M c545S 2) c545trrl.values = true := by
  decide +kernel
theorem c545trrr_closed : every (GhostNGram.checkLocal c545M c545S 2) c545trrr.values = true := by
  decide +kernel
theorem c545trr_closed : every (GhostNGram.checkLocal c545M c545S 2) c545trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671116323) c545trrl c545trrr (by decide +kernel) c545trrl_closed c545trrr_closed
theorem c545tr_closed : every (GhostNGram.checkLocal c545M c545S 2) c545tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1960438051926) c545trl c545trr (by decide +kernel) c545trl_closed c545trr_closed
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 2) c545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089678) c545tl c545tr (by decide +kernel) c545tl_closed c545tr_closed
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 7819181217
noncomputable def c546tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf1f0c003100c303030c3031
noncomputable def c546tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff7cfd0ff73fd03f70fdcfc4ff1ffc4cfd
noncomputable def c546tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c546tll c546tlr
noncomputable def c546trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333bc0e033b0ce003b00e000b0023008c0e
noncomputable def c546trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cc03f00c00fff380030f3b3ce3f3b003
noncomputable def c546tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c546trl c546trr
noncomputable def c546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c546tl c546tr
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c546t⟩
theorem c546tll_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tll.values = true := by
  decide +kernel
theorem c546tlr_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tlr.values = true := by
  decide +kernel
theorem c546tl_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c546tll c546tlr (by decide +kernel) c546tll_closed c546tlr_closed
theorem c546trl_closed : every (GhostNGram.checkLocal c546M c546S 1) c546trl.values = true := by
  decide +kernel
theorem c546trr_closed : every (GhostNGram.checkLocal c546M c546S 1) c546trr.values = true := by
  decide +kernel
theorem c546tr_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c546trl c546trr (by decide +kernel) c546trl_closed c546trr_closed
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c546tl c546tr (by decide +kernel) c546tl_closed c546tr_closed
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 7819189217
noncomputable def c547tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x8156405907dc0839901641f7080e6405907dc0855901641f7080e4805907dc0855201641f700000000000c00000500641f7020e4805907dc2055201641f70
noncomputable def c547tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x855641f359408155907d94900839641f3594080e5907cd6500839641f6524080e5907d94900000641f3454015c000015190002107cd546402155907d949
noncomputable def c547tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 50433) c547tlll c547tllr
noncomputable def c547tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x107cd1809565c0005958900528000018085715000006023927000165625549c000595890008107cd55a4e49c000195895527000065624e65c00059589
noncomputable def c547tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x2107cd68e8080e5907d23600855641f48d808155907d23600854641f48d808151907d23649c5400005868020e1907d23602038641f48d8020e5907d236
noncomputable def c547tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 21474839054) c547tlrl c547tlrr
noncomputable def c547tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 8887781018981) c547tll c547tlr
noncomputable def c547trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x65c5400005968000841f34e560008107cd395927150000165a5522800168908e64a0005a2423922800068909548a0001a2423922800168909564a0005a242
noncomputable def c547trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x21564059029fa055201640a7e20e64059029fa039901640a7e20e48059029fa039201640a7e80e48019029f8855200640a7e81548019029f8855201640a7e
noncomputable def c547trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 144663095020158) c547trll c547trlr
noncomputable def c547trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x2154805a270ae055200689c2b20e4805a270ae039201689c2b20e4801a270ae039200689c2b00001f346200c00007cd6a02300014000670ac855200689c2b
noncomputable def c547trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x1f35a820d549c00059057399700016415d565c000590578156405a270ac015c0001905720e6405a270ae039901689c2b2156405a270ace49c00059057
noncomputable def c547trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 568799722511403) c547trrl c547trrr
noncomputable def c547tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 568829786983038) c547trl c547trr
noncomputable def c547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 138545420858) c547tl c547tr
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x5907c641f0005805900064107cd000180000), (unpackWindows 21 3 6 0x2055970e65c55270e49c00572055921566039920e6408150085605522154a039220e48080e008380008000140000), c547t⟩
theorem c547tlll_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tlll.values = true := by
  decide +kernel
theorem c547tllr_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tllr.values = true := by
  decide +kernel
theorem c547tll_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 50433) c547tlll c547tllr (by decide +kernel) c547tlll_closed c547tllr_closed
theorem c547tlrl_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tlrl.values = true := by
  decide +kernel
theorem c547tlrr_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tlrr.values = true := by
  decide +kernel
theorem c547tlr_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 21474839054) c547tlrl c547tlrr (by decide +kernel) c547tlrl_closed c547tlrr_closed
theorem c547tl_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 8887781018981) c547tll c547tlr (by decide +kernel) c547tll_closed c547tlr_closed
theorem c547trll_closed : every (GhostNGram.checkLocal c547M c547S 2) c547trll.values = true := by
  decide +kernel
theorem c547trlr_closed : every (GhostNGram.checkLocal c547M c547S 2) c547trlr.values = true := by
  decide +kernel
theorem c547trl_closed : every (GhostNGram.checkLocal c547M c547S 2) c547trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 144663095020158) c547trll c547trlr (by decide +kernel) c547trll_closed c547trlr_closed
theorem c547trrl_closed : every (GhostNGram.checkLocal c547M c547S 2) c547trrl.values = true := by
  decide +kernel
theorem c547trrr_closed : every (GhostNGram.checkLocal c547M c547S 2) c547trrr.values = true := by
  decide +kernel
theorem c547trr_closed : every (GhostNGram.checkLocal c547M c547S 2) c547trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 568799722511403) c547trrl c547trrr (by decide +kernel) c547trrl_closed c547trrr_closed
theorem c547tr_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 568829786983038) c547trl c547trr (by decide +kernel) c547trl_closed c547trr_closed
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 2) c547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 138545420858) c547tl c547tr (by decide +kernel) c547tl_closed c547tr_closed
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 7819197217
noncomputable def c548t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c33003f30020c0383003003c400fd000c03030300c4c002
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c548t⟩
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 2) c548t.values = true := by
  decide +kernel
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 9099093217
noncomputable def c549t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3003c300f3c008300e0c00c000d300083031000c0c031003c73002
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c549t⟩
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 2) c549t.values = true := by
  decide +kernel
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 9099173217
noncomputable def c550tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x280cccd90001ad3165405b0000899000b2d32a84000316328100000000600000698b1800000000ca040001b4c595
noncomputable def c550tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x546b4c72e000a0001038002e98b40e01506d31cb805400003020151a933364a8b00da8e92a2d2d6a3a4b688000302
noncomputable def c550tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22576155865) c550tll c550tlr
noncomputable def c550trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1168ea5a96a2a1d2d6b4c9168800696a45a2696a5a805a9a5ad322a32034b4c8a8ccb52d322a1c036b4c805aea5ad32
noncomputable def c550trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x546a5a667000b2d6995c00280da6670150696999ca8b00d264701506d6acec0546b5ab3b016c001991ca8b4b52647
noncomputable def c550tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671116067) c550trl c550trr
noncomputable def c550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24830307634) c550tl c550tr
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x12d6b52d1a5a01b52d480696b4c3699a62c0030000), (unpackWindows 5 3 5 0x1516016c02a00028000), c550t⟩
theorem c550tll_closed : every (GhostNGram.checkLocal c550M c550S 2) c550tll.values = true := by
  decide +kernel
theorem c550tlr_closed : every (GhostNGram.checkLocal c550M c550S 2) c550tlr.values = true := by
  decide +kernel
theorem c550tl_closed : every (GhostNGram.checkLocal c550M c550S 2) c550tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22576155865) c550tll c550tlr (by decide +kernel) c550tll_closed c550tlr_closed
theorem c550trl_closed : every (GhostNGram.checkLocal c550M c550S 2) c550trl.values = true := by
  decide +kernel
theorem c550trr_closed : every (GhostNGram.checkLocal c550M c550S 2) c550trr.values = true := by
  decide +kernel
theorem c550tr_closed : every (GhostNGram.checkLocal c550M c550S 2) c550tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671116067) c550trl c550trr (by decide +kernel) c550trl_closed c550trr_closed
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 2) c550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24830307634) c550tl c550tr (by decide +kernel) c550tl_closed c550tr_closed
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 14219093217
noncomputable def c551tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccd33334ccf1303c40cf1303373330300c40330000c330300ccc000f1
noncomputable def c551tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccc0cc03f0c00f30030cc0f300e0cc38ccc2cc008c0c20c03b330e
noncomputable def c551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c551tl c551tr
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c551t⟩
theorem c551tl_closed : every (GhostNGram.checkLocal c551M c551S 2) c551tl.values = true := by
  decide +kernel
theorem c551tr_closed : every (GhostNGram.checkLocal c551M c551S 2) c551tr.values = true := by
  decide +kernel
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 2) c551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c551tl c551tr (by decide +kernel) c551tl_closed c551tr_closed
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 14219173217
noncomputable def c552tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32812a1c08ef361c87023bcd8aa1c08ef361d668000898000000006000006f2b1802d9a0002260002823bcd8
noncomputable def c552tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x54000030201511de6ae50e44779ab945511de6ae405b0011db500011de565405b000099943ac00026650eb0011db5
noncomputable def c552tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 106312321) c552tll c552tlr
noncomputable def c552trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa8a823b466721c000111aa8700004462a1c08ed198002ef2b40e2da60000c09d698000302000a0001038054477972e
noncomputable def c552trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x10eb00066cf721c001ac8ea870006b23016c0019b3c0028006b23aa2a08ed1990e4001176e45500045db8a870006b23
noncomputable def c552tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1961325999206) c552trl c552trr
noncomputable def c552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1160714912514) c552tl c552tr
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x23b8ef200477958000), (unpackWindows 13 3 5 0x21d6016d5455c8a9515aa1ce438a8722a8439002a00028000), c552t⟩
theorem c552tll_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tll.values = true := by
  decide +kernel
theorem c552tlr_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tlr.values = true := by
  decide +kernel
theorem c552tl_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 106312321) c552tll c552tlr (by decide +kernel) c552tll_closed c552tlr_closed
theorem c552trl_closed : every (GhostNGram.checkLocal c552M c552S 2) c552trl.values = true := by
  decide +kernel
theorem c552trr_closed : every (GhostNGram.checkLocal c552M c552S 2) c552trr.values = true := by
  decide +kernel
theorem c552tr_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1961325999206) c552trl c552trr (by decide +kernel) c552trl_closed c552trr_closed
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 2) c552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1160714912514) c552tl c552tr (by decide +kernel) c552tl_closed c552tr_closed
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 14219197217
noncomputable def c553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcfc300fc3c33038c03cf0f00203f70fd03c403030c3031c3c4c02
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c553t⟩
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 1) c553t.values = true := by
  decide +kernel
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 20619061217
noncomputable def c554tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33400d0334ff10fc73f1ffc40f100c703133c003003c30f0f3c30f1
noncomputable def c554tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ffc0300ff003f338003300cc0e300b00e000b3cd3f37fcdc008cce
noncomputable def c554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c554tl c554tr
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c554t⟩
theorem c554tl_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tl.values = true := by
  decide +kernel
theorem c554tr_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tr.values = true := by
  decide +kernel
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 1) c554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c554tl c554tr (by decide +kernel) c554tl_closed c554tr_closed
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 20619069217
noncomputable def c555tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f343cdcf34ff10fc73f1ffc40f100c703133c003003c30f0f3c30f1
noncomputable def c555tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ffc0300ff003f338003300f0ce30380ce0038002c008c02c038cce
noncomputable def c555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c555tl c555tr
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c555t⟩
theorem c555tl_closed : every (GhostNGram.checkLocal c555M c555S 1) c555tl.values = true := by
  decide +kernel
theorem c555tr_closed : every (GhostNGram.checkLocal c555M c555S 1) c555tr.values = true := by
  decide +kernel
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 1) c555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c555tl c555tr (by decide +kernel) c555tl_closed c555tr_closed
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 20619077217
noncomputable def c556tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x31c0c73f03fc3ff033c3cf000c00f0c3c03f0
noncomputable def c556tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xb3cd3f37fcd3fc7ff1c3c43f1cfc43cd
noncomputable def c556tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c556tll c556tlr
noncomputable def c556trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ce3f38ccef3383ce30380ce300800ec03b0ce
noncomputable def c556trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3fff00c03f000f003300f03f
noncomputable def c556tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c556trl c556trr
noncomputable def c556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c556tl c556tr
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c556t⟩
theorem c556tll_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tll.values = true := by
  decide +kernel
theorem c556tlr_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tlr.values = true := by
  decide +kernel
theorem c556tl_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c556tll c556tlr (by decide +kernel) c556tll_closed c556tlr_closed
theorem c556trl_closed : every (GhostNGram.checkLocal c556M c556S 1) c556trl.values = true := by
  decide +kernel
theorem c556trr_closed : every (GhostNGram.checkLocal c556M c556S 1) c556trr.values = true := by
  decide +kernel
theorem c556tr_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c556trl c556trr (by decide +kernel) c556trl_closed c556trr_closed
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 1) c556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c556tl c556tr (by decide +kernel) c556tl_closed c556tr_closed
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 20619093217
noncomputable def c557tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x16c000226400000032810001950ca0400019b9515b450033736235400cdcd800000000600000372a180000a0337362b5400cdcd8
noncomputable def c557tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x11688000302aa2c000232405400003022da20000c0805b19b98b9b46a66e6a8635a99b9aa1ad6a66e6a8628b00008c9
noncomputable def c557tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 783992724129) c557tll c557tlr
noncomputable def c557trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2d1a80cd4668d50001b4dab540006d362da2033519805419b972a000adca903a28d000091aaa34000246ad140006d36
noncomputable def c557trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b540012b6baa2c0019b1ed140012b6b8d50004adac05b00066c7ad6a03351980028006b23000adcbac8e28b00066c7
noncomputable def c557tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2429475935334) c557trl c557trr
noncomputable def c557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089678) c557tl c557tr
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x19b9019adca80030000), (unpackWindows 12 3 5 0xaa2d145805b56b58d6b68d4b68d6a88d5168a00028000), c557t⟩
theorem c557tll_closed : every (GhostNGram.checkLocal c557M c557S 2) c557tll.values = true := by
  decide +kernel
theorem c557tlr_closed : every (GhostNGram.checkLocal c557M c557S 2) c557tlr.values = true := by
  decide +kernel
theorem c557tl_closed : every (GhostNGram.checkLocal c557M c557S 2) c557tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 783992724129) c557tll c557tlr (by decide +kernel) c557tll_closed c557tlr_closed
theorem c557trl_closed : every (GhostNGram.checkLocal c557M c557S 2) c557trl.values = true := by
  decide +kernel
theorem c557trr_closed : every (GhostNGram.checkLocal c557M c557S 2) c557trr.values = true := by
  decide +kernel
theorem c557tr_closed : every (GhostNGram.checkLocal c557M c557S 2) c557tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2429475935334) c557trl c557trr (by decide +kernel) c557trl_closed c557trr_closed
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 2) c557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089678) c557tl c557tr (by decide +kernel) c557tl_closed c557tr_closed
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 20619101217
noncomputable def c558tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x19b9515016c000226400039a3281ad50033736000000032810000dca8a06d1400cdcd82d50033736000280cdcd80000000060000065cd1800150033736235400cdcd8
noncomputable def c558tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x11688000302000a00010380540000302aa2c0002324a8b19b98c92da20000c0a35a99b9aa1ad6a66e6a86d1a99b9aa145a266e6a8405a99b9aa12d6a66e6a8628b00008c9
noncomputable def c558tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 698063521) c558tll c558tlr
noncomputable def c558trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2d1a80cd4662d6a033519916880cd4660150dcbb4d8a8d19b993a016a0335198b540006d368d50001b4d800299b972a8a34000246aa8d000091ab450001b4dab540006d36
noncomputable def c558trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xad50004adac0543732b6bb450004adacb540012b6b8d50004adaca8b00066c78a2c0019b1c0028006b23ad6a0335198000372e697016c0019b1ea8b00066c7
noncomputable def c558tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2429475935334) c558trl c558trr
noncomputable def c558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 777835534) c558tl c558tr
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xcdcb72ecb9a03340030000), (unpackWindows 17 3 5 0x55168a2c545805b56b58d6a5ad6d1a80b545a35aa235416a8b45002a00028000), c558t⟩
theorem c558tll_closed : every (GhostNGram.checkLocal c558M c558S 2) c558tll.values = true := by
  decide +kernel
theorem c558tlr_closed : every (GhostNGram.checkLocal c558M c558S 2) c558tlr.values = true := by
  decide +kernel
theorem c558tl_closed : every (GhostNGram.checkLocal c558M c558S 2) c558tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 698063521) c558tll c558tlr (by decide +kernel) c558tll_closed c558tlr_closed
theorem c558trl_closed : every (GhostNGram.checkLocal c558M c558S 2) c558trl.values = true := by
  decide +kernel
theorem c558trr_closed : every (GhostNGram.checkLocal c558M c558S 2) c558trr.values = true := by
  decide +kernel
theorem c558tr_closed : every (GhostNGram.checkLocal c558M c558S 2) c558tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2429475935334) c558trl c558trr (by decide +kernel) c558trl_closed c558trr_closed
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 2) c558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 777835534) c558tl c558tr (by decide +kernel) c558tl_closed c558tr_closed
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 20619109217
noncomputable def c559tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x10fdb266400299fbba9000067ed8540000003281000107eca0405c00009999dd4033f78313500cfde02dd4033f78000280cfde0000000006000006e0fda00154033f782f7500cfde0
noncomputable def c559tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3f6c302000a0001438b8980003022ab067ee744055000030256260000c0af7b99fbba99ab00002744b7b99fbba9016e67eeea713b99fbba99dee67eeea6eac00009d1
noncomputable def c559tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1480046132137) c559tll c559tlr
noncomputable def c559trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb7b80cf56e9dee033d5b805b80cf56e2ab867ee90958980cf56ec4ee033d5ba7750006e3ebdd4001b8fb1350006e3ebab8000286808999fb8322dd4001b8f80553f70e3e
noncomputable def c559trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2f750014c730154fdd31ccb750014c730010fdc1f3f1350014c739dd400531ccaac00067cf9ab00019f3c0028006c2b000bb83d5b80006d8640301700019f3eeac00067cf
noncomputable def c559tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3262968034670) c559trl c559trr
noncomputable def c559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2658047887898) c559tl c559tr
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x67edfb86e0f019efdb00030000), (unpackWindows 18 3 5 0x2eac4d582ab002e2f7bcef72def89dc05bab13bdd53ba8b75626a015400200028000), c559t⟩
theorem c559tll_closed : every (GhostNGram.checkLocal c559M c559S 2) c559tll.values = true := by
  decide +kernel
theorem c559tlr_closed : every (GhostNGram.checkLocal c559M c559S 2) c559tlr.values = true := by
  decide +kernel
theorem c559tl_closed : every (GhostNGram.checkLocal c559M c559S 2) c559tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1480046132137) c559tll c559tlr (by decide +kernel) c559tll_closed c559tlr_closed
theorem c559trl_closed : every (GhostNGram.checkLocal c559M c559S 2) c559trl.values = true := by
  decide +kernel
theorem c559trr_closed : every (GhostNGram.checkLocal c559M c559S 2) c559trr.values = true := by
  decide +kernel
theorem c559tr_closed : every (GhostNGram.checkLocal c559M c559S 2) c559tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3262968034670) c559trl c559trr (by decide +kernel) c559trl_closed c559trr_closed
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 2) c559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2658047887898) c559tl c559tr (by decide +kernel) c559tl_closed c559tr_closed
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c560M : Machine 4 := unpackMachine4 20619117217
noncomputable def c560tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x8899fbba90000000ca0400019fb6150170000266637500cfde00000000060000280cfde04454033f782f7500cfde0
noncomputable def c560tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x56260000c0805500003022e260000c0a2ac00009d18dee67eeea6f7b99fbba9001067ee2c6eac00009d1
noncomputable def c560tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1175640325033) c560tll c560tlr
noncomputable def c560trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8dee033d5b808880cf56e446e033d5ba3750006e3e8ab8000286aeae0000a1a4454001b8faf750006e3e
noncomputable def c560trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbdd400531cd1150014c738dd400531ce2ac00067cf0000fdb100c0028006c2b01700019f3eeac00067cf
noncomputable def c560tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3262968034670) c560trl c560trr
noncomputable def c560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c560tl c560tr
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x33f6033c0030000), (unpackWindows 13 3 5 0x5d588ab002e2f7bc6f7446e0446f7546ea445400200028000), c560t⟩
theorem c560tll_closed : every (GhostNGram.checkLocal c560M c560S 2) c560tll.values = true := by
  decide +kernel
theorem c560tlr_closed : every (GhostNGram.checkLocal c560M c560S 2) c560tlr.values = true := by
  decide +kernel
theorem c560tl_closed : every (GhostNGram.checkLocal c560M c560S 2) c560tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1175640325033) c560tll c560tlr (by decide +kernel) c560tll_closed c560tlr_closed
theorem c560trl_closed : every (GhostNGram.checkLocal c560M c560S 2) c560trl.values = true := by
  decide +kernel
theorem c560trr_closed : every (GhostNGram.checkLocal c560M c560S 2) c560trr.values = true := by
  decide +kernel
theorem c560tr_closed : every (GhostNGram.checkLocal c560M c560S 2) c560tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3262968034670) c560trl c560trr (by decide +kernel) c560trl_closed c560trr_closed
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 2) c560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c560tl c560tr (by decide +kernel) c560tl_closed c560tr_closed
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 20619149217
noncomputable def c561tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fdffc43fdcfc70f10fc4ff1c0c7cf000c70f000c00f033c00f1
noncomputable def c561tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03f300c003c00fc03333b00e303b002fff4002300bcce
noncomputable def c561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c561tl c561tr
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c561t⟩
theorem c561tl_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tl.values = true := by
  decide +kernel
theorem c561tr_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tr.values = true := by
  decide +kernel
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 1) c561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c561tl c561tr (by decide +kernel) c561tl_closed c561tr_closed
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 20619173217
noncomputable def c562tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x19b9595ad50033736000000032810001958ca050e400cdcd800000000600000372b180000a0337361d5400cdcd8
noncomputable def c562tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x11688000302aa2c000232405400003022da20000c0ab5a99b9aa12a1c66e6a850ea99b9aa1756a66e6a85c8b00008c9
noncomputable def c562tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24427628697) c562tll c562tlr
noncomputable def c562trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x10ea80cd4667550001b4dab540006d362a1c033519805419b972e000adcad039c8d000091aaa3400024690e40006d36
noncomputable def c562trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xad50004adad0e40012b6b7550004adadc8b00066c7ad6a03351980028006b23016c0019b1ea8b00066c7
noncomputable def c562tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2017159074918) c562trl c562trr
noncomputable def c562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089678) c562tl c562tr
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x19b9019adcac0030000), (unpackWindows 13 3 5 0x5516722c02dab5abab543aa543ab543aa8439002a00028000), c562t⟩
theorem c562tll_closed : every (GhostNGram.checkLocal c562M c562S 2) c562tll.values = true := by
  decide +kernel
theorem c562tlr_closed : every (GhostNGram.checkLocal c562M c562S 2) c562tlr.values = true := by
  decide +kernel
theorem c562tl_closed : every (GhostNGram.checkLocal c562M c562S 2) c562tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24427628697) c562tll c562tlr (by decide +kernel) c562tll_closed c562tlr_closed
theorem c562trl_closed : every (GhostNGram.checkLocal c562M c562S 2) c562trl.values = true := by
  decide +kernel
theorem c562trr_closed : every (GhostNGram.checkLocal c562M c562S 2) c562trr.values = true := by
  decide +kernel
theorem c562tr_closed : every (GhostNGram.checkLocal c562M c562S 2) c562tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2017159074918) c562trl c562trr (by decide +kernel) c562trl_closed c562trr_closed
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 2) c562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089678) c562tl c562tr (by decide +kernel) c562tl_closed c562tr_closed
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 20619181217
noncomputable def c563tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c4cf000c00f0c3c3cf0
noncomputable def c563tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x8ffdfff43fdcfc4ff1ffc73fd
noncomputable def c563tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c563tll c563tlr
noncomputable def c563trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cec338ccef338c0e300800ec0380ce
noncomputable def c563trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffc0300ff0033f3bfce000cc03
noncomputable def c563tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c563trl c563trr
noncomputable def c563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c563tl c563tr
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c563t⟩
theorem c563tll_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tll.values = true := by
  decide +kernel
theorem c563tlr_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tlr.values = true := by
  decide +kernel
theorem c563tl_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c563tll c563tlr (by decide +kernel) c563tll_closed c563tlr_closed
theorem c563trl_closed : every (GhostNGram.checkLocal c563M c563S 1) c563trl.values = true := by
  decide +kernel
theorem c563trr_closed : every (GhostNGram.checkLocal c563M c563S 1) c563trr.values = true := by
  decide +kernel
theorem c563tr_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c563trl c563trr (by decide +kernel) c563trl_closed c563trr_closed
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 1) c563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c563tl c563tr (by decide +kernel) c563tl_closed c563tr_closed
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 20619189217
noncomputable def c564tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x43f6d9990000000ca0400019fb6950170000266617500cfde00000000060000280cfde09c14033f782f7500cfde0
noncomputable def c564tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3f6d30201540000c08b89800030256260000c0a0ac00009d19c2e67eeea617b99fbba9bdee67eeea6eac00009d1
noncomputable def c564tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1183290735529) c564tll c564tlr
noncomputable def c564trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x217b80cf56ebdd4001b8f913800cf56e9c2e033d5ba7050006e3e82b8000286aeae0000a1a022667ee0da1750006e3e
noncomputable def c564trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbdd400531ce7050014c7385d400531ce0ac00067cf0001b69900c0028006c2b01700019f3eeac00067cf
noncomputable def c564tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3262968034670) c564trl c564trr
noncomputable def c564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c564tl c564tr
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x19fb019efdb40030000), (unpackWindows 14 3 5 0x2eac415801717bde17bce17022689c2f7542ea9c1400200028000), c564t⟩
theorem c564tll_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tll.values = true := by
  decide +kernel
theorem c564tlr_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tlr.values = true := by
  decide +kernel
theorem c564tl_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1183290735529) c564tll c564tlr (by decide +kernel) c564tll_closed c564tlr_closed
theorem c564trl_closed : every (GhostNGram.checkLocal c564M c564S 2) c564trl.values = true := by
  decide +kernel
theorem c564trr_closed : every (GhostNGram.checkLocal c564M c564S 2) c564trr.values = true := by
  decide +kernel
theorem c564tr_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3262968034670) c564trl c564trr (by decide +kernel) c564trl_closed c564trr_closed
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 2) c564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c564tl c564tr (by decide +kernel) c564tl_closed c564tr_closed
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 20619197217
noncomputable def c565t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc3300ff30020c0383003003c403fd000c030f0300c4c002
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c565t⟩
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 2) c565t.values = true := by
  decide +kernel
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 21899045217
noncomputable def c566t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03f300cc0ef03bc03c008cf1f3c40f100c3031c3c4c02
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c566t⟩
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 1) c566t.values = true := by
  decide +kernel
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 24459053217
noncomputable def c567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f330c03f030cc0e300f0c3c00800dc0340f100c3031c3c4c02
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c567t⟩
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 1) c567t.values = true := by
  decide +kernel
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 24459093217
noncomputable def c568tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccd00334c0cd333c4c0f1033c4c00d300c43330cccc33030000c0303000cc000f1
noncomputable def c568tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc03f0c30f30c30cc0c3003cc00f33030cc38300ecc038c0c23000b30023330b330e
noncomputable def c568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c568tl c568tr
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c568t⟩
theorem c568tl_closed : every (GhostNGram.checkLocal c568M c568S 2) c568tl.values = true := by
  decide +kernel
theorem c568tr_closed : every (GhostNGram.checkLocal c568M c568S 2) c568tr.values = true := by
  decide +kernel
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 2) c568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c568tl c568tr (by decide +kernel) c568tl_closed c568tr_closed
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 24459173217
noncomputable def c569tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5b00008992a1c6ee6a8400000032810001958ca040001bb9595439003773a1d5400ddce800000000600000772b180000a03773a2b5400ddce8
noncomputable def c569tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x45a20000c0aa8b00008c901500000c08b6880003027234001bad6a8d0006eb5756a6ee6a86b5a9bb9aa10174001bad5c8b00008c9
noncomputable def c569tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1162488814241) c569tll c569tlr
noncomputable def c569trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d540006776ad500019dd9d5a80dd466ad6a03751990e4000677601506ee5cb8a8700dd466000bdcad039c87000091aaa1c00024690ea80dd466
noncomputable def c569trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xad50033756c00280cdd5b4390033756dd5400cdd5b016c0019b1dc8b00066c74390004acedd540012b3bad50004aceea8b00066c7
noncomputable def c569tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671116067) c569trl c569trr
noncomputable def c569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089678) c569tl c569tr
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xdd3773dcac0030000), (unpackWindows 13 3 5 0x5516722c02dab5abab543aa543ab543aa8439002a00028000), c569t⟩
theorem c569tll_closed : every (GhostNGram.checkLocal c569M c569S 2) c569tll.values = true := by
  decide +kernel
theorem c569tlr_closed : every (GhostNGram.checkLocal c569M c569S 2) c569tlr.values = true := by
  decide +kernel
theorem c569tl_closed : every (GhostNGram.checkLocal c569M c569S 2) c569tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1162488814241) c569tll c569tlr (by decide +kernel) c569tll_closed c569tlr_closed
theorem c569trl_closed : every (GhostNGram.checkLocal c569M c569S 2) c569trl.values = true := by
  decide +kernel
theorem c569trr_closed : every (GhostNGram.checkLocal c569M c569S 2) c569trr.values = true := by
  decide +kernel
theorem c569tr_closed : every (GhostNGram.checkLocal c569M c569S 2) c569tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671116067) c569trl c569trr (by decide +kernel) c569trl_closed c569trr_closed
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 2) c569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089678) c569tl c569tr (by decide +kernel) c569tl_closed c569tr_closed
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 395045237
noncomputable def c570t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3038c0303c40300033002
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c570t⟩
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 1) c570t.values = true := by
  decide +kernel
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 1675045257
noncomputable def c571t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3008c0e300c0f100c000c00c7002
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c571t⟩
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 1) c571t.values = true := by
  decide +kernel
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 2955045257
noncomputable def c572t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3008c0e300c0f100c000c00c7002
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c572t⟩
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 1) c572t.values = true := by
  decide +kernel
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 4235045257
noncomputable def c573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03003cc02303800303c400200c000c00c7002
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c573t⟩
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 1) c573t.values = true := by
  decide +kernel
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 5515045257
noncomputable def c574t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0e000cc0303c700200c000c00c4c02
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c574t⟩
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 1) c574t.values = true := by
  decide +kernel
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 8075045257
noncomputable def c575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3008c0e300c0f100c000c00c7002
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c575t⟩
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 1) c575t.values = true := by
  decide +kernel
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 9355045257
noncomputable def c576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3008c0e300c0f100c000c00c7002
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c576t⟩
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 1) c576t.values = true := by
  decide +kernel
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 10635045257
noncomputable def c577t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03003cc02303800303c400200c000c00c7002
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c577t⟩
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 1) c577t.values = true := by
  decide +kernel
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 11915045257
noncomputable def c578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0e000cc0303c700200c000c00c4c02
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c578t⟩
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 1) c578t.values = true := by
  decide +kernel
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 15755045257
noncomputable def c579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c703130c7c313033c0c00c000cc030031
noncomputable def c579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc03fc0fcc3f3038c03c008c02f00bc03
noncomputable def c579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c579tl c579tr
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c579t⟩
theorem c579tl_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tl.values = true := by
  decide +kernel
theorem c579tr_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tr.values = true := by
  decide +kernel
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 1) c579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c579tl c579tr (by decide +kernel) c579tl_closed c579tr_closed
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 17035045257
noncomputable def c580t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3008c0e300c0f100c000c00c7002
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c580t⟩
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 1) c580t.values = true := by
  decide +kernel
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 18315045257
noncomputable def c581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3008c0e300c0f100c000c00c7002
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c581t⟩
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 1) c581t.values = true := by
  decide +kernel
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 22155045257
noncomputable def c582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3008c0e300c0f100c000c00c7002
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c582t⟩
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 1) c582t.values = true := by
  decide +kernel
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 23435045257
noncomputable def c583tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf02c008c02cc0833100c000c00c40f1
noncomputable def c583tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0c0cf0300fcf0ec308cc23038c03
noncomputable def c583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c583tl c583tr
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c583t⟩
theorem c583tl_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tl.values = true := by
  decide +kernel
theorem c583tr_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tr.values = true := by
  decide +kernel
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 1) c583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c583tl c583tr (by decide +kernel) c583tl_closed c583tr_closed
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 24715045257
noncomputable def c584tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330203c7002300803100c03300030331
noncomputable def c584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3c0c0c300fcf0ec308cc23038c03
noncomputable def c584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c584tl c584tr
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c584t⟩
theorem c584tl_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tl.values = true := by
  decide +kernel
theorem c584tr_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tr.values = true := by
  decide +kernel
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 1) c584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c584tl c584tr (by decide +kernel) c584tl_closed c584tr_closed
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 395045277
noncomputable def c585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300cc0e000c00200c000c03c7002
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c585t⟩
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 1) c585t.values = true := by
  decide +kernel
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 395045297
noncomputable def c586t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc03303800303c40300033002
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c586t⟩
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 1) c586t.values = true := by
  decide +kernel
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 395045337
noncomputable def c587t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3038c0303c40300033002
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c587t⟩
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 1) c587t.values = true := by
  decide +kernel
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 1675045357
noncomputable def c588t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3008c0e300c0f100c000c00c7002
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c588t⟩
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 1) c588t.values = true := by
  decide +kernel
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 2955045357
noncomputable def c589t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3008c0e300c0f100c000c00c7002
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c589t⟩
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 1) c589t.values = true := by
  decide +kernel
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 4235045357
noncomputable def c590t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03003cc02303800303c400200c000c00c7002
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c590t⟩
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 1) c590t.values = true := by
  decide +kernel
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 5515045357
noncomputable def c591t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0e000cc0303c700200c000c00c4c02
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c591t⟩
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 1) c591t.values = true := by
  decide +kernel
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 8075045357
noncomputable def c592t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3008c0e300c0f100c000c00c7002
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c592t⟩
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 1) c592t.values = true := by
  decide +kernel
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 9355045357
noncomputable def c593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3008c0e300c0f100c000c00c7002
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c593t⟩
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 1) c593t.values = true := by
  decide +kernel
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 10635045357
noncomputable def c594t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03003cc02303800303c400200c000c00c7002
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c594t⟩
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 1) c594t.values = true := by
  decide +kernel
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 11915045357
noncomputable def c595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0e000cc0303c700200c000c00c4c02
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c595t⟩
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 1) c595t.values = true := by
  decide +kernel
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 15755045357
noncomputable def c596tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3000bf031003c43031000c0000c000c4f031
noncomputable def c596tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0fc303f3c0fc30033c00bf0020c038003f
noncomputable def c596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c596tl c596tr
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c596t⟩
theorem c596tl_closed : every (GhostNGram.checkLocal c596M c596S 2) c596tl.values = true := by
  decide +kernel
theorem c596tr_closed : every (GhostNGram.checkLocal c596M c596S 2) c596tr.values = true := by
  decide +kernel
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 2) c596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c596tl c596tr (by decide +kernel) c596tl_closed c596tr_closed
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 17035045357
noncomputable def c597t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3008c0e300c0f100c000c00c7002
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c597t⟩
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 1) c597t.values = true := by
  decide +kernel
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 18315045357
noncomputable def c598t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3008c0e300c0f100c000c00c7002
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c598t⟩
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 1) c598t.values = true := by
  decide +kernel
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 22155045357
noncomputable def c599t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3008c0e300c0f100c000c00c7002
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c599t⟩
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 1) c599t.values = true := by
  decide +kernel
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 23435045357
noncomputable def c600t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3033c0cf0ec308c0e300cf02300b30203c40300030031c0080c2
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c600t⟩
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 1) c600t.values = true := by
  decide +kernel
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 24715045357
noncomputable def c601t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf03030cf0ec308c0e300f302c008c0200c40300cc000c03c4f02
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c601t⟩
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 1) c601t.values = true := by
  decide +kernel
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 395045377
noncomputable def c602t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300cc0e000c00200c000c03c7002
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c602t⟩
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 1) c602t.values = true := by
  decide +kernel
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 395045397
noncomputable def c603t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc03303800303c40300033002
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c603t⟩
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 1) c603t.values = true := by
  decide +kernel
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 395109437
noncomputable def c604t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf03000cc03303b302c308f0ec0080f10334f3000c0c3000f0302
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c604t⟩
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 1) c604t.values = true := by
  decide +kernel
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 395117437
noncomputable def c605t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cf033c3b0c23038c03c0080f10334f3000c0c3000f3302
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c605t⟩
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 1) c605t.values = true := by
  decide +kernel
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 395189437
noncomputable def c606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0cc030c0cc0e0f0b3c23c3b30203f700200f003030c0f3003c70c2
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c606t⟩
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 1) c606t.values = true := by
  decide +kernel
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 395197437
noncomputable def c607t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cc033c0cc0ec30b3c23c3b00203c40fd3cc003030c033000f3302
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c607t⟩
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 1) c607t.values = true := by
  decide +kernel
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 1675045457
noncomputable def c608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf130c7c3103c4c3c00c303000f3c3c
noncomputable def c608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc03303fc0ec00bc023038c03
noncomputable def c608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c608tl c608tr
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c608t⟩
theorem c608tl_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tl.values = true := by
  decide +kernel
theorem c608tr_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tr.values = true := by
  decide +kernel
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 1) c608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c608tl c608tr (by decide +kernel) c608tl_closed c608tr_closed
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 2955045457
noncomputable def c609t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303c00fc03cc0e300bc02300f0f130c40f100c403000f303cc0c7002
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c609t⟩
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 1) c609t.values = true := by
  decide +kernel
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 4235045457
noncomputable def c610t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ff008c0e300c0f100c003c30c7002
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c610t⟩
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 1) c610t.values = true := by
  decide +kernel
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 8075045457
noncomputable def c611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ff008c0e300c0f100c003c30c7002
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c611t⟩
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 1) c611t.values = true := by
  decide +kernel
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 10635045457
noncomputable def c612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300cc0f0038c0e000c002c008c3100c003c03c7c02
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c612t⟩
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 1) c612t.values = true := by
  decide +kernel
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 11915045457
noncomputable def c613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303cc0e000cc0303c700200c003c30c7c02
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c613t⟩
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 1) c613t.values = true := by
  decide +kernel
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 15755045457
noncomputable def c614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f300fc02303bc0303c4c31f0c4c3c00c003cf0f3002
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c614t⟩
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 1) c614t.values = true := by
  decide +kernel
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 17035045457
noncomputable def c615t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff008c0e300c0f100c003c30c7002
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c615t⟩
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 1) c615t.values = true := by
  decide +kernel
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 18315045457
noncomputable def c616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f300fc02303bc0303c4c31f0c4c3c00c003cf0f3002
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c616t⟩
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 1) c616t.values = true := by
  decide +kernel
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 23435045457
noncomputable def c617t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0330fc0ce0038c0e000c002c008c3100c003c03c7c02
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c617t⟩
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 1) c617t.values = true := by
  decide +kernel
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 24715045457
noncomputable def c618tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f02c30b002f00b30230c4f3100c033000f00f1
noncomputable def c618tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c330fcf3f3c38c03cf0bfc23038f03
noncomputable def c618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c618tl c618tr
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c618t⟩
theorem c618tl_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tl.values = true := by
  decide +kernel
theorem c618tr_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tr.values = true := by
  decide +kernel
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 1) c618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c618tl c618tr (by decide +kernel) c618tl_closed c618tr_closed
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 1675045477
noncomputable def c619t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc0e300f00200c003c03c4c02
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c619t⟩
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 1) c619t.values = true := by
  decide +kernel
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 2955045477
noncomputable def c620t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3008c0e300c0f100c003c00c7002
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c620t⟩
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 1) c620t.values = true := by
  decide +kernel
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 4235045477
noncomputable def c621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0e000cc03000b00200c003c03c4c02
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c621t⟩
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 1) c621t.values = true := by
  decide +kernel
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 5515045477
noncomputable def c622t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3038003300f00200c003c03c4c02
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c622t⟩
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 1) c622t.values = true := by
  decide +kernel
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 8075045477
noncomputable def c623t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc0e300f00200c003c03c4c02
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c623t⟩
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 1) c623t.values = true := by
  decide +kernel
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 9355045477
noncomputable def c624t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3008c0e300c0f100c003c00c7002
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c624t⟩
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 1) c624t.values = true := by
  decide +kernel
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 10635045477
noncomputable def c625t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0e000cc03000b00200c003c03c4c02
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c625t⟩
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 1) c625t.values = true := by
  decide +kernel
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 11915045477
noncomputable def c626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3038003300f00200c003c03c4c02
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c626t⟩
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 1) c626t.values = true := by
  decide +kernel
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 15755045477
noncomputable def c627t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fcc03f008c0ef00f002f0c40f1f0f003000f0c3c30c4c02
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c627t⟩
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 1) c627t.values = true := by
  decide +kernel
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 17035045477
noncomputable def c628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0e300f00200c003c03c4c02
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c628t⟩
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 1) c628t.values = true := by
  decide +kernel
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 18315045477
noncomputable def c629t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0e300f00200c003c03c4c02
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c629t⟩
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 1) c629t.values = true := by
  decide +kernel
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 22155045477
noncomputable def c630t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0e300f00200c003c03c4c02
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c630t⟩
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 1) c630t.values = true := by
  decide +kernel
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 23435045477
noncomputable def c631t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0c0cf033c3b0c23038c033c08c02cc080f100c003cc0080c2
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c631t⟩
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 1) c631t.values = true := by
  decide +kernel
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 24715045477
noncomputable def c632t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3c0c0c33c3b0c23038c03cc0b002300803c00c033003c4f02
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c632t⟩
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 1) c632t.values = true := by
  decide +kernel
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 395045497
noncomputable def c633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3038c0303c403000f3002
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c633t⟩
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 1) c633t.values = true := by
  decide +kernel
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 395109537
noncomputable def c634tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330080302c0008c002c300800f100fc400f0000c03030000f000cd
noncomputable def c634tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc030f00cc0030c00c0c03330383c0e30c08c00e0c03830ce
noncomputable def c634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197378) c634tl c634tr
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c634t⟩
theorem c634tl_closed : every (GhostNGram.checkLocal c634M c634S 2) c634tl.values = true := by
  decide +kernel
theorem c634tr_closed : every (GhostNGram.checkLocal c634M c634S 2) c634tr.values = true := by
  decide +kernel
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 2) c634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197378) c634tl c634tr (by decide +kernel) c634tl_closed c634tr_closed
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 395117537
noncomputable def c635tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3008cc0200337000230008003c003c40c30000c03030003c003f1
noncomputable def c635tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0300c0cc0030c00ccc03330383c0e30c08c00e0c03830ce
noncomputable def c635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197378) c635tl c635tr
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c635t⟩
theorem c635tl_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tl.values = true := by
  decide +kernel
theorem c635tr_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tr.values = true := by
  decide +kernel
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 2) c635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197378) c635tl c635tr (by decide +kernel) c635tl_closed c635tr_closed
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 395189537
noncomputable def c636tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3008cc02003f7000230008003c003c40c30000c03030003c003f1
noncomputable def c636tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00c0f033000c30033300ccc0e0f038c00e33c0803c20c03830ce
noncomputable def c636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200450) c636tl c636tr
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c636t⟩
theorem c636tl_closed : every (GhostNGram.checkLocal c636M c636S 2) c636tl.values = true := by
  decide +kernel
theorem c636tr_closed : every (GhostNGram.checkLocal c636M c636S 2) c636tr.values = true := by
  decide +kernel
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 2) c636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200450) c636tl c636tr (by decide +kernel) c636tl_closed c636tr_closed
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 395197537
noncomputable def c637tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3008cc02c000803f1003f4c002003c4003c030f00f30000c03030003c00cf1
noncomputable def c637tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0c03c33300cc0030c00c3c030fc38cc0e0f038c00e33c08c3c20c03830ce
noncomputable def c637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200450) c637tl c637tr
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c637t⟩
theorem c637tl_closed : every (GhostNGram.checkLocal c637M c637S 2) c637tl.values = true := by
  decide +kernel
theorem c637tr_closed : every (GhostNGram.checkLocal c637M c637S 2) c637tr.values = true := by
  decide +kernel
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 2) c637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200450) c637tl c637tr (by decide +kernel) c637tl_closed c637tr_closed
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 395045557
noncomputable def c638t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3038c0303c403000f3002
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c638t⟩
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 1) c638t.values = true := by
  decide +kernel
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 395045577
noncomputable def c639t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cf033038f0e300f30203080f100c003cc00b0c2
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c639t⟩
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 1) c639t.values = true := by
  decide +kernel
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 395045597
noncomputable def c640t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0c0c33038f0e300f002cc0803c00c033003c70c2
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c640t⟩
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 1) c640t.values = true := by
  decide +kernel
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 459053217
noncomputable def c641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3038c03003403003c7002
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c641t⟩
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 1) c641t.values = true := by
  decide +kernel
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 8139061217
noncomputable def c642t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3008c0e300c00d00c003103c7002
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c642t⟩
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 1) c642t.values = true := by
  decide +kernel
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 8139069217
noncomputable def c643t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03003cc023038003003400200c003103c7002
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c643t⟩
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 1) c643t.values = true := by
  decide +kernel
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 8139077217
noncomputable def c644t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0e000cc03003700200c003103c4c02
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c644t⟩
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 1) c644t.values = true := by
  decide +kernel
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 459093217
noncomputable def c645t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3038c03003403003c7002
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c645t⟩
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 1) c645t.values = true := by
  decide +kernel
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 8139101217
noncomputable def c646t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3008c0e300c00d00c003103c7002
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c646t⟩
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 1) c646t.values = true := by
  decide +kernel
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 8139109217
noncomputable def c647t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03003cc023038003003400200c003103c7002
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c647t⟩
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 1) c647t.values = true := by
  decide +kernel
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 8139117217
noncomputable def c648t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0e000cc03003700200c003103c4c02
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c648t⟩
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 1) c648t.values = true := by
  decide +kernel
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 459133237
noncomputable def c649tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf40f133c7cf1f0c0c0c00c303030c3c0c
noncomputable def c649tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03303bc0e300fcfdf0f40fd33f7002
noncomputable def c649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c649tl c649tr
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c649t⟩
theorem c649tl_closed : every (GhostNGram.checkLocal c649M c649S 1) c649tl.values = true := by
  decide +kernel
theorem c649tr_closed : every (GhostNGram.checkLocal c649M c649S 1) c649tr.values = true := by
  decide +kernel
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 1) c649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c649tl c649tr (by decide +kernel) c649tl_closed c649tr_closed
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 459133277
noncomputable def c650t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0303f700230380f100c0c30303003d
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c650t⟩
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 1) c650t.values = true := by
  decide +kernel
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 459133337
noncomputable def c651t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c0fdc008c0e30300f100c0c30003003d
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c651t⟩
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 1) c651t.values = true := by
  decide +kernel
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 459133357
noncomputable def c652t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0303f700230380f100c0c30303003d
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c652t⟩
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 1) c652t.values = true := by
  decide +kernel
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 459133437
noncomputable def c653t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00cc0e300fcfd03f4cfdc008c3d03c403d30f003030c3c30f0f3c3d
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c653t⟩
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 1) c653t.values = true := by
  decide +kernel
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 459133497
noncomputable def c654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00cc0e300fcfd03f4cfdc008c3d03c403d30f003030c3c30f0f3c3d
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c654t⟩
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 1) c654t.values = true := by
  decide +kernel
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 459133557
noncomputable def c655t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0303f700230380f100c0c3030f003d
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c655t⟩
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 1) c655t.values = true := by
  decide +kernel
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 8139149217
noncomputable def c656t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc0e300f00200c00f100f4c02
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c656t⟩
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 1) c656t.values = true := by
  decide +kernel
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 459157217
noncomputable def c657t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3038c0300f403003c7002
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c657t⟩
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 1) c657t.values = true := by
  decide +kernel
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 3019173217
noncomputable def c658tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x18c88000302000a000103805600d88e163180002324ac600068c901500000c0800000d6595631800022640000003281000000006000001acb1800001658ca040029b16aa1
noncomputable def c658tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5600d2647000a6c6195cac600126472b18001991d8c600066476318004991cac88006962000a001ac8ca870006c5a6322000246805400d672e016a036316805400d8b3b
noncomputable def c658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 699184142) c658tl c658tr
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xd801ac6b2c0030000), (unpackWindows 6 3 5 0x18c6158c015802a00028000), c658t⟩
theorem c658tl_closed : every (GhostNGram.checkLocal c658M c658S 2) c658tl.values = true := by
  decide +kernel
theorem c658tr_closed : every (GhostNGram.checkLocal c658M c658S 2) c658tr.values = true := by
  decide +kernel
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 2) c658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 699184142) c658tl c658tr (by decide +kernel) c658tl_closed c658tr_closed
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
noncomputable def c659M : Machine 4 := unpackMachine4 4299173217
noncomputable def c659t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300f3000c30030c038f0023003830cec000803f1000f43031000c000f0003c4c002
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c659t⟩
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 2) c659t.values = true := by
  decide +kernel
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 5579173217
noncomputable def c660t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300f3000c30030c038f0023003830cec000803f1000f43031000c000f0003c4c002
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c660t⟩
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 2) c660t.values = true := by
  decide +kernel
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 9419173217
noncomputable def c661t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300f3000c30030c038f0023003830cec000803f1000f43031000c000f0003c4c002
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c661t⟩
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 2) c661t.values = true := by
  decide +kernel
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 10699173217
noncomputable def c662tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30008003d0000b00020c0c400f1000c000f0000c403f1
noncomputable def c662tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03cc0030c00c000f0c03830ce3c008000e300380003
noncomputable def c662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c662tl c662tr
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c662t⟩
theorem c662tl_closed : every (GhostNGram.checkLocal c662M c662S 2) c662tl.values = true := by
  decide +kernel
theorem c662tr_closed : every (GhostNGram.checkLocal c662M c662S 2) c662tr.values = true := by
  decide +kernel
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 2) c662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c662tl c662tr (by decide +kernel) c662tl_closed c662tr_closed
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 11979173217
noncomputable def c663tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00200fc4003dc00083031000c000f0000c400f1
noncomputable def c663tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f3000c30030003c30ce3c008c00e0c0380003
noncomputable def c663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c663tl c663tr
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c663t⟩
theorem c663tl_closed : every (GhostNGram.checkLocal c663M c663S 2) c663tl.values = true := by
  decide +kernel
theorem c663tr_closed : every (GhostNGram.checkLocal c663M c663S 2) c663tr.values = true := by
  decide +kernel
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 2) c663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c663tl c663tr (by decide +kernel) c663tl_closed c663tr_closed
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 15819173217
noncomputable def c664tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3000803f1000f700023c0c7f031000c000f00c0c400f1
noncomputable def c664tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03f0c00c303f3c0fc30cefc008c00e0c038c003
noncomputable def c664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c664tl c664tr
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3300), c664t⟩
theorem c664tl_closed : every (GhostNGram.checkLocal c664M c664S 2) c664tl.values = true := by
  decide +kernel
theorem c664tr_closed : every (GhostNGram.checkLocal c664M c664S 2) c664tr.values = true := by
  decide +kernel
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 2) c664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c664tl c664tr (by decide +kernel) c664tl_closed c664tr_closed
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 17099173217
noncomputable def c665t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303f3000c30030c038f0023003830cec000803f1000f43031000c000f0003c4c002
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c665t⟩
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 2) c665t.values = true := by
  decide +kernel
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 23499173217
noncomputable def c666tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc000803f1000f400020c0c40c31000c000f0000c400f1
noncomputable def c666tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303020f008fc0200c0b0c020c008f00203008cc02
noncomputable def c666tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c666tll c666tlr
noncomputable def c666trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc338cc0e0f03800ce30038300e0cc0800c2000380c0e
noncomputable def c666trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f00c0c003f0c0fccc033000c30030300c3c03
noncomputable def c666tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c666trl c666trr
noncomputable def c666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49922) c666tl c666tr
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c666t⟩
theorem c666tll_closed : every (GhostNGram.checkLocal c666M c666S 2) c666tll.values = true := by
  decide +kernel
theorem c666tlr_closed : every (GhostNGram.checkLocal c666M c666S 2) c666tlr.values = true := by
  decide +kernel
theorem c666tl_closed : every (GhostNGram.checkLocal c666M c666S 2) c666tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c666tll c666tlr (by decide +kernel) c666tll_closed c666tlr_closed
theorem c666trl_closed : every (GhostNGram.checkLocal c666M c666S 2) c666trl.values = true := by
  decide +kernel
theorem c666trr_closed : every (GhostNGram.checkLocal c666M c666S 2) c666trr.values = true := by
  decide +kernel
theorem c666tr_closed : every (GhostNGram.checkLocal c666M c666S 2) c666tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c666trl c666trr (by decide +kernel) c666trl_closed c666trr_closed
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 2) c666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49922) c666tl c666tr (by decide +kernel) c666tl_closed c666tr_closed
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 24779173217
noncomputable def c667tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30008f00200fc4003dc0008033103cc43031000c000f00f0c400f1
noncomputable def c667tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30c2c3308cf023fc0b00c230c08f30233008fc02c0c0b0f02
noncomputable def c667tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199682) c667tll c667tlr
noncomputable def c667trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cce3000cc30e33c3830ce0c038cc0ec0f0833c2300383c0e
noncomputable def c667trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f003fc303f0f0fc033f33c0c0cc33300c3c0330c0c03c3
noncomputable def c667tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12291) c667trl c667trr
noncomputable def c667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15554) c667tl c667tr
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c667t⟩
theorem c667tll_closed : every (GhostNGram.checkLocal c667M c667S 2) c667tll.values = true := by
  decide +kernel
theorem c667tlr_closed : every (GhostNGram.checkLocal c667M c667S 2) c667tlr.values = true := by
  decide +kernel
theorem c667tl_closed : every (GhostNGram.checkLocal c667M c667S 2) c667tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199682) c667tll c667tlr (by decide +kernel) c667tll_closed c667tlr_closed
theorem c667trl_closed : every (GhostNGram.checkLocal c667M c667S 2) c667trl.values = true := by
  decide +kernel
theorem c667trr_closed : every (GhostNGram.checkLocal c667M c667S 2) c667trr.values = true := by
  decide +kernel
theorem c667tr_closed : every (GhostNGram.checkLocal c667M c667S 2) c667tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12291) c667trl c667trr (by decide +kernel) c667trl_closed c667trr_closed
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 2) c667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15554) c667tl c667tr (by decide +kernel) c667tl_closed c667tr_closed
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 459181217
noncomputable def c668t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3038c0300f403003c7002
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c668t⟩
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 1) c668t.values = true := by
  decide +kernel
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 8139189217
noncomputable def c669t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3033c0cf0ec308c0e300cf02300b30200f403000c40f1c0080c2
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c669t⟩
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 1) c669t.values = true := by
  decide +kernel
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 8139197217
noncomputable def c670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c30f300cc0e3c38f03c30b002cc080f100c033100f4cc2
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c670t⟩
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 1) c670t.values = true := by
  decide +kernel
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 14539197217
noncomputable def c671t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f030c3c33038cc23f08c030ff40f100f4ff000c0cf00cc7002
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c671t⟩
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 1) c671t.values = true := by
  decide +kernel
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 523045217
noncomputable def c672t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300cc0e000f00200c00f1000800e
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c672t⟩
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 1) c672t.values = true := by
  decide +kernel
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 8267045217
noncomputable def c673t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x300c00fc00803003c4c0e
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c673t⟩
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 1) c673t.values = true := by
  decide +kernel
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 9547045217
noncomputable def c674t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc0e300f00200c003103c4c02
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c674t⟩
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 1) c674t.values = true := by
  decide +kernel
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 14667093217
noncomputable def c675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0c03f3c3b0c23038c03c0080f1033433000c0c303cc3302
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c675t⟩
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 1) c675t.values = true := by
  decide +kernel
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 14667173217
noncomputable def c676tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x43100742908002c27740e43100001c68002800040e0001084eeb40540000302000a69dd0380004ee32810017484270000000032810016001a7000000000180000069dc60000042771800016e84270000000d3bad
noncomputable def c676tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5442908332a19485208c05401d0833000b484208ca86000e823000ae84208ca863a148230001084165c054421365e0000034165ca86521044e2a180019138a863a1044e0150034d9780028006823
noncomputable def c676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1152194775618) c676tl c676tr
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x427734ef4851d0a421301a70a429083a1003a000380030000), (unpackWindows 4 3 5 0x2a1802a00028000), c676t⟩
theorem c676tl_closed : every (GhostNGram.checkLocal c676M c676S 2) c676tl.values = true := by
  decide +kernel
theorem c676tr_closed : every (GhostNGram.checkLocal c676M c676S 2) c676tr.values = true := by
  decide +kernel
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 2) c676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1152194775618) c676tl c676tr (by decide +kernel) c676tl_closed c676tr_closed
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 14667197217
noncomputable def c677tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30b002cc080f100c0c303cc00fd
noncomputable def c677tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf030f0cc033038f0e000c303
noncomputable def c677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c677tl c677tr
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c677t⟩
theorem c677tl_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tl.values = true := by
  decide +kernel
theorem c677tr_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tr.values = true := by
  decide +kernel
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 1) c677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c677tl c677tr (by decide +kernel) c677tl_closed c677tr_closed
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 21067045217
noncomputable def c678t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00c003f0c03830ce3000f00023000800f1000c000f000fc4c00e
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c678t⟩
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 2) c678t.values = true := by
  decide +kernel
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 22347045217
noncomputable def c679t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x300c03fc00803003c4c0e
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c679t⟩
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 1) c679t.values = true := by
  decide +kernel
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 8395061217
noncomputable def c680tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xdc0370f133c7cf1f0c003100c303030c00f1
noncomputable def c680tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03fc0e30cfc33c008c02c334ccdf334c0e
noncomputable def c680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c680tl c680tr
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c680t⟩
theorem c680tl_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tl.values = true := by
  decide +kernel
theorem c680tr_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tr.values = true := by
  decide +kernel
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 1) c680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c680tl c680tr (by decide +kernel) c680tl_closed c680tr_closed
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 21195061217
noncomputable def c681tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133c3cf000c40f000c0c30f0c30f0
noncomputable def c681tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33700d0337ff10fc73f13fc400d
noncomputable def c681tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c681tll c681tlr
noncomputable def c681trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300e000b0023008fcdf3343cdcf37fcd
noncomputable def c681trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffc3300ff033333bcce00ccc33
noncomputable def c681tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c681trl c681trr
noncomputable def c681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c681tl c681tr
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c681t⟩
theorem c681tll_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tll.values = true := by
  decide +kernel
theorem c681tlr_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tlr.values = true := by
  decide +kernel
theorem c681tl_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c681tll c681tlr (by decide +kernel) c681tll_closed c681tlr_closed
theorem c681trl_closed : every (GhostNGram.checkLocal c681M c681S 1) c681trl.values = true := by
  decide +kernel
theorem c681trr_closed : every (GhostNGram.checkLocal c681M c681S 1) c681trr.values = true := by
  decide +kernel
theorem c681tr_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c681trl c681trr (by decide +kernel) c681trl_closed c681trr_closed
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 1) c681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c681tl c681tr (by decide +kernel) c681tl_closed c681tr_closed
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 715093257
noncomputable def c682t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf00230380f100c3c300c30ccd
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c682t⟩
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 1) c682t.values = true := by
  decide +kernel
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 715093377
noncomputable def c683tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10337cf0ffc030c0cc0f3000c0c30f0c3f30
noncomputable def c683tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc333cccc0e3c38033cc0b0c23f34002c00b3c2
noncomputable def c683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c683tl c683tr
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c683t⟩
theorem c683tl_closed : every (GhostNGram.checkLocal c683M c683S 1) c683tl.values = true := by
  decide +kernel
theorem c683tr_closed : every (GhostNGram.checkLocal c683M c683S 1) c683tr.values = true := by
  decide +kernel
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 1) c683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c683tl c683tr (by decide +kernel) c683tl_closed c683tr_closed
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 715093397
noncomputable def c684tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10337cf0ffc030c0cc0f3000c0c30f0c3f30
noncomputable def c684tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccf0e00ccc33c30b3c23f37002cc08c0e
noncomputable def c684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c684tl c684tr
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c684t⟩
theorem c684tl_closed : every (GhostNGram.checkLocal c684M c684S 1) c684tl.values = true := by
  decide +kernel
theorem c684tr_closed : every (GhostNGram.checkLocal c684M c684S 1) c684tr.values = true := by
  decide +kernel
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 1) c684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c684tl c684tr (by decide +kernel) c684tl_closed c684tr_closed
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 715093457
noncomputable def c685t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f038c33c008ccdf334c0e33c7f3c03c433c00c3c303cf3cf1
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c685t⟩
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 1) c685t.values = true := by
  decide +kernel
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 715093497
noncomputable def c686t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf3303bccdc008c3303c4f3cfcf3c3c00c3c300cf0ccd
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c686t⟩
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 1) c686t.values = true := by
  decide +kernel
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 715093577
noncomputable def c687tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf13334ff0ffc033cfcc0cf000c3c300cc3cf0
noncomputable def c687tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333cccc0e3c38c33030b0c23f37002cc0b3c2
noncomputable def c687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c687tl c687tr
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c687t⟩
theorem c687tl_closed : every (GhostNGram.checkLocal c687M c687S 1) c687tl.values = true := by
  decide +kernel
theorem c687tr_closed : every (GhostNGram.checkLocal c687M c687S 1) c687tr.values = true := by
  decide +kernel
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 1) c687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c687tl c687tr (by decide +kernel) c687tl_closed c687tr_closed
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 8395101217
noncomputable def c688tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340f10c34ccdf3c3ff000c3c30fcc0031
noncomputable def c688tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf0e30ccf33c30b3c2300b3023c08c0e
noncomputable def c688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c688tl c688tr
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c688t⟩
theorem c688tl_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tl.values = true := by
  decide +kernel
theorem c688tr_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tr.values = true := by
  decide +kernel
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 1) c688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c688tl c688tr (by decide +kernel) c688tl_closed c688tr_closed
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 18635101217
noncomputable def c689tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340f10c34ccdf3c3ff000c3c30fcc0031
noncomputable def c689tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0e30ccf33c30b3c2300b3023c08c0e
noncomputable def c689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c689tl c689tr
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c689t⟩
theorem c689tl_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tl.values = true := by
  decide +kernel
theorem c689tr_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tr.values = true := by
  decide +kernel
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 1) c689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c689tl c689tr (by decide +kernel) c689tl_closed c689tr_closed
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 715109217
noncomputable def c690tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf34fcd0337ff003c4ccdf3c3f3033c3c3000c0c303cc0ff0
noncomputable def c690tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3333ccc0330c38f0e30cc3c2cf080c20c0b302c308c0e
noncomputable def c690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c690tl c690tr
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c690t⟩
theorem c690tl_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tl.values = true := by
  decide +kernel
theorem c690tr_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tr.values = true := by
  decide +kernel
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 1) c690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c690tl c690tr (by decide +kernel) c690tl_closed c690tr_closed
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 8395117217
noncomputable def c691tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f340f13337cf000c3c30fcc3ff0
noncomputable def c691tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc333cccc0ecc0b0c2cf08f0e
noncomputable def c691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c691tl c691tr
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c691t⟩
theorem c691tl_closed : every (GhostNGram.checkLocal c691M c691S 1) c691tl.values = true := by
  decide +kernel
theorem c691tr_closed : every (GhostNGram.checkLocal c691M c691S 1) c691tr.values = true := by
  decide +kernel
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 1) c691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c691tl c691tr (by decide +kernel) c691tl_closed c691tr_closed
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
noncomputable def c692M : Machine 4 := unpackMachine4 21195117217
noncomputable def c692tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc33cf03f3c333f0cc3c0f0f0000c330303c0c00cf0
noncomputable def c692tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcd30f3433cd33f34c0cd3ffc000f100fc430cd
noncomputable def c692tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c692tll c692tlr
noncomputable def c692trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf0e30038300e30c3b03c23000b00c2c330b0fc2
noncomputable def c692trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f33ccc3f3300cfcc3330f338c0330c0cc3333
noncomputable def c692tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c692trl c692trr
noncomputable def c692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196610) c692tl c692tr
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c692t⟩
theorem c692tll_closed : every (GhostNGram.checkLocal c692M c692S 2) c692tll.values = true := by
  decide +kernel
theorem c692tlr_closed : every (GhostNGram.checkLocal c692M c692S 2) c692tlr.values = true := by
  decide +kernel
theorem c692tl_closed : every (GhostNGram.checkLocal c692M c692S 2) c692tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c692tll c692tlr (by decide +kernel) c692tll_closed c692tlr_closed
theorem c692trl_closed : every (GhostNGram.checkLocal c692M c692S 2) c692trl.values = true := by
  decide +kernel
theorem c692trr_closed : every (GhostNGram.checkLocal c692M c692S 2) c692trr.values = true := by
  decide +kernel
theorem c692tr_closed : every (GhostNGram.checkLocal c692M c692S 2) c692tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c692trl c692trr (by decide +kernel) c692trl_closed c692trr_closed
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 2) c692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196610) c692tl c692tr (by decide +kernel) c692tl_closed c692tr_closed
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 715173377
noncomputable def c693tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x541409eeb00b75027bac05432e9ee6c150cee7b9b0015409eeb0150c800099800133dba660000027b714000000006000003a7b1800172000266150c827b9b0
noncomputable def c693tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2aa13dd6ea60a84f75ba900013d8ca040006dd3da5000b3dd6ea61756e7bac0bdd5b9eeb015056e7bac0bdd409eeb000556e7bac02dd5b9eeb000000003281
noncomputable def c693tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2299152284352) c693tlll c693tllr
noncomputable def c693tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x82a13dcf796ea84f73de582a0004f796ea80013de52aa13dcf796f7bcf75ba9000a004f794b7bcf75ba9016f3dd6ea550bcf75ba985ef3dd6ea4aa80013de5
noncomputable def c693tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaa8000054e82a00001539505027b63a5414e9ed8e95056e7b63a000a09ed438002ba7b50e54140000c080004f6e302000a0001438002ee7b50e
noncomputable def c693tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014530) c693tlrl c693tlrr
noncomputable def c693tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3206276406185) c693tll c693tlr
noncomputable def c693trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x82a1b9ed53aea86e7b54e82a0e9ed53aea83a7b54e2aa1b9ed53a0a8027b54ebaa009ed53aea84f6e54e2aa13db953a0a84f6e54e2aa009ed538aa83a7b54e
noncomputable def c693trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x542fb9ed558b7bee7b55685eee9ed55af7bba7b556016fb9ed55805bba7b556542ee9ed55a17b827b556542e09ed558b7b827b556bdee09ed558b7bba7b556
noncomputable def c693trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24564446550) c693trll c693trlr
noncomputable def c693trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbdd5b74e1b80554f7386e5415b74e1b8b756dd386e85d5b74e1ba175001386ebdd4004e1b9505001386ebdefb9ed558055001386e2dd4004e1b80556dd386e
noncomputable def c693trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x20a84f6ccabbaa13db32ae0a80006cabbaa0001b2acaa84f6ccab0001b71920c0028006cab2dd53dce1ba1754f7386ebdd53dce1b8aa80006cab
noncomputable def c693trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1444534499438) c693trrl c693trrr
noncomputable def c693tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2301010359638) c693trl c693trr
noncomputable def c693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3206193087822) c693tl c693tr
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xdcf6e9ec13dcf73dba6004e7b70000), (unpackWindows 15 3 5 0x17bde17b96f7542e02deea841502aa17baa17516ea541402a80028000), c693t⟩
theorem c693tlll_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tlll.values = true := by
  decide +kernel
theorem c693tllr_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tllr.values = true := by
  decide +kernel
theorem c693tll_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2299152284352) c693tlll c693tllr (by decide +kernel) c693tlll_closed c693tllr_closed
theorem c693tlrl_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tlrl.values = true := by
  decide +kernel
theorem c693tlrr_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tlrr.values = true := by
  decide +kernel
theorem c693tlr_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014530) c693tlrl c693tlrr (by decide +kernel) c693tlrl_closed c693tlrr_closed
theorem c693tl_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3206276406185) c693tll c693tlr (by decide +kernel) c693tll_closed c693tlr_closed
theorem c693trll_closed : every (GhostNGram.checkLocal c693M c693S 2) c693trll.values = true := by
  decide +kernel
theorem c693trlr_closed : every (GhostNGram.checkLocal c693M c693S 2) c693trlr.values = true := by
  decide +kernel
theorem c693trl_closed : every (GhostNGram.checkLocal c693M c693S 2) c693trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24564446550) c693trll c693trlr (by decide +kernel) c693trll_closed c693trlr_closed
theorem c693trrl_closed : every (GhostNGram.checkLocal c693M c693S 2) c693trrl.values = true := by
  decide +kernel
theorem c693trrr_closed : every (GhostNGram.checkLocal c693M c693S 2) c693trrr.values = true := by
  decide +kernel
theorem c693trr_closed : every (GhostNGram.checkLocal c693M c693S 2) c693trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1444534499438) c693trrl c693trrr (by decide +kernel) c693trrl_closed c693trrr_closed
theorem c693tr_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2301010359638) c693trl c693trr (by decide +kernel) c693trl_closed c693trr_closed
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 2) c693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3206193087822) c693tl c693tr (by decide +kernel) c693tl_closed c693tr_closed
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 715173397
noncomputable def c694tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbdd409eeb000000003281541409eeb00b75027bac085d409eeb0150c8000998001209edae0000027b714000000006000006dbb18001720002660055027bac0
noncomputable def c694tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2f7bcf75ba9000a004f79550bcf75ba92def3dd6ea617bcf75ba982a13dd6ea6ea84f75ba900013db7694002cf75ba92aa13dd6ea405bcf75ba9
noncomputable def c694tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 58077825) c694tll c694tlr
noncomputable def c694trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x542e09ed558b7b827b55682a0000153aea8000054e016e09ed558002800050e000bb6ed438055000030282a0004f796ea80013de554140000c08aa8027b536
noncomputable def c694trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x20a80006cabbaa0001b2ac0004f6e483000a001b2acaa80006cab2dd4004e1ba175001386ebdee09ed5580554f6d86e5414004e1baf75001386e
noncomputable def c694tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2300897113430) c694trl c694trr
noncomputable def c694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732292005349) c694tl c694tr
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x27bdb76004e7b68000), (unpackWindows 15 3 5 0x17bde17b96f7542e02deea841502aa17baa17516ea541402a80028000), c694t⟩
theorem c694tll_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tll.values = true := by
  decide +kernel
theorem c694tlr_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tlr.values = true := by
  decide +kernel
theorem c694tl_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 58077825) c694tll c694tlr (by decide +kernel) c694tll_closed c694tlr_closed
theorem c694trl_closed : every (GhostNGram.checkLocal c694M c694S 2) c694trl.values = true := by
  decide +kernel
theorem c694trr_closed : every (GhostNGram.checkLocal c694M c694S 2) c694trr.values = true := by
  decide +kernel
theorem c694tr_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2300897113430) c694trl c694trr (by decide +kernel) c694trl_closed c694trr_closed
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 2) c694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732292005349) c694tl c694tr (by decide +kernel) c694tl_closed c694tr_closed
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 715173577
noncomputable def c695tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15409eeb0190c800099800133dbe66005c8000998000000006000003e7b180000009ede5150c8000998
noncomputable def c695tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16f3dd6ea40006df3da5000b3dd6ea4000000328155d409eeb02f75027bac0829809eeb000004f63281
noncomputable def c695tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 787323796160) c695tlll c695tllr
noncomputable def c695tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xaf9ed438002800050e000a09ed439905000030201540000c09505000030200013dbcc0aea80013de5000a004f794aa80013de554153dd6ec4b7bcf75ba955ef3dd6ea6f7bcf75ba964153dd6ec54c80013de5
noncomputable def c695tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2245143255977) c695tll c695tlr
noncomputable def c695trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbaa13dbd5394c8000054e2aa13dbd538aa8000054e641409ed8f95053e7b63e6414f9ed8faea8000054e
noncomputable def c695trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2deef9ed55805bbe7b55682aef9ed55957b827b556016e09ed55a0ab827b5562dee09ed55af7b827b556
noncomputable def c695trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1428159919438) c695trll c695trlr
noncomputable def c695trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x5320001b2acaa80006cabbaa0001b2ac0006de6483bdd5b7ce1ba0a66df386e000a001b2acb756df386e8298004e1b80556df386e55d4004e1baf7bbe7b5560154004e1b8b75001386ebdd4004e1b95756df386e
noncomputable def c695tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1476326307158) c695trl c695trr
noncomputable def c695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1444453791294) c695tl c695tr
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1f3d827bdbe6004e7b78000), (unpackWindows 17 3 5 0x5ef755ee5bde0ab80b753217540aa8414cbdd4aba8b75320a541402a80028000), c695t⟩
theorem c695tlll_closed : every (GhostNGram.checkLocal c695M c695S 2) c695tlll.values = true := by
  decide +kernel
theorem c695tllr_closed : every (GhostNGram.checkLocal c695M c695S 2) c695tllr.values = true := by
  decide +kernel
theorem c695tll_closed : every (GhostNGram.checkLocal c695M c695S 2) c695tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 787323796160) c695tlll c695tllr (by decide +kernel) c695tlll_closed c695tllr_closed
theorem c695tlr_closed : every (GhostNGram.checkLocal c695M c695S 2) c695tlr.values = true := by
  decide +kernel
theorem c695tl_closed : every (GhostNGram.checkLocal c695M c695S 2) c695tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2245143255977) c695tll c695tlr (by decide +kernel) c695tll_closed c695tlr_closed
theorem c695trll_closed : every (GhostNGram.checkLocal c695M c695S 2) c695trll.values = true := by
  decide +kernel
theorem c695trlr_closed : every (GhostNGram.checkLocal c695M c695S 2) c695trlr.values = true := by
  decide +kernel
theorem c695trl_closed : every (GhostNGram.checkLocal c695M c695S 2) c695trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1428159919438) c695trll c695trlr (by decide +kernel) c695trll_closed c695trlr_closed
theorem c695trr_closed : every (GhostNGram.checkLocal c695M c695S 2) c695trr.values = true := by
  decide +kernel
theorem c695tr_closed : every (GhostNGram.checkLocal c695M c695S 2) c695tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1476326307158) c695trl c695trr (by decide +kernel) c695trl_closed c695trr_closed
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 2) c695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1444453791294) c695tl c695tr (by decide +kernel) c695tl_closed c695tr_closed
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 715189217
noncomputable def c696tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03c40fd33f4cf000c0c30f0c0ff0
noncomputable def c696tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3330f3803330ccc0ec0083c200380ce
noncomputable def c696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c696tl c696tr
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c696t⟩
theorem c696tl_closed : every (GhostNGram.checkLocal c696M c696S 1) c696tl.values = true := by
  decide +kernel
theorem c696tr_closed : every (GhostNGram.checkLocal c696M c696S 1) c696tr.values = true := by
  decide +kernel
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 1) c696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c696tl c696tr (by decide +kernel) c696tl_closed c696tr_closed
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 8395197217
noncomputable def c697tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdffc00f133f7f3000c3c300cc3cf0
noncomputable def c697tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc333cccc0ecc0b0c2cf08f0e
noncomputable def c697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c697tl c697tr
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c697t⟩
theorem c697tl_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tl.values = true := by
  decide +kernel
theorem c697tr_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tr.values = true := by
  decide +kernel
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 1) c697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c697tl c697tr (by decide +kernel) c697tl_closed c697tr_closed
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 9675197217
noncomputable def c698tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc008c0203c4cfd3ff7ff000c7f3000c3c30f3c0331
noncomputable def c698tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c3cf30ccf33003cfc23038cc23c0b0c2cf08f0e
noncomputable def c698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c698tl c698tr
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c698t⟩
theorem c698tl_closed : every (GhostNGram.checkLocal c698M c698S 1) c698tl.values = true := by
  decide +kernel
theorem c698tr_closed : every (GhostNGram.checkLocal c698M c698S 1) c698tr.values = true := by
  decide +kernel
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 1) c698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c698tl c698tr (by decide +kernel) c698tl_closed c698tr_closed
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 16075197217
noncomputable def c699t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc0e30cccfd00c3c3003c7002
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c699t⟩
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 1) c699t.values = true := by
  decide +kernel
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 18635197217
noncomputable def c700t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcff303bcfdc0080f100c3c3033f4c33
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c700t⟩
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 1) c700t.values = true := by
  decide +kernel
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
noncomputable def c701M : Machine 4 := unpackMachine4 8459045237
noncomputable def c701tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c7c3103c4c0c00c30300033c0c
noncomputable def c701tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc33303fc0ec00bc023038c33
noncomputable def c701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c701tl c701tr
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c701t⟩
theorem c701tl_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tl.values = true := by
  decide +kernel
theorem c701tr_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tr.values = true := by
  decide +kernel
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 1) c701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c701tl c701tr (by decide +kernel) c701tl_closed c701tr_closed
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 8459045277
noncomputable def c702t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc33303c033f008c0e30cc002f0c40f1f0300300030c0c30c7002
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c702t⟩
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 1) c702t.values = true := by
  decide +kernel
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 8459045297
noncomputable def c703tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f130c7c3103c4c0c00c000cc033c0c
noncomputable def c703tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc33303f033f008c0e00ccc33
noncomputable def c703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c703tl c703tr
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c703t⟩
theorem c703tl_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tl.values = true := by
  decide +kernel
theorem c703tr_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tr.values = true := by
  decide +kernel
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 1) c703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c703tl c703tr (by decide +kernel) c703tl_closed c703tr_closed
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
noncomputable def c704M : Machine 4 := unpackMachine4 8459045337
noncomputable def c704t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03cc33f008c0ef0cfc3103c4c0c00c000cf033002
noncomputable def c704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c704t⟩
theorem c704t_closed : every (GhostNGram.checkLocal c704M c704S 1) c704t.values = true := by
  decide +kernel
noncomputable def c704 : VerifiedNonhalting4 := ⟨c704M,
  GhostNGram.check_neverHalts c704M c704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c704t_closed)⟩
noncomputable def c705M : Machine 4 := unpackMachine4 8459045377
noncomputable def c705tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002f0c40f1000bc0c00c000c3030c31
noncomputable def c705tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc33303c0330038c0ef038c33
noncomputable def c705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c705tl c705tr
noncomputable def c705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c705t⟩
theorem c705tl_closed : every (GhostNGram.checkLocal c705M c705S 1) c705tl.values = true := by
  decide +kernel
theorem c705tr_closed : every (GhostNGram.checkLocal c705M c705S 1) c705tr.values = true := by
  decide +kernel
theorem c705t_closed : every (GhostNGram.checkLocal c705M c705S 1) c705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c705tl c705tr (by decide +kernel) c705tl_closed c705tr_closed
noncomputable def c705 : VerifiedNonhalting4 := ⟨c705M,
  GhostNGram.check_neverHalts c705M c705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c705t_closed)⟩
noncomputable def c706M : Machine 4 := unpackMachine4 8459045397
noncomputable def c706t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303cc333038033f0cf002f0c40f1f0300300030c0c30c7c02
noncomputable def c706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c706t⟩
theorem c706t_closed : every (GhostNGram.checkLocal c706M c706S 1) c706t.values = true := by
  decide +kernel
noncomputable def c706 : VerifiedNonhalting4 := ⟨c706M,
  GhostNGram.check_neverHalts c706M c706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c706t_closed)⟩
noncomputable def c707M : Machine 4 := unpackMachine4 8459045457
noncomputable def c707t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f30cfc02303bc3303c4c31f0c4c3c00c003cf0f3002
noncomputable def c707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c707t⟩
theorem c707t_closed : every (GhostNGram.checkLocal c707M c707S 1) c707t.values = true := by
  decide +kernel
noncomputable def c707 : VerifiedNonhalting4 := ⟨c707M,
  GhostNGram.check_neverHalts c707M c707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c707t_closed)⟩
noncomputable def c708M : Machine 4 := unpackMachine4 8459045477
noncomputable def c708t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f30cfc02303bc33c00bc3103c4c3c00c003cf0f0c02
noncomputable def c708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c708t⟩
theorem c708t_closed : every (GhostNGram.checkLocal c708M c708S 1) c708t.values = true := by
  decide +kernel
noncomputable def c708 : VerifiedNonhalting4 := ⟨c708M,
  GhostNGram.check_neverHalts c708M c708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c708t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169
