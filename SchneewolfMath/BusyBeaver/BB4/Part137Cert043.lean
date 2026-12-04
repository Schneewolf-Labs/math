import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c3443M : Machine 4 := unpackMachine4 24120635217
noncomputable def c3443tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf20ff4ffd0cc83c100c03f00304cfd
noncomputable def c3443tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffffe0fcfcfe3fcbc3e33f8ffe
noncomputable def c3443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3443tl c3443tr
noncomputable def c3443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3443t⟩
theorem c3443tl_closed : every (GhostNGram.checkLocal c3443M c3443S 1) c3443tl.values = true := by
  decide +kernel
theorem c3443tr_closed : every (GhostNGram.checkLocal c3443M c3443S 1) c3443tr.values = true := by
  decide +kernel
theorem c3443t_closed : every (GhostNGram.checkLocal c3443M c3443S 1) c3443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3443tl c3443tr (by decide +kernel) c3443tl_closed c3443tr_closed
noncomputable def c3443 : VerifiedNonhalting4 := ⟨c3443M,
  GhostNGram.check_neverHalts c3443M c3443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3443t_closed)⟩
noncomputable def c3444M : Machine 4 := unpackMachine4 24760635217
noncomputable def c3444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c3fff3fbc3efcfbffe33c8ffd0cc80c100c033033f4ff2
noncomputable def c3444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3444t⟩
theorem c3444t_closed : every (GhostNGram.checkLocal c3444M c3444S 1) c3444t.values = true := by
  decide +kernel
noncomputable def c3444 : VerifiedNonhalting4 := ⟨c3444M,
  GhostNGram.check_neverHalts c3444M c3444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3444t_closed)⟩
noncomputable def c3445M : Machine 4 := unpackMachine4 25400635217
noncomputable def c3445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3fff3f8ff2f0fbffe0cc8cfd3ff40c100c03f00f04cf2
noncomputable def c3445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3445t⟩
theorem c3445t_closed : every (GhostNGram.checkLocal c3445M c3445S 1) c3445t.values = true := by
  decide +kernel
noncomputable def c3445 : VerifiedNonhalting4 := ⟨c3445M,
  GhostNGram.check_neverHalts c3445M c3445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3445t_closed)⟩
noncomputable def c3446M : Machine 4 := unpackMachine4 1342883237
noncomputable def c3446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fcf2fcc8cf2f0f8332ccc80c100c300cc304f32
noncomputable def c3446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3446t⟩
theorem c3446t_closed : every (GhostNGram.checkLocal c3446M c3446S 1) c3446t.values = true := by
  decide +kernel
noncomputable def c3446 : VerifiedNonhalting4 := ⟨c3446M,
  GhostNGram.check_neverHalts c3446M c3446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3446t_closed)⟩
noncomputable def c3447M : Machine 4 := unpackMachine4 1342883257
noncomputable def c3447tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3200cb03230c80c100c300c00070c1
noncomputable def c3447tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc3e333ccf2ccc8f32fccbcf2
noncomputable def c3447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3447tl c3447tr
noncomputable def c3447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3447t⟩
theorem c3447tl_closed : every (GhostNGram.checkLocal c3447M c3447S 1) c3447tl.values = true := by
  decide +kernel
theorem c3447tr_closed : every (GhostNGram.checkLocal c3447M c3447S 1) c3447tr.values = true := by
  decide +kernel
theorem c3447t_closed : every (GhostNGram.checkLocal c3447M c3447S 1) c3447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3447tl c3447tr (by decide +kernel) c3447tl_closed c3447tr_closed
noncomputable def c3447 : VerifiedNonhalting4 := ⟨c3447M,
  GhostNGram.check_neverHalts c3447M c3447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3447t_closed)⟩
noncomputable def c3448M : Machine 4 := unpackMachine4 1342883277
noncomputable def c3448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc3e333ccf23ccbf32f3c833230cbc32c304030c0300c100cb332
noncomputable def c3448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3448t⟩
theorem c3448t_closed : every (GhostNGram.checkLocal c3448M c3448S 1) c3448t.values = true := by
  decide +kernel
noncomputable def c3448 : VerifiedNonhalting4 := ⟨c3448M,
  GhostNGram.check_neverHalts c3448M c3448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3448t_closed)⟩
noncomputable def c3449M : Machine 4 := unpackMachine4 1470883297
noncomputable def c3449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3200cb03230c80c100c300c00070c1
noncomputable def c3449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff0f8003333ccf2ccc8f32fccbcf2
noncomputable def c3449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3449tl c3449tr
noncomputable def c3449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3449t⟩
theorem c3449tl_closed : every (GhostNGram.checkLocal c3449M c3449S 1) c3449tl.values = true := by
  decide +kernel
theorem c3449tr_closed : every (GhostNGram.checkLocal c3449M c3449S 1) c3449tr.values = true := by
  decide +kernel
theorem c3449t_closed : every (GhostNGram.checkLocal c3449M c3449S 1) c3449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3449tl c3449tr (by decide +kernel) c3449tl_closed c3449tr_closed
noncomputable def c3449 : VerifiedNonhalting4 := ⟨c3449M,
  GhostNGram.check_neverHalts c3449M c3449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3449t_closed)⟩
noncomputable def c3450M : Machine 4 := unpackMachine4 1726883297
noncomputable def c3450tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cc100cc800c10c3040cc130cc0c00c000c0c03000cc0c30c
noncomputable def c3450tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33c0cc3c330c30cf3ccfb00030f3c8f03e00cfb00c3
noncomputable def c3450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c3450tl c3450tr
noncomputable def c3450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c3450t⟩
theorem c3450tl_closed : every (GhostNGram.checkLocal c3450M c3450S 2) c3450tl.values = true := by
  decide +kernel
theorem c3450tr_closed : every (GhostNGram.checkLocal c3450M c3450S 2) c3450tr.values = true := by
  decide +kernel
theorem c3450t_closed : every (GhostNGram.checkLocal c3450M c3450S 2) c3450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c3450tl c3450tr (by decide +kernel) c3450tl_closed c3450tr_closed
noncomputable def c3450 : VerifiedNonhalting4 := ⟨c3450M,
  GhostNGram.check_neverHalts c3450M c3450S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3450t_closed)⟩
noncomputable def c3451M : Machine 4 := unpackMachine4 1790883297
noncomputable def c3451tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8032c0c8c32c0040c100c300c00070c1
noncomputable def c3451tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff0f8003333ccf2ccc8f32fccbcf2
noncomputable def c3451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3451tl c3451tr
noncomputable def c3451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3451t⟩
theorem c3451tl_closed : every (GhostNGram.checkLocal c3451M c3451S 1) c3451tl.values = true := by
  decide +kernel
theorem c3451tr_closed : every (GhostNGram.checkLocal c3451M c3451S 1) c3451tr.values = true := by
  decide +kernel
theorem c3451t_closed : every (GhostNGram.checkLocal c3451M c3451S 1) c3451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3451tl c3451tr (by decide +kernel) c3451tl_closed c3451tr_closed
noncomputable def c3451 : VerifiedNonhalting4 := ⟨c3451M,
  GhostNGram.check_neverHalts c3451M c3451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3451t_closed)⟩
noncomputable def c3452M : Machine 4 := unpackMachine4 2366883297
noncomputable def c3452tllll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1a45a24f55c3479168000070d001da81925c340116893d570d000008198d61c0000000000c01e29e000003000000206490c0001da00001c34
noncomputable def c3452tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x116a0663591000008198d6440076a06635911a71e00024a3c0116a33d570d1a45a8cf55c347916a33d570d1a71e8198ca3c
noncomputable def c3452tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 532550794959924) c3452tllll c3452tlllr
noncomputable def c3452tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x78a7a33e07191e59e24f81c6469c7893e07190059e24f81c647916a06635911a71e8198d64478a7893e07191a59e24f81c64
noncomputable def c3452tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x78a7893d53dc1a45a00024f707916800093dc001da00024f706967a33e07191e59e8cf81c6469c7a33e07190045a00024f70
noncomputable def c3452tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 6178528042084) c3452tllrl c3452tllrr
noncomputable def c3452tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 462183604999748) c3452tlll c3452tllr
noncomputable def c3452tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x69c7a33d53dc1a59e8cf54f707967a33d53dc1e29e8cf54f706967893d53dc1e59e24f54f7069c7893d53dc0059e8cf54f70
noncomputable def c3452tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1da44024f81a400070093e06900044024f81a400000000c4010116a06633dc1a45a8198cf707916a06633dc000006490c401
noncomputable def c3452tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2037988773744) c3452tlrll c3452tlrlr
noncomputable def c3452tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x71e28f54f81e5c7916633e06971e28000381e476916633e06971e44024f81a400076633e0690004598cf81a516916633e069
noncomputable def c3452tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x74c000034380000003107020000090c41c08769c3d53e0791da58f54f81e516963d53e07971e58f54f81e5169c3d53e079
noncomputable def c3452tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 95518187641) c3452tlrrl c3452tlrrr
noncomputable def c3452tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 306287012470889) c3452tlrl c3452tlrr
noncomputable def c3452tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 6176783028080) c3452tll c3452tlr
noncomputable def c3452trlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1a45324f54d3e69c7800e044a9a71e54f8112a0114c93d534f8000024f8191e0074e0649343800070000d3120001d92434c4800008cf8191e
noncomputable def c3452trllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x7916893e06518045a24f819466916893e06518000024f819460114e33d534f9a4538cf54d3e7914e33d534f801da24f81946
noncomputable def c3452trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 532520730185022) c3452trlll c3452trllr
noncomputable def c3452trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x76953e04569a71e8cf819460000153e04569a45a8cf819460000233e0651801da8cf819460116a33e06519e45a8cf81946
noncomputable def c3452trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x71e4400034e09a45a54f811727916953e045c801da54f811726916953e04569e45a54f8115a69c7953e04568045a54f81172
noncomputable def c3452trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 4786019111258) c3452trlrl c3452trlrr
noncomputable def c3452trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 465222887807302) c3452trll c3452trlr
noncomputable def c3452trrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1da70f819789c00003e06490371e280000789c769c000009031da44f54f4e0916913d53d38271e44f54f4e09169c00000903
noncomputable def c3452trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x45a7198cf795dc7913d535a4f45a70024f795c76913d535a4f71e44000d693c000764935a4f00044f54d693d16913d535a4f
noncomputable def c3452trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 30064990799) c3452trrll c3452trrlr
noncomputable def c3452trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x59e70024f560d169c3e06637b29e70024f560dc7913e06636b00044f8198dac76913e06636b45a44f8198dac769c3e06637b
noncomputable def c3452trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x71e58f8197a3c76963e065e8f45a58f8197a3dc78a3e065e8f29e7198cf560d679c6633d58371e7198cf560c00163e065e8f
noncomputable def c3452trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 500947815224707) c3452trrrl c3452trrrr
noncomputable def c3452trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 31105377131) c3452trrl c3452trrr
noncomputable def c3452tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 74043347842) c3452trl c3452trr
noncomputable def c3452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 532520110132494) c3452tl c3452tr
noncomputable def c3452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 6 0x8198e33e024f80f8198cf5493d56633cf54f0093e06490002592430000c0000), (unpackWindows 22 3 6 0x69c79e59e69678059e78a79169c1da71e45a69168045a00769c79645a58769600059c79145a44769100045c78a0001c0000), c3452t⟩
theorem c3452tllll_closed : every (GhostNGram.checkLocal c3452M c3452S 2) c3452tllll.values = true := by
  decide +kernel
theorem c3452tlllr_closed : every (GhostNGram.checkLocal c3452M c3452S 2) c3452tlllr.values = true := by
  decide +kernel
theorem c3452tlll_closed : every (GhostNGram.checkLocal c3452M c3452S 2) c3452tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 532550794959924) c3452tllll c3452tlllr (by decide +kernel) c3452tllll_closed c3452tlllr_closed
theorem c3452tllrl_closed : every (GhostNGram.checkLocal c3452M c3452S 2) c3452tllrl.values = true := by
  decide +kernel
theorem c3452tllrr_closed : every (GhostNGram.checkLocal c3452M c3452S 2) c3452tllrr.values = true := by
  decide +kernel
theorem c3452tllr_closed : every (GhostNGram.checkLocal c3452M c3452S 2) c3452tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 6178528042084) c3452tllrl c3452tllrr (by decide +kernel) c3452tllrl_closed c3452tllrr_closed
theorem c3452tll_closed : every (GhostNGram.checkLocal c3452M c3452S 2) c3452tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 462183604999748) c3452tlll c3452tllr (by decide +kernel) c3452tlll_closed c3452tllr_closed
theorem c3452tlrll_closed : every (GhostNGram.checkLocal c3452M c3452S 2) c3452tlrll.values = true := by
  decide +kernel
theorem c3452tlrlr_closed : every (GhostNGram.checkLocal c3452M c3452S 2) c3452tlrlr.values = true := by
  decide +kernel
theorem c3452tlrl_closed : every (GhostNGram.checkLocal c3452M c3452S 2) c3452tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2037988773744) c3452tlrll c3452tlrlr (by decide +kernel) c3452tlrll_closed c3452tlrlr_closed
theorem c3452tlrrl_closed : every (GhostNGram.checkLocal c3452M c3452S 2) c3452tlrrl.values = true := by
  decide +kernel
theorem c3452tlrrr_closed : every (GhostNGram.checkLocal c3452M c3452S 2) c3452tlrrr.values = true := by
  decide +kernel
theorem c3452tlrr_closed : every (GhostNGram.checkLocal c3452M c3452S 2) c3452tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 95518187641) c3452tlrrl c3452tlrrr (by decide +kernel) c3452tlrrl_closed c3452tlrrr_closed
theorem c3452tlr_closed : every (GhostNGram.checkLocal c3452M c3452S 2) c3452tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 306287012470889) c3452tlrl c3452tlrr (by decide +kernel) c3452tlrl_closed c3452tlrr_closed
theorem c3452tl_closed : every (GhostNGram.checkLocal c3452M c3452S 2) c3452tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 6176783028080) c3452tll c3452tlr (by decide +kernel) c3452tll_closed c3452tlr_closed
theorem c3452trlll_closed : every (GhostNGram.checkLocal c3452M c3452S 2) c3452trlll.values = true := by
  decide +kernel
theorem c3452trllr_closed : every (GhostNGram.checkLocal c3452M c3452S 2) c3452trllr.values = true := by
  decide +kernel
theorem c3452trll_closed : every (GhostNGram.checkLocal c3452M c3452S 2) c3452trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 532520730185022) c3452trlll c3452trllr (by decide +kernel) c3452trlll_closed c3452trllr_closed
theorem c3452trlrl_closed : every (GhostNGram.checkLocal c3452M c3452S 2) c3452trlrl.values = true := by
  decide +kernel
theorem c3452trlrr_closed : every (GhostNGram.checkLocal c3452M c3452S 2) c3452trlrr.values = true := by
  decide +kernel
theorem c3452trlr_closed : every (GhostNGram.checkLocal c3452M c3452S 2) c3452trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 4786019111258) c3452trlrl c3452trlrr (by decide +kernel) c3452trlrl_closed c3452trlrr_closed
theorem c3452trl_closed : every (GhostNGram.checkLocal c3452M c3452S 2) c3452trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 465222887807302) c3452trll c3452trlr (by decide +kernel) c3452trll_closed c3452trlr_closed
theorem c3452trrll_closed : every (GhostNGram.checkLocal c3452M c3452S 2) c3452trrll.values = true := by
  decide +kernel
theorem c3452trrlr_closed : every (GhostNGram.checkLocal c3452M c3452S 2) c3452trrlr.values = true := by
  decide +kernel
theorem c3452trrl_closed : every (GhostNGram.checkLocal c3452M c3452S 2) c3452trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 30064990799) c3452trrll c3452trrlr (by decide +kernel) c3452trrll_closed c3452trrlr_closed
theorem c3452trrrl_closed : every (GhostNGram.checkLocal c3452M c3452S 2) c3452trrrl.values = true := by
  decide +kernel
theorem c3452trrrr_closed : every (GhostNGram.checkLocal c3452M c3452S 2) c3452trrrr.values = true := by
  decide +kernel
theorem c3452trrr_closed : every (GhostNGram.checkLocal c3452M c3452S 2) c3452trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 500947815224707) c3452trrrl c3452trrrr (by decide +kernel) c3452trrrl_closed c3452trrrr_closed
theorem c3452trr_closed : every (GhostNGram.checkLocal c3452M c3452S 2) c3452trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 31105377131) c3452trrl c3452trrr (by decide +kernel) c3452trrl_closed c3452trrr_closed
theorem c3452tr_closed : every (GhostNGram.checkLocal c3452M c3452S 2) c3452tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 74043347842) c3452trl c3452trr (by decide +kernel) c3452trl_closed c3452trr_closed
theorem c3452t_closed : every (GhostNGram.checkLocal c3452M c3452S 2) c3452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 532520110132494) c3452tl c3452tr (by decide +kernel) c3452tl_closed c3452tr_closed
noncomputable def c3452 : VerifiedNonhalting4 := ⟨c3452M,
  GhostNGram.check_neverHalts c3452M c3452S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3452t_closed)⟩
noncomputable def c3453M : Machine 4 := unpackMachine4 2430883297
noncomputable def c3453t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccff0f8cf2f3c80333cc8332ccc80c100c300cc307f32
noncomputable def c3453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3453t⟩
theorem c3453t_closed : every (GhostNGram.checkLocal c3453M c3453S 1) c3453t.values = true := by
  decide +kernel
noncomputable def c3453 : VerifiedNonhalting4 := ⟨c3453M,
  GhostNGram.check_neverHalts c3453M c3453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3453t_closed)⟩
noncomputable def c3454M : Machine 4 := unpackMachine4 1342891337
noncomputable def c3454t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c33233cbc3ec0300c100c0c3000300cd
noncomputable def c3454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3454t⟩
theorem c3454t_closed : every (GhostNGram.checkLocal c3454M c3454S 1) c3454t.values = true := by
  decide +kernel
noncomputable def c3454 : VerifiedNonhalting4 := ⟨c3454M,
  GhostNGram.check_neverHalts c3454M c3454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3454t_closed)⟩
noncomputable def c3455M : Machine 4 := unpackMachine4 1342899337
noncomputable def c3455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccdf3340cd003700dc3340010307c3000c0c30c0330c1
noncomputable def c3455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf33cbcf2f0fb3323ccbc32c0c8c320ccbf32
noncomputable def c3455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3455tl c3455tr
noncomputable def c3455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3455t⟩
theorem c3455tl_closed : every (GhostNGram.checkLocal c3455M c3455S 1) c3455tl.values = true := by
  decide +kernel
theorem c3455tr_closed : every (GhostNGram.checkLocal c3455M c3455S 1) c3455tr.values = true := by
  decide +kernel
theorem c3455t_closed : every (GhostNGram.checkLocal c3455M c3455S 1) c3455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3455tl c3455tr (by decide +kernel) c3455tl_closed c3455tr_closed
noncomputable def c3455 : VerifiedNonhalting4 := ⟨c3455M,
  GhostNGram.check_neverHalts c3455M c3455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3455t_closed)⟩
noncomputable def c3456M : Machine 4 := unpackMachine4 1342915337
noncomputable def c3456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333ccf2f0f800f03040cd00c0c30c030332
noncomputable def c3456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3456t⟩
theorem c3456t_closed : every (GhostNGram.checkLocal c3456M c3456S 1) c3456t.values = true := by
  decide +kernel
noncomputable def c3456 : VerifiedNonhalting4 := ⟨c3456M,
  GhostNGram.check_neverHalts c3456M c3456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3456t_closed)⟩
noncomputable def c3457M : Machine 4 := unpackMachine4 1342931337
noncomputable def c3457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf8ccf0cc8cf2f0fb30c030433000c0c30c0300cd
noncomputable def c3457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3457t⟩
theorem c3457t_closed : every (GhostNGram.checkLocal c3457M c3457S 1) c3457t.values = true := by
  decide +kernel
noncomputable def c3457 : VerifiedNonhalting4 := ⟨c3457M,
  GhostNGram.check_neverHalts c3457M c3457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3457t_closed)⟩
noncomputable def c3458M : Machine 4 := unpackMachine4 1342939337
noncomputable def c3458tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c37f0df03400d303430d0c0730c0007c3000c0c30c0300c1
noncomputable def c3458tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccff0f8cf2f3cbf3e3ccbc320cc80323337ccd30cbf32
noncomputable def c3458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c3458tl c3458tr
noncomputable def c3458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3458t⟩
theorem c3458tl_closed : every (GhostNGram.checkLocal c3458M c3458S 1) c3458tl.values = true := by
  decide +kernel
theorem c3458tr_closed : every (GhostNGram.checkLocal c3458M c3458S 1) c3458tr.values = true := by
  decide +kernel
theorem c3458t_closed : every (GhostNGram.checkLocal c3458M c3458S 1) c3458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c3458tl c3458tr (by decide +kernel) c3458tl_closed c3458tr_closed
noncomputable def c3458 : VerifiedNonhalting4 := ⟨c3458M,
  GhostNGram.check_neverHalts c3458M c3458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3458t_closed)⟩
noncomputable def c3459M : Machine 4 := unpackMachine4 1342947337
noncomputable def c3459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0cc8cf2f0f80c100c0c30c0300cd
noncomputable def c3459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3459t⟩
theorem c3459t_closed : every (GhostNGram.checkLocal c3459M c3459S 1) c3459t.values = true := by
  decide +kernel
noncomputable def c3459 : VerifiedNonhalting4 := ⟨c3459M,
  GhostNGram.check_neverHalts c3459M c3459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3459t_closed)⟩
noncomputable def c3460M : Machine 4 := unpackMachine4 1342971337
noncomputable def c3460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e333c0fd0cc8cf2c030c0c00c0c3000300c1
noncomputable def c3460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3460t⟩
theorem c3460t_closed : every (GhostNGram.checkLocal c3460M c3460S 1) c3460t.values = true := by
  decide +kernel
noncomputable def c3460 : VerifiedNonhalting4 := ⟨c3460M,
  GhostNGram.check_neverHalts c3460M c3460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3460t_closed)⟩
noncomputable def c3461M : Machine 4 := unpackMachine4 1342979337
noncomputable def c3461t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cccf30f833233cbc3e30f7c01030400c00c0c30c0300fd
noncomputable def c3461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3461t⟩
theorem c3461t_closed : every (GhostNGram.checkLocal c3461M c3461S 1) c3461t.values = true := by
  decide +kernel
noncomputable def c3461 : VerifiedNonhalting4 := ⟨c3461M,
  GhostNGram.check_neverHalts c3461M c3461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3461t_closed)⟩
noncomputable def c3462M : Machine 4 := unpackMachine4 1342987337
noncomputable def c3462t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cccf33c8c3ef0f80c103f400c00c0c30c030332
noncomputable def c3462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3462t⟩
theorem c3462t_closed : every (GhostNGram.checkLocal c3462M c3462S 1) c3462t.values = true := by
  decide +kernel
noncomputable def c3462 : VerifiedNonhalting4 := ⟨c3462M,
  GhostNGram.check_neverHalts c3462M c3462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3462t_closed)⟩
noncomputable def c3463M : Machine 4 := unpackMachine4 1343011337
noncomputable def c3463tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf070cccf300c10fc300c00c0c303cc330c
noncomputable def c3463tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcff3fbffe333fc3e0cc8cf23fcbf3e
noncomputable def c3463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3463tl c3463tr
noncomputable def c3463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3463t⟩
theorem c3463tl_closed : every (GhostNGram.checkLocal c3463M c3463S 1) c3463tl.values = true := by
  decide +kernel
theorem c3463tr_closed : every (GhostNGram.checkLocal c3463M c3463S 1) c3463tr.values = true := by
  decide +kernel
theorem c3463t_closed : every (GhostNGram.checkLocal c3463M c3463S 1) c3463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3463tl c3463tr (by decide +kernel) c3463tl_closed c3463tr_closed
noncomputable def c3463 : VerifiedNonhalting4 := ⟨c3463M,
  GhostNGram.check_neverHalts c3463M c3463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3463t_closed)⟩
noncomputable def c3464M : Machine 4 := unpackMachine4 1343019337
noncomputable def c3464tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1c3333cc030700c00c0c303cc330c
noncomputable def c3464tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcff3fbffe333fc3e0cc8cf23fcbf3e
noncomputable def c3464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3464tl c3464tr
noncomputable def c3464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3464t⟩
theorem c3464tl_closed : every (GhostNGram.checkLocal c3464M c3464S 1) c3464tl.values = true := by
  decide +kernel
theorem c3464tr_closed : every (GhostNGram.checkLocal c3464M c3464S 1) c3464tr.values = true := by
  decide +kernel
theorem c3464t_closed : every (GhostNGram.checkLocal c3464M c3464S 1) c3464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3464tl c3464tr (by decide +kernel) c3464tl_closed c3464tr_closed
noncomputable def c3464 : VerifiedNonhalting4 := ⟨c3464M,
  GhostNGram.check_neverHalts c3464M c3464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3464t_closed)⟩
noncomputable def c3465M : Machine 4 := unpackMachine4 1343027337
noncomputable def c3465t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ccfe333fc3e33c83f2fcf80fd03300c1c03003030c0330cc30332
noncomputable def c3465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3465t⟩
theorem c3465t_closed : every (GhostNGram.checkLocal c3465M c3465S 1) c3465t.values = true := by
  decide +kernel
noncomputable def c3465 : VerifiedNonhalting4 := ⟨c3465M,
  GhostNGram.check_neverHalts c3465M c3465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3465t_closed)⟩
noncomputable def c3466M : Machine 4 := unpackMachine4 1726883357
noncomputable def c3466t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3333fc3e33c803efcf8c01030700c00c0330cc30332
noncomputable def c3466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3466t⟩
theorem c3466t_closed : every (GhostNGram.checkLocal c3466M c3466S 1) c3466t.values = true := by
  decide +kernel
noncomputable def c3466 : VerifiedNonhalting4 := ⟨c3466M,
  GhostNGram.check_neverHalts c3466M c3466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3466t_closed)⟩
noncomputable def c3467M : Machine 4 := unpackMachine4 1790883357
noncomputable def c3467tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc32f0c80c1f00430100cb30c000700c00c000c0c30c01
noncomputable def c3467tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccffcf80c3033c03e30f8cf23ccbf32f3cbc3e
noncomputable def c3467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3467tl c3467tr
noncomputable def c3467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3467t⟩
theorem c3467tl_closed : every (GhostNGram.checkLocal c3467M c3467S 1) c3467tl.values = true := by
  decide +kernel
theorem c3467tr_closed : every (GhostNGram.checkLocal c3467M c3467S 1) c3467tr.values = true := by
  decide +kernel
theorem c3467t_closed : every (GhostNGram.checkLocal c3467M c3467S 1) c3467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3467tl c3467tr (by decide +kernel) c3467tl_closed c3467tr_closed
noncomputable def c3467 : VerifiedNonhalting4 := ⟨c3467M,
  GhostNGram.check_neverHalts c3467M c3467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3467t_closed)⟩
noncomputable def c3468M : Machine 4 := unpackMachine4 2366883357
noncomputable def c3468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf04c013c040c1cc330cc00c03f0c0333cc
noncomputable def c3468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3fffe03ccccff0fbf3e33c8ff200fbcfe
noncomputable def c3468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3468tl c3468tr
noncomputable def c3468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3468t⟩
theorem c3468tl_closed : every (GhostNGram.checkLocal c3468M c3468S 1) c3468tl.values = true := by
  decide +kernel
theorem c3468tr_closed : every (GhostNGram.checkLocal c3468M c3468S 1) c3468tr.values = true := by
  decide +kernel
theorem c3468t_closed : every (GhostNGram.checkLocal c3468M c3468S 1) c3468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3468tl c3468tr (by decide +kernel) c3468tl_closed c3468tr_closed
noncomputable def c3468 : VerifiedNonhalting4 := ⟨c3468M,
  GhostNGram.check_neverHalts c3468M c3468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3468t_closed)⟩
noncomputable def c3469M : Machine 4 := unpackMachine4 2430883357
noncomputable def c3469tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc8f0103043c1c3333cc00c300ccc30c01
noncomputable def c3469tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcffff80f3333ff3e3fc803ef0fbcfe
noncomputable def c3469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3469tl c3469tr
noncomputable def c3469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3469t⟩
theorem c3469tl_closed : every (GhostNGram.checkLocal c3469M c3469S 1) c3469tl.values = true := by
  decide +kernel
theorem c3469tr_closed : every (GhostNGram.checkLocal c3469M c3469S 1) c3469tr.values = true := by
  decide +kernel
theorem c3469t_closed : every (GhostNGram.checkLocal c3469M c3469S 1) c3469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3469tl c3469tr (by decide +kernel) c3469tl_closed c3469tr_closed
noncomputable def c3469 : VerifiedNonhalting4 := ⟨c3469M,
  GhostNGram.check_neverHalts c3469M c3469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3469t_closed)⟩
noncomputable def c3470M : Machine 4 := unpackMachine4 1726883397
noncomputable def c3470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333fc3e000cc03030433200c000cc030cf2
noncomputable def c3470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3470t⟩
theorem c3470t_closed : every (GhostNGram.checkLocal c3470M c3470S 1) c3470t.values = true := by
  decide +kernel
noncomputable def c3470 : VerifiedNonhalting4 := ⟨c3470M,
  GhostNGram.check_neverHalts c3470M c3470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3470t_closed)⟩
noncomputable def c3471M : Machine 4 := unpackMachine4 2366883397
noncomputable def c3471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccb3cc03043c1cc300cc00c00f0c0330cc
noncomputable def c3471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3333cccccff3fbffe3fcbc3efcf8c33
noncomputable def c3471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3471tl c3471tr
noncomputable def c3471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3471t⟩
theorem c3471tl_closed : every (GhostNGram.checkLocal c3471M c3471S 1) c3471tl.values = true := by
  decide +kernel
theorem c3471tr_closed : every (GhostNGram.checkLocal c3471M c3471S 1) c3471tr.values = true := by
  decide +kernel
theorem c3471t_closed : every (GhostNGram.checkLocal c3471M c3471S 1) c3471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3471tl c3471tr (by decide +kernel) c3471tl_closed c3471tr_closed
noncomputable def c3471 : VerifiedNonhalting4 := ⟨c3471M,
  GhostNGram.check_neverHalts c3471M c3471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3471t_closed)⟩
noncomputable def c3472M : Machine 4 := unpackMachine4 1342915437
noncomputable def c3472tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc80cdc3340c100c0c30c0f30c1
noncomputable def c3472tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c00f333fcf23ccbf3233cbc3e
noncomputable def c3472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3472tl c3472tr
noncomputable def c3472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3472t⟩
theorem c3472tl_closed : every (GhostNGram.checkLocal c3472M c3472S 1) c3472tl.values = true := by
  decide +kernel
theorem c3472tr_closed : every (GhostNGram.checkLocal c3472M c3472S 1) c3472tr.values = true := by
  decide +kernel
theorem c3472t_closed : every (GhostNGram.checkLocal c3472M c3472S 1) c3472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3472tl c3472tr (by decide +kernel) c3472tl_closed c3472tr_closed
noncomputable def c3472 : VerifiedNonhalting4 := ⟨c3472M,
  GhostNGram.check_neverHalts c3472M c3472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3472t_closed)⟩
noncomputable def c3473M : Machine 4 := unpackMachine4 1342931437
noncomputable def c3473tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf3c00304c03cccfc33ff030cf03f30cc3c00330000c330300ccc33cf0
noncomputable def c3473tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33c3ccf3c0f8f33e3fcf803320c3c8c3cd303340ccd33f343cf2
noncomputable def c3473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c3473tl c3473tr
noncomputable def c3473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c3473t⟩
theorem c3473tl_closed : every (GhostNGram.checkLocal c3473M c3473S 2) c3473tl.values = true := by
  decide +kernel
theorem c3473tr_closed : every (GhostNGram.checkLocal c3473M c3473S 2) c3473tr.values = true := by
  decide +kernel
theorem c3473t_closed : every (GhostNGram.checkLocal c3473M c3473S 2) c3473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c3473tl c3473tr (by decide +kernel) c3473tl_closed c3473tr_closed
noncomputable def c3473 : VerifiedNonhalting4 := ⟨c3473M,
  GhostNGram.check_neverHalts c3473M c3473S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3473t_closed)⟩
noncomputable def c3474M : Machine 4 := unpackMachine4 1342947437
noncomputable def c3474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc3e333ccf23ccbf32f3c833203370cd030403030c303cc307332
noncomputable def c3474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3474t⟩
theorem c3474t_closed : every (GhostNGram.checkLocal c3474M c3474S 1) c3474t.values = true := by
  decide +kernel
noncomputable def c3474 : VerifiedNonhalting4 := ⟨c3474M,
  GhostNGram.check_neverHalts c3474M c3474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3474t_closed)⟩
noncomputable def c3475M : Machine 4 := unpackMachine4 1342979437
noncomputable def c3475tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd0ccb0c130f40fdc0f3c0100c0c3000f00c1
noncomputable def c3475tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccff3c8c3e3ccbf3233cbc3e
noncomputable def c3475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3475tl c3475tr
noncomputable def c3475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3475t⟩
theorem c3475tl_closed : every (GhostNGram.checkLocal c3475M c3475S 1) c3475tl.values = true := by
  decide +kernel
theorem c3475tr_closed : every (GhostNGram.checkLocal c3475M c3475S 1) c3475tr.values = true := by
  decide +kernel
theorem c3475t_closed : every (GhostNGram.checkLocal c3475M c3475S 1) c3475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3475tl c3475tr (by decide +kernel) c3475tl_closed c3475tr_closed
noncomputable def c3475 : VerifiedNonhalting4 := ⟨c3475M,
  GhostNGram.check_neverHalts c3475M c3475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3475t_closed)⟩
noncomputable def c3476M : Machine 4 := unpackMachine4 1343011437
noncomputable def c3476tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf03cfc0f0c03c0ffc33ff0cc0f033f0ccfc0f030000c33030fc0c00ff0
noncomputable def c3476tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33ff33ffcccff0f3fcfcff003fc30ff0f0fc0c3f330fcfc3f033fc
noncomputable def c3476tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49404) c3476tll c3476tlr
noncomputable def c3476trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc80f32fc3f40ffd33ff430fdcc3f40fc1ffff000c1303f4f0fd
noncomputable def c3476trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3f3fcfcc33c33cfccf3cf3fe3fff8f03e0cfc83ff23c3f830cf
noncomputable def c3476tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c3476trl c3476trr
noncomputable def c3476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65532) c3476tl c3476tr
noncomputable def c3476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c3476t⟩
theorem c3476tll_closed : every (GhostNGram.checkLocal c3476M c3476S 2) c3476tll.values = true := by
  decide +kernel
theorem c3476tlr_closed : every (GhostNGram.checkLocal c3476M c3476S 2) c3476tlr.values = true := by
  decide +kernel
theorem c3476tl_closed : every (GhostNGram.checkLocal c3476M c3476S 2) c3476tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49404) c3476tll c3476tlr (by decide +kernel) c3476tll_closed c3476tlr_closed
theorem c3476trl_closed : every (GhostNGram.checkLocal c3476M c3476S 2) c3476trl.values = true := by
  decide +kernel
theorem c3476trr_closed : every (GhostNGram.checkLocal c3476M c3476S 2) c3476trr.values = true := by
  decide +kernel
theorem c3476tr_closed : every (GhostNGram.checkLocal c3476M c3476S 2) c3476tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c3476trl c3476trr (by decide +kernel) c3476trl_closed c3476trr_closed
theorem c3476t_closed : every (GhostNGram.checkLocal c3476M c3476S 2) c3476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65532) c3476tl c3476tr (by decide +kernel) c3476tl_closed c3476tr_closed
noncomputable def c3476 : VerifiedNonhalting4 := ⟨c3476M,
  GhostNGram.check_neverHalts c3476M c3476S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3476t_closed)⟩
noncomputable def c3477M : Machine 4 := unpackMachine4 1406883457
noncomputable def c3477tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8332ccc8f3230040c100c003cc0f30c1
noncomputable def c3477tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33ccc3f30cccff0f80c3f3c803ec0fb0c3
noncomputable def c3477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3477tl c3477tr
noncomputable def c3477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3477t⟩
theorem c3477tl_closed : every (GhostNGram.checkLocal c3477M c3477S 1) c3477tl.values = true := by
  decide +kernel
theorem c3477tr_closed : every (GhostNGram.checkLocal c3477M c3477S 1) c3477tr.values = true := by
  decide +kernel
theorem c3477t_closed : every (GhostNGram.checkLocal c3477M c3477S 1) c3477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3477tl c3477tr (by decide +kernel) c3477tl_closed c3477tr_closed
noncomputable def c3477 : VerifiedNonhalting4 := ⟨c3477M,
  GhostNGram.check_neverHalts c3477M c3477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3477t_closed)⟩
noncomputable def c3478M : Machine 4 := unpackMachine4 1534883457
noncomputable def c3478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cb3323ccbf3203070c100c303c3004332
noncomputable def c3478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf330fcc3333c0c300fb03ef0fb0c3
noncomputable def c3478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3478tl c3478tr
noncomputable def c3478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3478t⟩
theorem c3478tl_closed : every (GhostNGram.checkLocal c3478M c3478S 1) c3478tl.values = true := by
  decide +kernel
theorem c3478tr_closed : every (GhostNGram.checkLocal c3478M c3478S 1) c3478tr.values = true := by
  decide +kernel
theorem c3478t_closed : every (GhostNGram.checkLocal c3478M c3478S 1) c3478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3478tl c3478tr (by decide +kernel) c3478tl_closed c3478tr_closed
noncomputable def c3478 : VerifiedNonhalting4 := ⟨c3478M,
  GhostNGram.check_neverHalts c3478M c3478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3478t_closed)⟩
noncomputable def c3479M : Machine 4 := unpackMachine4 1598883457
noncomputable def c3479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f3cb3323ccbf3203070c100c303c3004332
noncomputable def c3479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c00fc03cccfc30ccc3c0fbc3e030fcc3
noncomputable def c3479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c3479tl c3479tr
noncomputable def c3479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3479t⟩
theorem c3479tl_closed : every (GhostNGram.checkLocal c3479M c3479S 1) c3479tl.values = true := by
  decide +kernel
theorem c3479tr_closed : every (GhostNGram.checkLocal c3479M c3479S 1) c3479tr.values = true := by
  decide +kernel
theorem c3479t_closed : every (GhostNGram.checkLocal c3479M c3479S 1) c3479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c3479tl c3479tr (by decide +kernel) c3479tl_closed c3479tr_closed
noncomputable def c3479 : VerifiedNonhalting4 := ⟨c3479M,
  GhostNGram.check_neverHalts c3479M c3479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3479t_closed)⟩
noncomputable def c3480M : Machine 4 := unpackMachine4 1726883457
noncomputable def c3480tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3073cc10c30730c103304c33ccc004c03c000c0033000cf000c1
noncomputable def c3480tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33c3ccf0c30c0cc30f30c033e30cf8c03e0c3c83cf23c0f8f33e
noncomputable def c3480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c3480tl c3480tr
noncomputable def c3480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c3480t⟩
theorem c3480tl_closed : every (GhostNGram.checkLocal c3480M c3480S 2) c3480tl.values = true := by
  decide +kernel
theorem c3480tr_closed : every (GhostNGram.checkLocal c3480M c3480S 2) c3480tr.values = true := by
  decide +kernel
theorem c3480t_closed : every (GhostNGram.checkLocal c3480M c3480S 2) c3480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c3480tl c3480tr (by decide +kernel) c3480tl_closed c3480tr_closed
noncomputable def c3480 : VerifiedNonhalting4 := ⟨c3480M,
  GhostNGram.check_neverHalts c3480M c3480S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3480t_closed)⟩
noncomputable def c3481M : Machine 4 := unpackMachine4 1854883457
noncomputable def c3481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf23ccbf320ccb0c133073323c0733c300703c00c003c0cf00c1
noncomputable def c3481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc33cccff30f0c3330c0cffcfb33e3cfbc3e00fb03e0cf80c3
noncomputable def c3481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3481tl c3481tr
noncomputable def c3481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c3481t⟩
theorem c3481tl_closed : every (GhostNGram.checkLocal c3481M c3481S 1) c3481tl.values = true := by
  decide +kernel
theorem c3481tr_closed : every (GhostNGram.checkLocal c3481M c3481S 1) c3481tr.values = true := by
  decide +kernel
theorem c3481t_closed : every (GhostNGram.checkLocal c3481M c3481S 1) c3481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3481tl c3481tr (by decide +kernel) c3481tl_closed c3481tr_closed
noncomputable def c3481 : VerifiedNonhalting4 := ⟨c3481M,
  GhostNGram.check_neverHalts c3481M c3481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3481t_closed)⟩
noncomputable def c3482M : Machine 4 := unpackMachine4 2046883457
noncomputable def c3482tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf32fcc833203070c1cccbc3c300703c00c003c30f3c01
noncomputable def c3482tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33c0cf33cfcf3c33fc3e03cf03ef3c803e30fb0f3
noncomputable def c3482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3482tl c3482tr
noncomputable def c3482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3482t⟩
theorem c3482tl_closed : every (GhostNGram.checkLocal c3482M c3482S 1) c3482tl.values = true := by
  decide +kernel
theorem c3482tr_closed : every (GhostNGram.checkLocal c3482M c3482S 1) c3482tr.values = true := by
  decide +kernel
theorem c3482t_closed : every (GhostNGram.checkLocal c3482M c3482S 1) c3482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3482tl c3482tr (by decide +kernel) c3482tl_closed c3482tr_closed
noncomputable def c3482 : VerifiedNonhalting4 := ⟨c3482M,
  GhostNGram.check_neverHalts c3482M c3482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3482t_closed)⟩
noncomputable def c3483M : Machine 4 := unpackMachine4 2174883457
noncomputable def c3483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf2ccc8f32fcc80c1c30703c00c003c3004332
noncomputable def c3483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fcf3033f0cf03cf0f3c0f8c3ef0f8cf3
noncomputable def c3483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c3483tl c3483tr
noncomputable def c3483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3483t⟩
theorem c3483tl_closed : every (GhostNGram.checkLocal c3483M c3483S 1) c3483tl.values = true := by
  decide +kernel
theorem c3483tr_closed : every (GhostNGram.checkLocal c3483M c3483S 1) c3483tr.values = true := by
  decide +kernel
theorem c3483t_closed : every (GhostNGram.checkLocal c3483M c3483S 1) c3483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c3483tl c3483tr (by decide +kernel) c3483tl_closed c3483tr_closed
noncomputable def c3483 : VerifiedNonhalting4 := ⟨c3483M,
  GhostNGram.check_neverHalts c3483M c3483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3483t_closed)⟩
noncomputable def c3484M : Machine 4 := unpackMachine4 2238883457
noncomputable def c3484tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf043fc10c307300100304f0c100cf0cff0300f0c0f0000c3c03030fc00f3c
noncomputable def c3484tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cf0333c330f033ccf00f0fc3c333e03cf8f03e0c3c8c03e00cf830f3
noncomputable def c3484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c3484tl c3484tr
noncomputable def c3484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0x3c3300), c3484t⟩
theorem c3484tl_closed : every (GhostNGram.checkLocal c3484M c3484S 2) c3484tl.values = true := by
  decide +kernel
theorem c3484tr_closed : every (GhostNGram.checkLocal c3484M c3484S 2) c3484tr.values = true := by
  decide +kernel
theorem c3484t_closed : every (GhostNGram.checkLocal c3484M c3484S 2) c3484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c3484tl c3484tr (by decide +kernel) c3484tl_closed c3484tr_closed
noncomputable def c3484 : VerifiedNonhalting4 := ⟨c3484M,
  GhostNGram.check_neverHalts c3484M c3484S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3484t_closed)⟩
noncomputable def c3485M : Machine 4 := unpackMachine4 1470883497
noncomputable def c3485tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8c32f0c80c100c303cc0070c1
noncomputable def c3485tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cc03333fcf23ccbf3233cbc3e
noncomputable def c3485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3485tl c3485tr
noncomputable def c3485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3485t⟩
theorem c3485tl_closed : every (GhostNGram.checkLocal c3485M c3485S 1) c3485tl.values = true := by
  decide +kernel
theorem c3485tr_closed : every (GhostNGram.checkLocal c3485M c3485S 1) c3485tr.values = true := by
  decide +kernel
theorem c3485t_closed : every (GhostNGram.checkLocal c3485M c3485S 1) c3485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3485tl c3485tr (by decide +kernel) c3485tl_closed c3485tr_closed
noncomputable def c3485 : VerifiedNonhalting4 := ⟨c3485M,
  GhostNGram.check_neverHalts c3485M c3485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3485t_closed)⟩
noncomputable def c3486M : Machine 4 := unpackMachine4 1726883497
noncomputable def c3486t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf300cccff3cbf3233cbc3ecccb0c10ccb03c00c003c0304f32
noncomputable def c3486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3486t⟩
theorem c3486t_closed : every (GhostNGram.checkLocal c3486M c3486S 1) c3486t.values = true := by
  decide +kernel
noncomputable def c3486 : VerifiedNonhalting4 := ⟨c3486M,
  GhostNGram.check_neverHalts c3486M c3486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3486t_closed)⟩
noncomputable def c3487M : Machine 4 := unpackMachine4 2110883497
noncomputable def c3487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf32c304332cccbc0100c003cc0f00c1
noncomputable def c3487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333fc3e33cbcf230f8c33
noncomputable def c3487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3487tl c3487tr
noncomputable def c3487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3487t⟩
theorem c3487tl_closed : every (GhostNGram.checkLocal c3487M c3487S 1) c3487tl.values = true := by
  decide +kernel
theorem c3487tr_closed : every (GhostNGram.checkLocal c3487M c3487S 1) c3487tr.values = true := by
  decide +kernel
theorem c3487t_closed : every (GhostNGram.checkLocal c3487M c3487S 1) c3487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3487tl c3487tr (by decide +kernel) c3487tl_closed c3487tr_closed
noncomputable def c3487 : VerifiedNonhalting4 := ⟨c3487M,
  GhostNGram.check_neverHalts c3487M c3487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3487t_closed)⟩
noncomputable def c3488M : Machine 4 := unpackMachine4 2366883497
noncomputable def c3488tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff0c3fc303f0c33c33cf0ccfc33fc003f030fc0c0f0000c0c030333c0c03c
noncomputable def c3488tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfc83ff20c3c8033203cc83cf20ff0733c103f0730c10030430c10cf073fc1
noncomputable def c3488tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53244) c3488tll c3488tlr
noncomputable def c3488trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33cc3cf3cc0ccf3fe3fffb30f33c3f8cf3e3fcf8f33e00cf8c33e03cf8fcfe
noncomputable def c3488trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fcfcff3c33cf0f33f3ccfccf3f3f0f0c33f300fccfcf3ff3ccc3f30cf
noncomputable def c3488tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212211) c3488trl c3488trr
noncomputable def c3488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c3488tl c3488tr
noncomputable def c3488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c3488t⟩
theorem c3488tll_closed : every (GhostNGram.checkLocal c3488M c3488S 2) c3488tll.values = true := by
  decide +kernel
theorem c3488tlr_closed : every (GhostNGram.checkLocal c3488M c3488S 2) c3488tlr.values = true := by
  decide +kernel
theorem c3488tl_closed : every (GhostNGram.checkLocal c3488M c3488S 2) c3488tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53244) c3488tll c3488tlr (by decide +kernel) c3488tll_closed c3488tlr_closed
theorem c3488trl_closed : every (GhostNGram.checkLocal c3488M c3488S 2) c3488trl.values = true := by
  decide +kernel
theorem c3488trr_closed : every (GhostNGram.checkLocal c3488M c3488S 2) c3488trr.values = true := by
  decide +kernel
theorem c3488tr_closed : every (GhostNGram.checkLocal c3488M c3488S 2) c3488tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212211) c3488trl c3488trr (by decide +kernel) c3488trl_closed c3488trr_closed
theorem c3488t_closed : every (GhostNGram.checkLocal c3488M c3488S 2) c3488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c3488tl c3488tr (by decide +kernel) c3488tl_closed c3488tr_closed
noncomputable def c3488 : VerifiedNonhalting4 := ⟨c3488M,
  GhostNGram.check_neverHalts c3488M c3488S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3488t_closed)⟩
noncomputable def c3489M : Machine 4 := unpackMachine4 1342891537
noncomputable def c3489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3070fc0ff33fc3fc303c00c0cf00fc00fc
noncomputable def c3489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcff3fbffe333cff20f3433233cbc3e
noncomputable def c3489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c3489tl c3489tr
noncomputable def c3489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3489t⟩
theorem c3489tl_closed : every (GhostNGram.checkLocal c3489M c3489S 1) c3489tl.values = true := by
  decide +kernel
theorem c3489tr_closed : every (GhostNGram.checkLocal c3489M c3489S 1) c3489tr.values = true := by
  decide +kernel
theorem c3489t_closed : every (GhostNGram.checkLocal c3489M c3489S 1) c3489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c3489tl c3489tr (by decide +kernel) c3489tl_closed c3489tr_closed
noncomputable def c3489 : VerifiedNonhalting4 := ⟨c3489M,
  GhostNGram.check_neverHalts c3489M c3489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3489t_closed)⟩
noncomputable def c3490M : Machine 4 := unpackMachine4 1342899537
noncomputable def c3490tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cd3f370cd00340cd0f340010307cf000c0cf0c0f30c1
noncomputable def c3490tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fcf2fcc8cf2f0f8332ccc8c3200cb032f0c8f32
noncomputable def c3490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c3490tl c3490tr
noncomputable def c3490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3490t⟩
theorem c3490tl_closed : every (GhostNGram.checkLocal c3490M c3490S 1) c3490tl.values = true := by
  decide +kernel
theorem c3490tr_closed : every (GhostNGram.checkLocal c3490M c3490S 1) c3490tr.values = true := by
  decide +kernel
theorem c3490t_closed : every (GhostNGram.checkLocal c3490M c3490S 1) c3490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c3490tl c3490tr (by decide +kernel) c3490tl_closed c3490tr_closed
noncomputable def c3490 : VerifiedNonhalting4 := ⟨c3490M,
  GhostNGram.check_neverHalts c3490M c3490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3490t_closed)⟩
noncomputable def c3491M : Machine 4 := unpackMachine4 1342915537
noncomputable def c3491tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff00c103f30fc0ff0ff000f0cf000c00f00fc303c
noncomputable def c3491tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3fffe033cccf3fcbc3e0f3433233cbcfe
noncomputable def c3491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c3491tl c3491tr
noncomputable def c3491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3491t⟩
theorem c3491tl_closed : every (GhostNGram.checkLocal c3491M c3491S 1) c3491tl.values = true := by
  decide +kernel
theorem c3491tr_closed : every (GhostNGram.checkLocal c3491M c3491S 1) c3491tr.values = true := by
  decide +kernel
theorem c3491t_closed : every (GhostNGram.checkLocal c3491M c3491S 1) c3491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c3491tl c3491tr (by decide +kernel) c3491tl_closed c3491tr_closed
noncomputable def c3491 : VerifiedNonhalting4 := ⟨c3491M,
  GhostNGram.check_neverHalts c3491M c3491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3491t_closed)⟩
noncomputable def c3492M : Machine 4 := unpackMachine4 1342931537
noncomputable def c3492tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1ccf30fccff0ff000c033033c303c
noncomputable def c3492tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcff3fbffe333fc3e0cc8cf23fcbf3e
noncomputable def c3492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3492tl c3492tr
noncomputable def c3492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3492t⟩
theorem c3492tl_closed : every (GhostNGram.checkLocal c3492M c3492S 1) c3492tl.values = true := by
  decide +kernel
theorem c3492tr_closed : every (GhostNGram.checkLocal c3492M c3492S 1) c3492tr.values = true := by
  decide +kernel
theorem c3492t_closed : every (GhostNGram.checkLocal c3492M c3492S 1) c3492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3492tl c3492tr (by decide +kernel) c3492tl_closed c3492tr_closed
noncomputable def c3492 : VerifiedNonhalting4 := ⟨c3492M,
  GhostNGram.check_neverHalts c3492M c3492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3492t_closed)⟩
noncomputable def c3493M : Machine 4 := unpackMachine4 1342939537
noncomputable def c3493tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fcc0f333cc3f0ff000c0cf0f3c3ff0
noncomputable def c3493tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd0c34f0dfc34c0d0c040c10037c0d
noncomputable def c3493tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c3493tll c3493tlr
noncomputable def c3493trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf23ccbf3233cbc32ff3403230c8332
noncomputable def c3493trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3fcfeffcbc3efcfbffe
noncomputable def c3493tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3493trl c3493trr
noncomputable def c3493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3493tl c3493tr
noncomputable def c3493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3493t⟩
theorem c3493tll_closed : every (GhostNGram.checkLocal c3493M c3493S 1) c3493tll.values = true := by
  decide +kernel
theorem c3493tlr_closed : every (GhostNGram.checkLocal c3493M c3493S 1) c3493tlr.values = true := by
  decide +kernel
theorem c3493tl_closed : every (GhostNGram.checkLocal c3493M c3493S 1) c3493tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c3493tll c3493tlr (by decide +kernel) c3493tll_closed c3493tlr_closed
theorem c3493trl_closed : every (GhostNGram.checkLocal c3493M c3493S 1) c3493trl.values = true := by
  decide +kernel
theorem c3493trr_closed : every (GhostNGram.checkLocal c3493M c3493S 1) c3493trr.values = true := by
  decide +kernel
theorem c3493tr_closed : every (GhostNGram.checkLocal c3493M c3493S 1) c3493tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3493trl c3493trr (by decide +kernel) c3493trl_closed c3493trr_closed
theorem c3493t_closed : every (GhostNGram.checkLocal c3493M c3493S 1) c3493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3493tl c3493tr (by decide +kernel) c3493tl_closed c3493tr_closed
noncomputable def c3493 : VerifiedNonhalting4 := ⟨c3493M,
  GhostNGram.check_neverHalts c3493M c3493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3493t_closed)⟩
noncomputable def c3494M : Machine 4 := unpackMachine4 1342947537
noncomputable def c3494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3fffe333fc3e33c8ff2f3f83cdcff00c1c0f003033c0ff0c3f0332
noncomputable def c3494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3494t⟩
theorem c3494t_closed : every (GhostNGram.checkLocal c3494M c3494S 1) c3494t.values = true := by
  decide +kernel
noncomputable def c3494 : VerifiedNonhalting4 := ⟨c3494M,
  GhostNGram.check_neverHalts c3494M c3494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3494t_closed)⟩
noncomputable def c3495M : Machine 4 := unpackMachine4 1342971537
noncomputable def c3495tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfc0ff33fc3fc303c00c0cf00fc30fc
noncomputable def c3495tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3fcfefff8ccf33c8ff20f043fd0ccbc3e
noncomputable def c3495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3495tl c3495tr
noncomputable def c3495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3495t⟩
theorem c3495tl_closed : every (GhostNGram.checkLocal c3495M c3495S 1) c3495tl.values = true := by
  decide +kernel
theorem c3495tr_closed : every (GhostNGram.checkLocal c3495M c3495S 1) c3495tr.values = true := by
  decide +kernel
theorem c3495t_closed : every (GhostNGram.checkLocal c3495M c3495S 1) c3495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3495tl c3495tr (by decide +kernel) c3495tl_closed c3495tr_closed
noncomputable def c3495 : VerifiedNonhalting4 := ⟨c3495M,
  GhostNGram.check_neverHalts c3495M c3495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3495t_closed)⟩
noncomputable def c3496M : Machine 4 := unpackMachine4 1342979537
noncomputable def c3496tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfd0f07c3df0070fccff00c100f0ff0ffc0cf000c00f0f3c303c
noncomputable def c3496tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcf033fcfefff8ccf30f8cf23fcbffd0ff4ffd0ccbc3e
noncomputable def c3496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3496tl c3496tr
noncomputable def c3496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3496t⟩
theorem c3496tl_closed : every (GhostNGram.checkLocal c3496M c3496S 1) c3496tl.values = true := by
  decide +kernel
theorem c3496tr_closed : every (GhostNGram.checkLocal c3496M c3496S 1) c3496tr.values = true := by
  decide +kernel
theorem c3496t_closed : every (GhostNGram.checkLocal c3496M c3496S 1) c3496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3496tl c3496tr (by decide +kernel) c3496tl_closed c3496tr_closed
noncomputable def c3496 : VerifiedNonhalting4 := ⟨c3496M,
  GhostNGram.check_neverHalts c3496M c3496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3496t_closed)⟩
noncomputable def c3497M : Machine 4 := unpackMachine4 1342987537
noncomputable def c3497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc10f070fc0ff33fc3fc303c00c0cf00fc00fc
noncomputable def c3497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3cffefff8ccff0f8cfe0cc8cf23fcbcfe
noncomputable def c3497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3497tl c3497tr
noncomputable def c3497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3497t⟩
theorem c3497tl_closed : every (GhostNGram.checkLocal c3497M c3497S 1) c3497tl.values = true := by
  decide +kernel
theorem c3497tr_closed : every (GhostNGram.checkLocal c3497M c3497S 1) c3497tr.values = true := by
  decide +kernel
theorem c3497t_closed : every (GhostNGram.checkLocal c3497M c3497S 1) c3497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3497tl c3497tr (by decide +kernel) c3497tl_closed c3497tr_closed
noncomputable def c3497 : VerifiedNonhalting4 := ⟨c3497M,
  GhostNGram.check_neverHalts c3497M c3497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3497t_closed)⟩
noncomputable def c3498M : Machine 4 := unpackMachine4 1342995537
noncomputable def c3498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0cc8cf2f0f80c100c0cf0c0f03fd
noncomputable def c3498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3498t⟩
theorem c3498t_closed : every (GhostNGram.checkLocal c3498M c3498S 1) c3498t.values = true := by
  decide +kernel
noncomputable def c3498 : VerifiedNonhalting4 := ⟨c3498M,
  GhostNGram.check_neverHalts c3498M c3498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3498t_closed)⟩
noncomputable def c3499M : Machine 4 := unpackMachine4 1343011537
noncomputable def c3499tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1c3f33fc0304ff000c0cf00fc303c
noncomputable def c3499tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3fffe333fc3e0cc8cf23fcbcfe
noncomputable def c3499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3499tl c3499tr
noncomputable def c3499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3499t⟩
theorem c3499tl_closed : every (GhostNGram.checkLocal c3499M c3499S 1) c3499tl.values = true := by
  decide +kernel
theorem c3499tr_closed : every (GhostNGram.checkLocal c3499M c3499S 1) c3499tr.values = true := by
  decide +kernel
theorem c3499t_closed : every (GhostNGram.checkLocal c3499M c3499S 1) c3499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3499tl c3499tr (by decide +kernel) c3499tl_closed c3499tr_closed
noncomputable def c3499 : VerifiedNonhalting4 := ⟨c3499M,
  GhostNGram.check_neverHalts c3499M c3499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3499t_closed)⟩
noncomputable def c3500M : Machine 4 := unpackMachine4 1343019537
noncomputable def c3500tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf073fc030703c00c0cf03fc30fc
noncomputable def c3500tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3fffe333fc3e0cc8cf23fcbcfe
noncomputable def c3500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3500tl c3500tr
noncomputable def c3500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3500t⟩
theorem c3500tl_closed : every (GhostNGram.checkLocal c3500M c3500S 1) c3500tl.values = true := by
  decide +kernel
theorem c3500tr_closed : every (GhostNGram.checkLocal c3500M c3500S 1) c3500tr.values = true := by
  decide +kernel
theorem c3500t_closed : every (GhostNGram.checkLocal c3500M c3500S 1) c3500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3500tl c3500tr (by decide +kernel) c3500tl_closed c3500tr_closed
noncomputable def c3500 : VerifiedNonhalting4 := ⟨c3500M,
  GhostNGram.check_neverHalts c3500M c3500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3500t_closed)⟩
noncomputable def c3501M : Machine 4 := unpackMachine4 1343027537
noncomputable def c3501tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf043fd0ff33fc030703c03f03f000c0cf03fc30fc
noncomputable def c3501tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3cffefff8ccff0f8cfe33c83f23fcbcfe
noncomputable def c3501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3501tl c3501tr
noncomputable def c3501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3501t⟩
theorem c3501tl_closed : every (GhostNGram.checkLocal c3501M c3501S 1) c3501tl.values = true := by
  decide +kernel
theorem c3501tr_closed : every (GhostNGram.checkLocal c3501M c3501S 1) c3501tr.values = true := by
  decide +kernel
theorem c3501t_closed : every (GhostNGram.checkLocal c3501M c3501S 1) c3501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3501tl c3501tr (by decide +kernel) c3501tl_closed c3501tr_closed
noncomputable def c3501 : VerifiedNonhalting4 := ⟨c3501M,
  GhostNGram.check_neverHalts c3501M c3501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3501t_closed)⟩
noncomputable def c3502M : Machine 4 := unpackMachine4 1726883557
noncomputable def c3502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3333c33e33cbc3efcf80c1330703c00c0330ccf0332
noncomputable def c3502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3502t⟩
theorem c3502t_closed : every (GhostNGram.checkLocal c3502M c3502S 1) c3502t.values = true := by
  decide +kernel
noncomputable def c3502 : VerifiedNonhalting4 := ⟨c3502M,
  GhostNGram.check_neverHalts c3502M c3502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3502t_closed)⟩
noncomputable def c3503M : Machine 4 := unpackMachine4 1790883557
noncomputable def c3503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc323307cc100cb33c0c0703c00c003c0cf00c1
noncomputable def c3503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccffcf80c3033fc3e0cf8cf23ccbf32f3c8f3e
noncomputable def c3503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3503tl c3503tr
noncomputable def c3503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3503t⟩
theorem c3503tl_closed : every (GhostNGram.checkLocal c3503M c3503S 1) c3503tl.values = true := by
  decide +kernel
theorem c3503tr_closed : every (GhostNGram.checkLocal c3503M c3503S 1) c3503tr.values = true := by
  decide +kernel
theorem c3503t_closed : every (GhostNGram.checkLocal c3503M c3503S 1) c3503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3503tl c3503tr (by decide +kernel) c3503tl_closed c3503tr_closed
noncomputable def c3503 : VerifiedNonhalting4 := ⟨c3503M,
  GhostNGram.check_neverHalts c3503M c3503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3503t_closed)⟩
noncomputable def c3504M : Machine 4 := unpackMachine4 2366883557
noncomputable def c3504tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f040c133043c1ccf30fc00c03f0c0f33fc
noncomputable def c3504tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3fffe03ccccf0cfbf3e33c8ff2f0fbcfe
noncomputable def c3504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3504tl c3504tr
noncomputable def c3504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3504t⟩
theorem c3504tl_closed : every (GhostNGram.checkLocal c3504M c3504S 1) c3504tl.values = true := by
  decide +kernel
theorem c3504tr_closed : every (GhostNGram.checkLocal c3504M c3504S 1) c3504tr.values = true := by
  decide +kernel
theorem c3504t_closed : every (GhostNGram.checkLocal c3504M c3504S 1) c3504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3504tl c3504tr (by decide +kernel) c3504tl_closed c3504tr_closed
noncomputable def c3504 : VerifiedNonhalting4 := ⟨c3504M,
  GhostNGram.check_neverHalts c3504M c3504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3504t_closed)⟩
noncomputable def c3505M : Machine 4 := unpackMachine4 2430883557
noncomputable def c3505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc8cc10f04fc1c3f33fc00c303cccf00c1
noncomputable def c3505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcffff80f3333ff3e3fcbc3e0cfbcfe
noncomputable def c3505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3505tl c3505tr
noncomputable def c3505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3505t⟩
theorem c3505tl_closed : every (GhostNGram.checkLocal c3505M c3505S 1) c3505tl.values = true := by
  decide +kernel
theorem c3505tr_closed : every (GhostNGram.checkLocal c3505M c3505S 1) c3505tr.values = true := by
  decide +kernel
theorem c3505t_closed : every (GhostNGram.checkLocal c3505M c3505S 1) c3505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3505tl c3505tr (by decide +kernel) c3505tl_closed c3505tr_closed
noncomputable def c3505 : VerifiedNonhalting4 := ⟨c3505M,
  GhostNGram.check_neverHalts c3505M c3505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3505t_closed)⟩
noncomputable def c3506M : Machine 4 := unpackMachine4 1726883597
noncomputable def c3506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3333ff3e33cbc3e030f33c030703c00c03300cf0332
noncomputable def c3506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3506t⟩
theorem c3506t_closed : every (GhostNGram.checkLocal c3506M c3506S 1) c3506t.values = true := by
  decide +kernel
noncomputable def c3506 : VerifiedNonhalting4 := ⟨c3506M,
  GhostNGram.check_neverHalts c3506M c3506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3506t_closed)⟩
noncomputable def c3507M : Machine 4 := unpackMachine4 2366883597
noncomputable def c3507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332cff00c10f070fc00c03f0c0f03fc
noncomputable def c3507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0fccff3333fffe3fcbc3ef3f8cf3
noncomputable def c3507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3507tl c3507tr
noncomputable def c3507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3507t⟩
theorem c3507tl_closed : every (GhostNGram.checkLocal c3507M c3507S 1) c3507tl.values = true := by
  decide +kernel
theorem c3507tr_closed : every (GhostNGram.checkLocal c3507M c3507S 1) c3507tr.values = true := by
  decide +kernel
theorem c3507t_closed : every (GhostNGram.checkLocal c3507M c3507S 1) c3507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3507tl c3507tr (by decide +kernel) c3507tl_closed c3507tr_closed
noncomputable def c3507 : VerifiedNonhalting4 := ⟨c3507M,
  GhostNGram.check_neverHalts c3507M c3507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3507t_closed)⟩
noncomputable def c3508M : Machine 4 := unpackMachine4 2622891217
noncomputable def c3508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fcf2fcc8cf2f0f8332cccb0c100c00c1c034f32
noncomputable def c3508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3508t⟩
theorem c3508t_closed : every (GhostNGram.checkLocal c3508M c3508S 1) c3508t.values = true := by
  decide +kernel
noncomputable def c3508 : VerifiedNonhalting4 := ⟨c3508M,
  GhostNGram.check_neverHalts c3508M c3508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3508t_closed)⟩
noncomputable def c3509M : Machine 4 := unpackMachine4 2622907217
noncomputable def c3509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc3e333ccf23ccbf32f3c833230cbc32c03403003070c100cb332
noncomputable def c3509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3509t⟩
theorem c3509t_closed : every (GhostNGram.checkLocal c3509M c3509S 1) c3509t.values = true := by
  decide +kernel
noncomputable def c3509 : VerifiedNonhalting4 := ⟨c3509M,
  GhostNGram.check_neverHalts c3509M c3509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3509t_closed)⟩
noncomputable def c3510M : Machine 4 := unpackMachine4 2686915217
noncomputable def c3510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccff0f8cf2f3c80033cc8332cccb0c100c00c1c037f32
noncomputable def c3510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3510t⟩
theorem c3510t_closed : every (GhostNGram.checkLocal c3510M c3510S 1) c3510t.values = true := by
  decide +kernel
noncomputable def c3510 : VerifiedNonhalting4 := ⟨c3510M,
  GhostNGram.check_neverHalts c3510M c3510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3510t_closed)⟩
noncomputable def c3511M : Machine 4 := unpackMachine4 3006915217
noncomputable def c3511tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc30d00cc80cc10f304c00d30cc000c1000c0c03000cc030c1
noncomputable def c3511tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33c0cc3c330c30cf3ccfb00030f3c8f03e00cfb00c3
noncomputable def c3511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c3511tl c3511tr
noncomputable def c3511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c3511t⟩
theorem c3511tl_closed : every (GhostNGram.checkLocal c3511M c3511S 2) c3511tl.values = true := by
  decide +kernel
theorem c3511tr_closed : every (GhostNGram.checkLocal c3511M c3511S 2) c3511tr.values = true := by
  decide +kernel
theorem c3511t_closed : every (GhostNGram.checkLocal c3511M c3511S 2) c3511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c3511tl c3511tr (by decide +kernel) c3511tl_closed c3511tr_closed
noncomputable def c3511 : VerifiedNonhalting4 := ⟨c3511M,
  GhostNGram.check_neverHalts c3511M c3511S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3511t_closed)⟩
noncomputable def c3512M : Machine 4 := unpackMachine4 3326915217
noncomputable def c3512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303230c80cdc33403203070c100c0c30000700d
noncomputable def c3512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fc3e00cc00ffcc8cf20ccb3323ccbcf2
noncomputable def c3512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3512tl c3512tr
noncomputable def c3512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3512t⟩
theorem c3512tl_closed : every (GhostNGram.checkLocal c3512M c3512S 1) c3512tl.values = true := by
  decide +kernel
theorem c3512tr_closed : every (GhostNGram.checkLocal c3512M c3512S 1) c3512tr.values = true := by
  decide +kernel
theorem c3512t_closed : every (GhostNGram.checkLocal c3512M c3512S 1) c3512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3512tl c3512tr (by decide +kernel) c3512tl_closed c3512tr_closed
noncomputable def c3512 : VerifiedNonhalting4 := ⟨c3512M,
  GhostNGram.check_neverHalts c3512M c3512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3512t_closed)⟩
noncomputable def c3513M : Machine 4 := unpackMachine4 3646915217
noncomputable def c3513tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x6156094d168d400005c90c40100760000068d401d879725a3561a7094d14da1c29c000004010000000000c000000797243000076000094da000000000c401
noncomputable def c3513tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x90c41c0a13c7000007022a13c00001c0800000031070255869345379c471c70000070261a7094de697400070094de611d869345379c4f1c700000702
noncomputable def c3513tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 429479549880909) c3513tll c3513tlr
noncomputable def c3513trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x1d85534533de801d84537956a6156114de55a9a70a000121720001d72433c4800002537971e0073de5c93439c2a100000f120001c00033c49854f25344d4e
noncomputable def c3513trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x69c68025345ec76154d13583f55855344d60fd561a0094dc471d8693797709c00070003583f1d8680000240c00004de5c90369c280000709c00075c93583f
noncomputable def c3513tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 376124464222074) c3513trl c3513trr
noncomputable def c3513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1988569861390) c3513tl c3513tr
noncomputable def c3513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 6 0x2537937974d14c025325345e5c90002572430000c0000), (unpackWindows 15 3 6 0x1c2a161a71561a1d86985580076156151d854a84f69c2a13c73c71c71c70001c0000), c3513t⟩
theorem c3513tll_closed : every (GhostNGram.checkLocal c3513M c3513S 2) c3513tll.values = true := by
  decide +kernel
theorem c3513tlr_closed : every (GhostNGram.checkLocal c3513M c3513S 2) c3513tlr.values = true := by
  decide +kernel
theorem c3513tl_closed : every (GhostNGram.checkLocal c3513M c3513S 2) c3513tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 429479549880909) c3513tll c3513tlr (by decide +kernel) c3513tll_closed c3513tlr_closed
theorem c3513trl_closed : every (GhostNGram.checkLocal c3513M c3513S 2) c3513trl.values = true := by
  decide +kernel
theorem c3513trr_closed : every (GhostNGram.checkLocal c3513M c3513S 2) c3513trr.values = true := by
  decide +kernel
theorem c3513tr_closed : every (GhostNGram.checkLocal c3513M c3513S 2) c3513tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 376124464222074) c3513trl c3513trr (by decide +kernel) c3513trl_closed c3513trr_closed
theorem c3513t_closed : every (GhostNGram.checkLocal c3513M c3513S 2) c3513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1988569861390) c3513tl c3513tr (by decide +kernel) c3513tl_closed c3513tr_closed
noncomputable def c3513 : VerifiedNonhalting4 := ⟨c3513M,
  GhostNGram.check_neverHalts c3513M c3513S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3513t_closed)⟩
noncomputable def c3514M : Machine 4 := unpackMachine4 2622931217
noncomputable def c3514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf8ccf0cc8cf2f0fb00dcc3433000c0c3003040cd
noncomputable def c3514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3514t⟩
theorem c3514t_closed : every (GhostNGram.checkLocal c3514M c3514S 1) c3514t.values = true := by
  decide +kernel
noncomputable def c3514 : VerifiedNonhalting4 := ⟨c3514M,
  GhostNGram.check_neverHalts c3514M c3514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3514t_closed)⟩
noncomputable def c3515M : Machine 4 := unpackMachine4 3006939217
noncomputable def c3515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3333fc3e33c803efcfb00dcc34c0100c03300304332
noncomputable def c3515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3515t⟩
theorem c3515t_closed : every (GhostNGram.checkLocal c3515M c3515S 1) c3515t.values = true := by
  decide +kernel
noncomputable def c3515 : VerifiedNonhalting4 := ⟨c3515M,
  GhostNGram.check_neverHalts c3515M c3515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3515t_closed)⟩
noncomputable def c3516M : Machine 4 := unpackMachine4 3646939217
noncomputable def c3516tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3700dcc370cd3c040c100c03f030043c1
noncomputable def c3516tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3fffe03ccccff0fbf3e33c8ff200fbcfe
noncomputable def c3516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3516tl c3516tr
noncomputable def c3516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3516t⟩
theorem c3516tl_closed : every (GhostNGram.checkLocal c3516M c3516S 1) c3516tl.values = true := by
  decide +kernel
theorem c3516tr_closed : every (GhostNGram.checkLocal c3516M c3516S 1) c3516tr.values = true := by
  decide +kernel
theorem c3516t_closed : every (GhostNGram.checkLocal c3516M c3516S 1) c3516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3516tl c3516tr (by decide +kernel) c3516tl_closed c3516tr_closed
noncomputable def c3516 : VerifiedNonhalting4 := ⟨c3516M,
  GhostNGram.check_neverHalts c3516M c3516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3516t_closed)⟩
noncomputable def c3517M : Machine 4 := unpackMachine4 2622971277
noncomputable def c3517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c80fdc3f703203070c100c0c30303303d
noncomputable def c3517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff3cbc3e333ff320ccb3323cc8cf2
noncomputable def c3517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3517tl c3517tr
noncomputable def c3517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3517t⟩
theorem c3517tl_closed : every (GhostNGram.checkLocal c3517M c3517S 1) c3517tl.values = true := by
  decide +kernel
theorem c3517tr_closed : every (GhostNGram.checkLocal c3517M c3517S 1) c3517tr.values = true := by
  decide +kernel
theorem c3517t_closed : every (GhostNGram.checkLocal c3517M c3517S 1) c3517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3517tl c3517tr (by decide +kernel) c3517tl_closed c3517tr_closed
noncomputable def c3517 : VerifiedNonhalting4 := ⟨c3517M,
  GhostNGram.check_neverHalts c3517M c3517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3517t_closed)⟩
noncomputable def c3518M : Machine 4 := unpackMachine4 2622971337
noncomputable def c3518t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cf0c3c8f03e303f4c03d003f40332cc030c00c0c0333030000c030300003000c1
noncomputable def c3518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c3518t⟩
theorem c3518t_closed : every (GhostNGram.checkLocal c3518M c3518S 2) c3518t.values = true := by
  decide +kernel
noncomputable def c3518 : VerifiedNonhalting4 := ⟨c3518M,
  GhostNGram.check_neverHalts c3518M c3518S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3518t_closed)⟩
noncomputable def c3519M : Machine 4 := unpackMachine4 2622971457
noncomputable def c3519tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd0cc803dc0f40fdf0040c100c0c3030f30c1
noncomputable def c3519tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccff3c8c3e3ccbf3233cbc3e
noncomputable def c3519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3519tl c3519tr
noncomputable def c3519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3519t⟩
theorem c3519tl_closed : every (GhostNGram.checkLocal c3519M c3519S 1) c3519tl.values = true := by
  decide +kernel
theorem c3519tr_closed : every (GhostNGram.checkLocal c3519M c3519S 1) c3519tr.values = true := by
  decide +kernel
theorem c3519t_closed : every (GhostNGram.checkLocal c3519M c3519S 1) c3519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3519tl c3519tr (by decide +kernel) c3519tl_closed c3519tr_closed
noncomputable def c3519 : VerifiedNonhalting4 := ⟨c3519M,
  GhostNGram.check_neverHalts c3519M c3519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3519t_closed)⟩
noncomputable def c3520M : Machine 4 := unpackMachine4 2622971537
noncomputable def c3520tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3f3303c303f00ff0000c330300cfc03ff0
noncomputable def c3520tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f073ffc00304cffc0cff333fc03ff03ffc
noncomputable def c3520tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50172) c3520tll c3520tlr
noncomputable def c3520tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3c30cf0cf3cf3fe3c0f8f0fe3fff833f203cc830f233ff4c0fd30ff40ffd00cc83ff2
noncomputable def c3520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c3520tl c3520tr
noncomputable def c3520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c3520t⟩
theorem c3520tll_closed : every (GhostNGram.checkLocal c3520M c3520S 2) c3520tll.values = true := by
  decide +kernel
theorem c3520tlr_closed : every (GhostNGram.checkLocal c3520M c3520S 2) c3520tlr.values = true := by
  decide +kernel
theorem c3520tl_closed : every (GhostNGram.checkLocal c3520M c3520S 2) c3520tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50172) c3520tll c3520tlr (by decide +kernel) c3520tll_closed c3520tlr_closed
theorem c3520tr_closed : every (GhostNGram.checkLocal c3520M c3520S 2) c3520tr.values = true := by
  decide +kernel
theorem c3520t_closed : every (GhostNGram.checkLocal c3520M c3520S 2) c3520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c3520tl c3520tr (by decide +kernel) c3520tl_closed c3520tr_closed
noncomputable def c3520 : VerifiedNonhalting4 := ⟨c3520M,
  GhostNGram.check_neverHalts c3520M c3520S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3520t_closed)⟩
noncomputable def c3521M : Machine 4 := unpackMachine4 3326995217
noncomputable def c3521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8cfdf3f4c3203070c100c3c30c00703d
noncomputable def c3521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc33f03cccf33cbcf2ccc8f32fccbc3e
noncomputable def c3521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3521tl c3521tr
noncomputable def c3521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3521t⟩
theorem c3521tl_closed : every (GhostNGram.checkLocal c3521M c3521S 1) c3521tl.values = true := by
  decide +kernel
theorem c3521tr_closed : every (GhostNGram.checkLocal c3521M c3521S 1) c3521tr.values = true := by
  decide +kernel
theorem c3521t_closed : every (GhostNGram.checkLocal c3521M c3521S 1) c3521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3521tl c3521tr (by decide +kernel) c3521tl_closed c3521tr_closed
noncomputable def c3521 : VerifiedNonhalting4 := ⟨c3521M,
  GhostNGram.check_neverHalts c3521M c3521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3521t_closed)⟩
noncomputable def c3522M : Machine 4 := unpackMachine4 2623011217
noncomputable def c3522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0f0703dc3f4ff000c0cf00fc00c1
noncomputable def c3522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3fffe333fc3e0cc8cf23fcbcfe
noncomputable def c3522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c3522tl c3522tr
noncomputable def c3522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3522t⟩
theorem c3522tl_closed : every (GhostNGram.checkLocal c3522M c3522S 1) c3522tl.values = true := by
  decide +kernel
theorem c3522tr_closed : every (GhostNGram.checkLocal c3522M c3522S 1) c3522tr.values = true := by
  decide +kernel
theorem c3522t_closed : every (GhostNGram.checkLocal c3522M c3522S 1) c3522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c3522tl c3522tr (by decide +kernel) c3522tl_closed c3522tr_closed
noncomputable def c3522 : VerifiedNonhalting4 := ⟨c3522M,
  GhostNGram.check_neverHalts c3522M c3522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3522t_closed)⟩
noncomputable def c3523M : Machine 4 := unpackMachine4 3007019217
noncomputable def c3523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3333c33e33cbc3efcfb03dccf40c100c03303304332
noncomputable def c3523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3523t⟩
theorem c3523t_closed : every (GhostNGram.checkLocal c3523M c3523S 1) c3523t.values = true := by
  decide +kernel
noncomputable def c3523 : VerifiedNonhalting4 := ⟨c3523M,
  GhostNGram.check_neverHalts c3523M c3523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3523t_closed)⟩
noncomputable def c3524M : Machine 4 := unpackMachine4 3647019217
noncomputable def c3524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff703dccf70fd33043c100c03f00304fc1
noncomputable def c3524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3fffe03ccccf0cfbf3e33c8ff2f0fbcfe
noncomputable def c3524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3524tl c3524tr
noncomputable def c3524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3524t⟩
theorem c3524tl_closed : every (GhostNGram.checkLocal c3524M c3524S 1) c3524tl.values = true := by
  decide +kernel
theorem c3524tr_closed : every (GhostNGram.checkLocal c3524M c3524S 1) c3524tr.values = true := by
  decide +kernel
theorem c3524t_closed : every (GhostNGram.checkLocal c3524M c3524S 1) c3524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3524tl c3524tr (by decide +kernel) c3524tl_closed c3524tr_closed
noncomputable def c3524 : VerifiedNonhalting4 := ⟨c3524M,
  GhostNGram.check_neverHalts c3524M c3524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3524t_closed)⟩
noncomputable def c3525M : Machine 4 := unpackMachine4 3966883257
noncomputable def c3525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccb03230cbc3203070c100c300c0004032
noncomputable def c3525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33ccc3f30cccff3cb03e3ccbf3233cbc3e
noncomputable def c3525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3525tl c3525tr
noncomputable def c3525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3525t⟩
theorem c3525tl_closed : every (GhostNGram.checkLocal c3525M c3525S 1) c3525tl.values = true := by
  decide +kernel
theorem c3525tr_closed : every (GhostNGram.checkLocal c3525M c3525S 1) c3525tr.values = true := by
  decide +kernel
theorem c3525t_closed : every (GhostNGram.checkLocal c3525M c3525S 1) c3525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3525tl c3525tr (by decide +kernel) c3525tl_closed c3525tr_closed
noncomputable def c3525 : VerifiedNonhalting4 := ⟨c3525M,
  GhostNGram.check_neverHalts c3525M c3525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3525t_closed)⟩
noncomputable def c3526M : Machine 4 := unpackMachine4 3966883457
noncomputable def c3526tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8332ccc8f3230040c100c003cc0f30c1
noncomputable def c3526tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33ccc3f30cccff0f80c3f3c803ec0fb0c3
noncomputable def c3526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3526tl c3526tr
noncomputable def c3526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3526t⟩
theorem c3526tl_closed : every (GhostNGram.checkLocal c3526M c3526S 1) c3526tl.values = true := by
  decide +kernel
theorem c3526tr_closed : every (GhostNGram.checkLocal c3526M c3526S 1) c3526tr.values = true := by
  decide +kernel
theorem c3526t_closed : every (GhostNGram.checkLocal c3526M c3526S 1) c3526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3526tl c3526tr (by decide +kernel) c3526tl_closed c3526tr_closed
noncomputable def c3526 : VerifiedNonhalting4 := ⟨c3526M,
  GhostNGram.check_neverHalts c3526M c3526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3526t_closed)⟩
noncomputable def c3527M : Machine 4 := unpackMachine4 4030891217
noncomputable def c3527t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fcc3333fc3ef3cb03e330ff32ccc8f32c03403003070c10cc8cf2
noncomputable def c3527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3527t⟩
theorem c3527t_closed : every (GhostNGram.checkLocal c3527M c3527S 1) c3527t.values = true := by
  decide +kernel
noncomputable def c3527 : VerifiedNonhalting4 := ⟨c3527M,
  GhostNGram.check_neverHalts c3527M c3527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3527t_closed)⟩
noncomputable def c3528M : Machine 4 := unpackMachine4 4030931217
noncomputable def c3528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccffcf8cc3f0f8cf2c0fb33e033700dcc3433000c0c300304332
noncomputable def c3528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3528t⟩
theorem c3528t_closed : every (GhostNGram.checkLocal c3528M c3528S 1) c3528t.values = true := by
  decide +kernel
noncomputable def c3528 : VerifiedNonhalting4 := ⟨c3528M,
  GhostNGram.check_neverHalts c3528M c3528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3528t_closed)⟩
noncomputable def c3529M : Machine 4 := unpackMachine4 4031011217
noncomputable def c3529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd0ccb03dc3f43fd3fc00c100c0cf00fc03c1
noncomputable def c3529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3fffe330cfc3c3fbcfe3fcb03ef0fb3fe
noncomputable def c3529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3529tl c3529tr
noncomputable def c3529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3529t⟩
theorem c3529tl_closed : every (GhostNGram.checkLocal c3529M c3529S 1) c3529tl.values = true := by
  decide +kernel
theorem c3529tr_closed : every (GhostNGram.checkLocal c3529M c3529S 1) c3529tr.values = true := by
  decide +kernel
theorem c3529t_closed : every (GhostNGram.checkLocal c3529M c3529S 1) c3529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3529tl c3529tr (by decide +kernel) c3529tl_closed c3529tr_closed
noncomputable def c3529 : VerifiedNonhalting4 := ⟨c3529M,
  GhostNGram.check_neverHalts c3529M c3529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3529t_closed)⟩
noncomputable def c3530M : Machine 4 := unpackMachine4 4286883237
noncomputable def c3530tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff20f0433233c830c00c00f00fc00c1
noncomputable def c3530tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf330cfc3333f3fef0fb0fef3fbffe
noncomputable def c3530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c3530tl c3530tr
noncomputable def c3530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3530t⟩
theorem c3530tl_closed : every (GhostNGram.checkLocal c3530M c3530S 1) c3530tl.values = true := by
  decide +kernel
theorem c3530tr_closed : every (GhostNGram.checkLocal c3530M c3530S 1) c3530tr.values = true := by
  decide +kernel
theorem c3530t_closed : every (GhostNGram.checkLocal c3530M c3530S 1) c3530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c3530tl c3530tr (by decide +kernel) c3530tl_closed c3530tr_closed
noncomputable def c3530 : VerifiedNonhalting4 := ⟨c3530M,
  GhostNGram.check_neverHalts c3530M c3530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3530t_closed)⟩
noncomputable def c3531M : Machine 4 := unpackMachine4 4286883257
noncomputable def c3531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccfc0fbc3e330c33200c030c0304cf2
noncomputable def c3531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3531t⟩
theorem c3531t_closed : every (GhostNGram.checkLocal c3531M c3531S 1) c3531t.values = true := by
  decide +kernel
noncomputable def c3531 : VerifiedNonhalting4 := ⟨c3531M,
  GhostNGram.check_neverHalts c3531M c3531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3531t_closed)⟩
noncomputable def c3532M : Machine 4 := unpackMachine4 4286883277
noncomputable def c3532tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303e03c8cf200f80c100c03300c30332
noncomputable def c3532tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf030ccc3033cf3ef0f833eccfbf3e
noncomputable def c3532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3532tl c3532tr
noncomputable def c3532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3532t⟩
theorem c3532tl_closed : every (GhostNGram.checkLocal c3532M c3532S 1) c3532tl.values = true := by
  decide +kernel
theorem c3532tr_closed : every (GhostNGram.checkLocal c3532M c3532S 1) c3532tr.values = true := by
  decide +kernel
theorem c3532t_closed : every (GhostNGram.checkLocal c3532M c3532S 1) c3532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3532tl c3532tr (by decide +kernel) c3532tl_closed c3532tr_closed
noncomputable def c3532 : VerifiedNonhalting4 := ⟨c3532M,
  GhostNGram.check_neverHalts c3532M c3532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3532t_closed)⟩
noncomputable def c3533M : Machine 4 := unpackMachine4 4286883297
noncomputable def c3533t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3333ff3ef0fb33e030c33233c830c00c0330030703e
noncomputable def c3533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3533t⟩
theorem c3533t_closed : every (GhostNGram.checkLocal c3533M c3533S 1) c3533t.values = true := by
  decide +kernel
noncomputable def c3533 : VerifiedNonhalting4 := ⟨c3533M,
  GhostNGram.check_neverHalts c3533M c3533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3533t_closed)⟩
noncomputable def c3534M : Machine 4 := unpackMachine4 4286883337
noncomputable def c3534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3333fc3eccfbf3e0cc8cf200c030c030703e
noncomputable def c3534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3534t⟩
theorem c3534t_closed : every (GhostNGram.checkLocal c3534M c3534S 1) c3534t.values = true := by
  decide +kernel
noncomputable def c3534 : VerifiedNonhalting4 := ⟨c3534M,
  GhostNGram.check_neverHalts c3534M c3534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3534t_closed)⟩
noncomputable def c3535M : Machine 4 := unpackMachine4 4286883377
noncomputable def c3535tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3233c833230cbc323ccbf0c030430c00c03303c30032
noncomputable def c3535tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fcc3030ccc3033c33eccf8c3e00fb03ef0fbf3e
noncomputable def c3535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3535tl c3535tr
noncomputable def c3535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3535t⟩
theorem c3535tl_closed : every (GhostNGram.checkLocal c3535M c3535S 1) c3535tl.values = true := by
  decide +kernel
theorem c3535tr_closed : every (GhostNGram.checkLocal c3535M c3535S 1) c3535tr.values = true := by
  decide +kernel
theorem c3535t_closed : every (GhostNGram.checkLocal c3535M c3535S 1) c3535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3535tl c3535tr (by decide +kernel) c3535tl_closed c3535tr_closed
noncomputable def c3535 : VerifiedNonhalting4 := ⟨c3535M,
  GhostNGram.check_neverHalts c3535M c3535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3535t_closed)⟩
noncomputable def c3536M : Machine 4 := unpackMachine4 4286883397
noncomputable def c3536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330cccfccfbf3e000ccf2c0f80c100c030c0ccbc3e
noncomputable def c3536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3536t⟩
theorem c3536t_closed : every (GhostNGram.checkLocal c3536M c3536S 1) c3536t.values = true := by
  decide +kernel
noncomputable def c3536 : VerifiedNonhalting4 := ⟨c3536M,
  GhostNGram.check_neverHalts c3536M c3536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3536t_closed)⟩
noncomputable def c3537M : Machine 4 := unpackMachine4 4286883457
noncomputable def c3537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf030ccc3ccfbc3e0cfbf3e33c8cc10cc833c00c0330030703e
noncomputable def c3537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3537t⟩
theorem c3537t_closed : every (GhostNGram.checkLocal c3537M c3537S 1) c3537t.values = true := by
  decide +kernel
noncomputable def c3537 : VerifiedNonhalting4 := ⟨c3537M,
  GhostNGram.check_neverHalts c3537M c3537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3537t_closed)⟩
noncomputable def c3538M : Machine 4 := unpackMachine4 4286883477
noncomputable def c3538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccfc0fbc3e330c33200c033c0304cf2
noncomputable def c3538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3538t⟩
theorem c3538t_closed : every (GhostNGram.checkLocal c3538M c3538S 1) c3538t.values = true := by
  decide +kernel
noncomputable def c3538 : VerifiedNonhalting4 := ⟨c3538M,
  GhostNGram.check_neverHalts c3538M c3538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3538t_closed)⟩
noncomputable def c3539M : Machine 4 := unpackMachine4 4286883497
noncomputable def c3539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccfc0fbc3e330c33200c033c0304cf2
noncomputable def c3539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3539t⟩
theorem c3539t_closed : every (GhostNGram.checkLocal c3539M c3539S 1) c3539t.values = true := by
  decide +kernel
noncomputable def c3539 : VerifiedNonhalting4 := ⟨c3539M,
  GhostNGram.check_neverHalts c3539M c3539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3539t_closed)⟩
noncomputable def c3540M : Machine 4 := unpackMachine4 4286883537
noncomputable def c3540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f8cf23fcb03e03043c100c00f00cf0332
noncomputable def c3540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf330cfc3333f3fefcfb0fef3fbffe
noncomputable def c3540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c3540tl c3540tr
noncomputable def c3540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3540t⟩
theorem c3540tl_closed : every (GhostNGram.checkLocal c3540M c3540S 1) c3540tl.values = true := by
  decide +kernel
theorem c3540tr_closed : every (GhostNGram.checkLocal c3540M c3540S 1) c3540tr.values = true := by
  decide +kernel
theorem c3540t_closed : every (GhostNGram.checkLocal c3540M c3540S 1) c3540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c3540tl c3540tr (by decide +kernel) c3540tl_closed c3540tr_closed
noncomputable def c3540 : VerifiedNonhalting4 := ⟨c3540M,
  GhostNGram.check_neverHalts c3540M c3540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3540t_closed)⟩
noncomputable def c3541M : Machine 4 := unpackMachine4 4286883557
noncomputable def c3541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3333fc3eccfbf3e0cc8cf200c033c030703e
noncomputable def c3541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3541t⟩
theorem c3541t_closed : every (GhostNGram.checkLocal c3541M c3541S 1) c3541t.values = true := by
  decide +kernel
noncomputable def c3541 : VerifiedNonhalting4 := ⟨c3541M,
  GhostNGram.check_neverHalts c3541M c3541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3541t_closed)⟩
noncomputable def c3542M : Machine 4 := unpackMachine4 4286883577
noncomputable def c3542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303e03c8cf200f80c100c03300cf0332
noncomputable def c3542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf030ccc3033cf3ef0f833eccfbf3e
noncomputable def c3542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3542tl c3542tr
noncomputable def c3542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3542t⟩
theorem c3542tl_closed : every (GhostNGram.checkLocal c3542M c3542S 1) c3542tl.values = true := by
  decide +kernel
theorem c3542tr_closed : every (GhostNGram.checkLocal c3542M c3542S 1) c3542tr.values = true := by
  decide +kernel
theorem c3542t_closed : every (GhostNGram.checkLocal c3542M c3542S 1) c3542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3542tl c3542tr (by decide +kernel) c3542tl_closed c3542tr_closed
noncomputable def c3542 : VerifiedNonhalting4 := ⟨c3542M,
  GhostNGram.check_neverHalts c3542M c3542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3542t_closed)⟩
noncomputable def c3543M : Machine 4 := unpackMachine4 4286883597
noncomputable def c3543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3333ff3ef0fb33e030c33233c833c00c0330030703e
noncomputable def c3543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3543t⟩
theorem c3543t_closed : every (GhostNGram.checkLocal c3543M c3543S 1) c3543t.values = true := by
  decide +kernel
noncomputable def c3543 : VerifiedNonhalting4 := ⟨c3543M,
  GhostNGram.check_neverHalts c3543M c3543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3543t_closed)⟩
noncomputable def c3544M : Machine 4 := unpackMachine4 4350931217
noncomputable def c3544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3333fc3eccfbf3e0cc8cf200c00c10c3703e
noncomputable def c3544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3544t⟩
theorem c3544t_closed : every (GhostNGram.checkLocal c3544M c3544S 1) c3544t.values = true := by
  decide +kernel
noncomputable def c3544 : VerifiedNonhalting4 := ⟨c3544M,
  GhostNGram.check_neverHalts c3544M c3544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3544t_closed)⟩
noncomputable def c3545M : Machine 4 := unpackMachine4 4351011217
noncomputable def c3545tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f8cf23fcb03e0f0433d00c00f00304332
noncomputable def c3545tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf330cfc3333f3fefcfb0fef3fbffe
noncomputable def c3545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c3545tl c3545tr
noncomputable def c3545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3545t⟩
theorem c3545tl_closed : every (GhostNGram.checkLocal c3545M c3545S 1) c3545tl.values = true := by
  decide +kernel
theorem c3545tr_closed : every (GhostNGram.checkLocal c3545M c3545S 1) c3545tr.values = true := by
  decide +kernel
theorem c3545t_closed : every (GhostNGram.checkLocal c3545M c3545S 1) c3545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c3545tl c3545tr (by decide +kernel) c3545tl_closed c3545tr_closed
noncomputable def c3545 : VerifiedNonhalting4 := ⟨c3545M,
  GhostNGram.check_neverHalts c3545M c3545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3545t_closed)⟩
noncomputable def c3546M : Machine 4 := unpackMachine4 4606883257
noncomputable def c3546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf33cf03ef0fbcf30cc8c32f0cb00100c3c0c0304cf2
noncomputable def c3546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3546t⟩
theorem c3546t_closed : every (GhostNGram.checkLocal c3546M c3546S 1) c3546t.values = true := by
  decide +kernel
noncomputable def c3546 : VerifiedNonhalting4 := ⟨c3546M,
  GhostNGram.check_neverHalts c3546M c3546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3546t_closed)⟩
noncomputable def c3547M : Machine 4 := unpackMachine4 4606883337
noncomputable def c3547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3333ccf2c0fbc3ef0300c100c000c3030332
noncomputable def c3547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3547t⟩
theorem c3547t_closed : every (GhostNGram.checkLocal c3547M c3547S 1) c3547t.values = true := by
  decide +kernel
noncomputable def c3547 : VerifiedNonhalting4 := ⟨c3547M,
  GhostNGram.check_neverHalts c3547M c3547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3547t_closed)⟩
noncomputable def c3548M : Machine 4 := unpackMachine4 4606883457
noncomputable def c3548tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf833233cbc0100c0c3cf0f00c1
noncomputable def c3548tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333ccf330fbc3e03cfcf3
noncomputable def c3548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c3548tl c3548tr
noncomputable def c3548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3548t⟩
theorem c3548tl_closed : every (GhostNGram.checkLocal c3548M c3548S 1) c3548tl.values = true := by
  decide +kernel
theorem c3548tr_closed : every (GhostNGram.checkLocal c3548M c3548S 1) c3548tr.values = true := by
  decide +kernel
theorem c3548t_closed : every (GhostNGram.checkLocal c3548M c3548S 1) c3548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c3548tl c3548tr (by decide +kernel) c3548tl_closed c3548tr_closed
noncomputable def c3548 : VerifiedNonhalting4 := ⟨c3548M,
  GhostNGram.check_neverHalts c3548M c3548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3548t_closed)⟩
noncomputable def c3549M : Machine 4 := unpackMachine4 4606883537
noncomputable def c3549tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c10cc8ffcfff00c133f3cfc00c03f0f0f03fc
noncomputable def c3549tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3fffe33ccff3c3fbcfe3fcb03ef0fb3fe
noncomputable def c3549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3549tl c3549tr
noncomputable def c3549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3549t⟩
theorem c3549tl_closed : every (GhostNGram.checkLocal c3549M c3549S 1) c3549tl.values = true := by
  decide +kernel
theorem c3549tr_closed : every (GhostNGram.checkLocal c3549M c3549S 1) c3549tr.values = true := by
  decide +kernel
theorem c3549t_closed : every (GhostNGram.checkLocal c3549M c3549S 1) c3549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3549tl c3549tr (by decide +kernel) c3549tl_closed c3549tr_closed
noncomputable def c3549 : VerifiedNonhalting4 := ⟨c3549M,
  GhostNGram.check_neverHalts c3549M c3549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3549t_closed)⟩
noncomputable def c3550M : Machine 4 := unpackMachine4 4670891217
noncomputable def c3550tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00d0cc34f0c10cf043fc130fc0cff0000c3c030303c000c1
noncomputable def c3550tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cf0333c0f3e0c3cc0cf33c0f8033e00cc830f2300f8333e
noncomputable def c3550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16141) c3550tl c3550tr
noncomputable def c3550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c3550t⟩
theorem c3550tl_closed : every (GhostNGram.checkLocal c3550M c3550S 2) c3550tl.values = true := by
  decide +kernel
theorem c3550tr_closed : every (GhostNGram.checkLocal c3550M c3550S 2) c3550tr.values = true := by
  decide +kernel
theorem c3550t_closed : every (GhostNGram.checkLocal c3550M c3550S 2) c3550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16141) c3550tl c3550tr (by decide +kernel) c3550tl_closed c3550tr_closed
noncomputable def c3550 : VerifiedNonhalting4 := ⟨c3550M,
  GhostNGram.check_neverHalts c3550M c3550S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3550t_closed)⟩
noncomputable def c3551M : Machine 4 := unpackMachine4 4926883237
noncomputable def c3551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3333ccf2c0fbc3e0f300c100c000c0330332
noncomputable def c3551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3551t⟩
theorem c3551t_closed : every (GhostNGram.checkLocal c3551M c3551S 1) c3551t.values = true := by
  decide +kernel
noncomputable def c3551 : VerifiedNonhalting4 := ⟨c3551M,
  GhostNGram.check_neverHalts c3551M c3551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3551t_closed)⟩
noncomputable def c3552M : Machine 4 := unpackMachine4 4926883277
noncomputable def c3552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f8cf23fcb03e03043c100c03f00f30332
noncomputable def c3552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3f33fccccfcffbffec3fbcfe0ff8cf3
noncomputable def c3552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c3552tl c3552tr
noncomputable def c3552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3552t⟩
theorem c3552tl_closed : every (GhostNGram.checkLocal c3552M c3552S 1) c3552tl.values = true := by
  decide +kernel
theorem c3552tr_closed : every (GhostNGram.checkLocal c3552M c3552S 1) c3552tr.values = true := by
  decide +kernel
theorem c3552t_closed : every (GhostNGram.checkLocal c3552M c3552S 1) c3552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c3552tl c3552tr (by decide +kernel) c3552tl_closed c3552tr_closed
noncomputable def c3552 : VerifiedNonhalting4 := ⟨c3552M,
  GhostNGram.check_neverHalts c3552M c3552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3552t_closed)⟩
noncomputable def c3553M : Machine 4 := unpackMachine4 4926883297
noncomputable def c3553tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f80fe3fc803ec0f83c10cc83cc00c03f00304cf2
noncomputable def c3553tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcf3fcc0cf333c0f333cf3fef3f83fefff83f3
noncomputable def c3553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c3553tl c3553tr
noncomputable def c3553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3553t⟩
theorem c3553tl_closed : every (GhostNGram.checkLocal c3553M c3553S 1) c3553tl.values = true := by
  decide +kernel
theorem c3553tr_closed : every (GhostNGram.checkLocal c3553M c3553S 1) c3553tr.values = true := by
  decide +kernel
theorem c3553t_closed : every (GhostNGram.checkLocal c3553M c3553S 1) c3553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c3553tl c3553tr (by decide +kernel) c3553tl_closed c3553tr_closed
noncomputable def c3553 : VerifiedNonhalting4 := ⟨c3553M,
  GhostNGram.check_neverHalts c3553M c3553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3553t_closed)⟩
noncomputable def c3554M : Machine 4 := unpackMachine4 4926883337
noncomputable def c3554tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e33c8ff2c0f80c100c03300f30332
noncomputable def c3554tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf33ccff3333f3fefcfb0fef3fbffe
noncomputable def c3554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c3554tl c3554tr
noncomputable def c3554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3554t⟩
theorem c3554tl_closed : every (GhostNGram.checkLocal c3554M c3554S 1) c3554tl.values = true := by
  decide +kernel
theorem c3554tr_closed : every (GhostNGram.checkLocal c3554M c3554S 1) c3554tr.values = true := by
  decide +kernel
theorem c3554t_closed : every (GhostNGram.checkLocal c3554M c3554S 1) c3554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c3554tl c3554tr (by decide +kernel) c3554tl_closed c3554tr_closed
noncomputable def c3554 : VerifiedNonhalting4 := ⟨c3554M,
  GhostNGram.check_neverHalts c3554M c3554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3554t_closed)⟩
noncomputable def c3555M : Machine 4 := unpackMachine4 4926883377
noncomputable def c3555t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cff3333fffef3fb3fe33cfc3e3fcb03e0cc80300f300c133cb0fe
noncomputable def c3555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3555t⟩
theorem c3555t_closed : every (GhostNGram.checkLocal c3555M c3555S 1) c3555t.values = true := by
  decide +kernel
noncomputable def c3555 : VerifiedNonhalting4 := ⟨c3555M,
  GhostNGram.check_neverHalts c3555M c3555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3555t_closed)⟩
noncomputable def c3556M : Machine 4 := unpackMachine4 4926883397
noncomputable def c3556tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f8cf23fcb03e03043c100c00f00f30332
noncomputable def c3556tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3ccf33fccccfcffbffefcfb0fef3f8333
noncomputable def c3556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c3556tl c3556tr
noncomputable def c3556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3556t⟩
theorem c3556tl_closed : every (GhostNGram.checkLocal c3556M c3556S 1) c3556tl.values = true := by
  decide +kernel
theorem c3556tr_closed : every (GhostNGram.checkLocal c3556M c3556S 1) c3556tr.values = true := by
  decide +kernel
theorem c3556t_closed : every (GhostNGram.checkLocal c3556M c3556S 1) c3556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c3556tl c3556tr (by decide +kernel) c3556tl_closed c3556tr_closed
noncomputable def c3556 : VerifiedNonhalting4 := ⟨c3556M,
  GhostNGram.check_neverHalts c3556M c3556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3556t_closed)⟩
noncomputable def c3557M : Machine 4 := unpackMachine4 4926883477
noncomputable def c3557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fb0fe3fcb03ef0f83c10cc83fc00c03f00304cf2
noncomputable def c3557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3c3f33fccccf3ffbffef3f83fecff8cf3
noncomputable def c3557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3557tl c3557tr
noncomputable def c3557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3557t⟩
theorem c3557tl_closed : every (GhostNGram.checkLocal c3557M c3557S 1) c3557tl.values = true := by
  decide +kernel
theorem c3557tr_closed : every (GhostNGram.checkLocal c3557M c3557S 1) c3557tr.values = true := by
  decide +kernel
theorem c3557t_closed : every (GhostNGram.checkLocal c3557M c3557S 1) c3557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3557tl c3557tr (by decide +kernel) c3557tl_closed c3557tr_closed
noncomputable def c3557 : VerifiedNonhalting4 := ⟨c3557M,
  GhostNGram.check_neverHalts c3557M c3557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3557t_closed)⟩
noncomputable def c3558M : Machine 4 := unpackMachine4 4926883497
noncomputable def c3558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccfc0fbc3e33cc33200c03fc0304cf2
noncomputable def c3558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3558t⟩
theorem c3558t_closed : every (GhostNGram.checkLocal c3558M c3558S 1) c3558t.values = true := by
  decide +kernel
noncomputable def c3558 : VerifiedNonhalting4 := ⟨c3558M,
  GhostNGram.check_neverHalts c3558M c3558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3558t_closed)⟩
noncomputable def c3559M : Machine 4 := unpackMachine4 4926883537
noncomputable def c3559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303e0cc8cf23fc80c100c03f00ff03c1
noncomputable def c3559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cff3333fffec3fbcfecff8cf3
noncomputable def c3559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3559tl c3559tr
noncomputable def c3559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3559t⟩
theorem c3559tl_closed : every (GhostNGram.checkLocal c3559M c3559S 1) c3559tl.values = true := by
  decide +kernel
theorem c3559tr_closed : every (GhostNGram.checkLocal c3559M c3559S 1) c3559tr.values = true := by
  decide +kernel
theorem c3559t_closed : every (GhostNGram.checkLocal c3559M c3559S 1) c3559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3559tl c3559tr (by decide +kernel) c3559tl_closed c3559tr_closed
noncomputable def c3559 : VerifiedNonhalting4 := ⟨c3559M,
  GhostNGram.check_neverHalts c3559M c3559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3559t_closed)⟩
noncomputable def c3560M : Machine 4 := unpackMachine4 4926883557
noncomputable def c3560tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f8cf23fc83c100c03fc0304332
noncomputable def c3560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cff3333fffec3fbcfecff8cf3
noncomputable def c3560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3560tl c3560tr
noncomputable def c3560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3560t⟩
theorem c3560tl_closed : every (GhostNGram.checkLocal c3560M c3560S 1) c3560tl.values = true := by
  decide +kernel
theorem c3560tr_closed : every (GhostNGram.checkLocal c3560M c3560S 1) c3560tr.values = true := by
  decide +kernel
theorem c3560t_closed : every (GhostNGram.checkLocal c3560M c3560S 1) c3560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3560tl c3560tr (by decide +kernel) c3560tl_closed c3560tr_closed
noncomputable def c3560 : VerifiedNonhalting4 := ⟨c3560M,
  GhostNGram.check_neverHalts c3560M c3560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3560t_closed)⟩
noncomputable def c3561M : Machine 4 := unpackMachine4 4926883577
noncomputable def c3561tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f80fe0fc8ff2c0f83c10cc83fc00c03f00304cf2
noncomputable def c3561tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcf0fccff3333cffefff83fe33fbcfecff8cf3
noncomputable def c3561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c3561tl c3561tr
noncomputable def c3561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3561t⟩
theorem c3561tl_closed : every (GhostNGram.checkLocal c3561M c3561S 1) c3561tl.values = true := by
  decide +kernel
theorem c3561tr_closed : every (GhostNGram.checkLocal c3561M c3561S 1) c3561tr.values = true := by
  decide +kernel
theorem c3561t_closed : every (GhostNGram.checkLocal c3561M c3561S 1) c3561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c3561tl c3561tr (by decide +kernel) c3561tl_closed c3561tr_closed
noncomputable def c3561 : VerifiedNonhalting4 := ⟨c3561M,
  GhostNGram.check_neverHalts c3561M c3561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3561t_closed)⟩
noncomputable def c3562M : Machine 4 := unpackMachine4 4926883597
noncomputable def c3562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303e0cc8cf23fc80c100c03f00ff03c1
noncomputable def c3562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0fccff3333fffec3fbcfecff8cf3
noncomputable def c3562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3562tl c3562tr
noncomputable def c3562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3562t⟩
theorem c3562tl_closed : every (GhostNGram.checkLocal c3562M c3562S 1) c3562tl.values = true := by
  decide +kernel
theorem c3562tr_closed : every (GhostNGram.checkLocal c3562M c3562S 1) c3562tr.values = true := by
  decide +kernel
theorem c3562t_closed : every (GhostNGram.checkLocal c3562M c3562S 1) c3562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3562tl c3562tr (by decide +kernel) c3562tl_closed c3562tr_closed
noncomputable def c3562 : VerifiedNonhalting4 := ⟨c3562M,
  GhostNGram.check_neverHalts c3562M c3562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3562t_closed)⟩
noncomputable def c3563M : Machine 4 := unpackMachine4 4990931217
noncomputable def c3563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e33c8ff2c0f83cd00c03300304332
noncomputable def c3563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf33ccff3333f3fefcfb0fef3fbffe
noncomputable def c3563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c3563tl c3563tr
noncomputable def c3563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3563t⟩
theorem c3563tl_closed : every (GhostNGram.checkLocal c3563M c3563S 1) c3563tl.values = true := by
  decide +kernel
theorem c3563tr_closed : every (GhostNGram.checkLocal c3563M c3563S 1) c3563tr.values = true := by
  decide +kernel
theorem c3563t_closed : every (GhostNGram.checkLocal c3563M c3563S 1) c3563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c3563tl c3563tr (by decide +kernel) c3563tl_closed c3563tr_closed
noncomputable def c3563 : VerifiedNonhalting4 := ⟨c3563M,
  GhostNGram.check_neverHalts c3563M c3563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3563t_closed)⟩
noncomputable def c3564M : Machine 4 := unpackMachine4 4991011217
noncomputable def c3564tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303e0cc8cf23fc83c100c03f003043fd
noncomputable def c3564tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cff3333fffec3fbcfecff8cf3
noncomputable def c3564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3564tl c3564tr
noncomputable def c3564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3564t⟩
theorem c3564tl_closed : every (GhostNGram.checkLocal c3564M c3564S 1) c3564tl.values = true := by
  decide +kernel
theorem c3564tr_closed : every (GhostNGram.checkLocal c3564M c3564S 1) c3564tr.values = true := by
  decide +kernel
theorem c3564t_closed : every (GhostNGram.checkLocal c3564M c3564S 1) c3564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3564tl c3564tr (by decide +kernel) c3564tl_closed c3564tr_closed
noncomputable def c3564 : VerifiedNonhalting4 := ⟨c3564M,
  GhostNGram.check_neverHalts c3564M c3564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3564t_closed)⟩
noncomputable def c3565M : Machine 4 := unpackMachine4 5246883217
noncomputable def c3565t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf000fcf2f0fb00ffccb3323ccb0c100c00c10cc8cf2
noncomputable def c3565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3565t⟩
theorem c3565t_closed : every (GhostNGram.checkLocal c3565M c3565S 1) c3565t.values = true := by
  decide +kernel
noncomputable def c3565 : VerifiedNonhalting4 := ⟨c3565M,
  GhostNGram.check_neverHalts c3565M c3565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3565t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137
