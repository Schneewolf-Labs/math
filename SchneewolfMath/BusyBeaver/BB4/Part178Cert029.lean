import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part178
noncomputable def c2450M : Machine 4 := unpackMachine4 12335365597
noncomputable def c2450tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x134dbf36400000032810012fb53304004bedb7e400000000600ab4800779400132a6df90ab48000281
noncomputable def c2450tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x27277db74809cd254dc20273695370809cca9b6be00132a433656928000382000a000163809cbedb6be
noncomputable def c2450tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1303837913) c2450tll c2450tlr
noncomputable def c2450tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4e5a77da5bd396d25496f4e5b69525bc004d25486702732a4a8dc09cbed2a370013695219c0004a90b2700014dbec9c0005b6fb270000fb5205c0005a904830001b7d920c0005216483015603bec9c0029df6a2f
noncomputable def c2450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22951232643) c2450tl c2450tr
noncomputable def c2450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x1f6dca9b3becfb52d2a52547da52a4a5485b6fa6de03bc0038000), (unpackWindows 6 3 5 0x9c80ab2ad200240028000), c2450t⟩
theorem c2450tll_closed : every (GhostNGram.checkLocal c2450M c2450S 2) c2450tll.values = true := by
  decide +kernel
theorem c2450tlr_closed : every (GhostNGram.checkLocal c2450M c2450S 2) c2450tlr.values = true := by
  decide +kernel
theorem c2450tl_closed : every (GhostNGram.checkLocal c2450M c2450S 2) c2450tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1303837913) c2450tll c2450tlr (by decide +kernel) c2450tll_closed c2450tlr_closed
theorem c2450tr_closed : every (GhostNGram.checkLocal c2450M c2450S 2) c2450tr.values = true := by
  decide +kernel
theorem c2450t_closed : every (GhostNGram.checkLocal c2450M c2450S 2) c2450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22951232643) c2450tl c2450tr (by decide +kernel) c2450tl_closed c2450tr_closed
noncomputable def c2450 : VerifiedNonhalting4 := ⟨c2450M,
  GhostNGram.check_neverHalts c2450M c2450S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2450t_closed)⟩
noncomputable def c2451M : Machine 4 := unpackMachine4 14895365597
noncomputable def c2451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcc3ef0cc3fff0c40f100c0cfcf3f3c32
noncomputable def c2451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2451t⟩
theorem c2451t_closed : every (GhostNGram.checkLocal c2451M c2451S 1) c2451t.values = true := by
  decide +kernel
noncomputable def c2451 : VerifiedNonhalting4 := ⟨c2451M,
  GhostNGram.check_neverHalts c2451M c2451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2451t_closed)⟩
noncomputable def c2452M : Machine 4 := unpackMachine4 17455365597
noncomputable def c2452t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0ffcfef0cc3ff30f80f1f0cbcfc00c0cfcf0c4cfe
noncomputable def c2452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2452t⟩
theorem c2452t_closed : every (GhostNGram.checkLocal c2452M c2452S 1) c2452t.values = true := by
  decide +kernel
noncomputable def c2452 : VerifiedNonhalting4 := ⟨c2452M,
  GhostNGram.check_neverHalts c2452M c2452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2452t_closed)⟩
noncomputable def c2453M : Machine 4 := unpackMachine4 18735365597
noncomputable def c2453t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff30f80f1f0cbcfc00c0cfcf0c7c33
noncomputable def c2453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2453t⟩
theorem c2453t_closed : every (GhostNGram.checkLocal c2453M c2453S 1) c2453t.values = true := by
  decide +kernel
noncomputable def c2453 : VerifiedNonhalting4 := ⟨c2453M,
  GhostNGram.check_neverHalts c2453M c2453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2453t_closed)⟩
noncomputable def c2454M : Machine 4 := unpackMachine4 21295365597
noncomputable def c2454tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1178ca04002d6358ac2ad20000a0400000032812ad2001da500029db38ac000000006000004e2f180000158bc600002ce358ac
noncomputable def c2454tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x55c6b1abf00011ac5e5c05580ed9a70156d9c6afc0558000483000a0001638002ce2f58e000b58bd6380003671797
noncomputable def c2454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1551154283394) c2454tl c2454tr
noncomputable def c2454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2b1ace353b671ac5b38d62f9c5e03b40038000), (unpackWindows 4 3 5 0x15655a40028000), c2454t⟩
theorem c2454tl_closed : every (GhostNGram.checkLocal c2454M c2454S 2) c2454tl.values = true := by
  decide +kernel
theorem c2454tr_closed : every (GhostNGram.checkLocal c2454M c2454S 2) c2454tr.values = true := by
  decide +kernel
theorem c2454t_closed : every (GhostNGram.checkLocal c2454M c2454S 2) c2454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1551154283394) c2454tl c2454tr (by decide +kernel) c2454tl_closed c2454tr_closed
noncomputable def c2454 : VerifiedNonhalting4 := ⟨c2454M,
  GhostNGram.check_neverHalts c2454M c2454S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2454t_closed)⟩
noncomputable def c2455M : Machine 4 := unpackMachine4 23855365597
noncomputable def c2455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e33f83f1f0c83f2f3f3c3100c03f033f00f1
noncomputable def c2455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0cfc3f0ff8ffefff8cff
noncomputable def c2455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2455tl c2455tr
noncomputable def c2455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2455t⟩
theorem c2455tl_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455tl.values = true := by
  decide +kernel
theorem c2455tr_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455tr.values = true := by
  decide +kernel
theorem c2455t_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2455tl c2455tr (by decide +kernel) c2455tl_closed c2455tr_closed
noncomputable def c2455 : VerifiedNonhalting4 := ⟨c2455M,
  GhostNGram.check_neverHalts c2455M c2455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2455t_closed)⟩
noncomputable def c2456M : Machine 4 := unpackMachine4 815573257
noncomputable def c2456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef0cfccdc3c4ccdf0cbf0cf0c730c00c030c3c300f1
noncomputable def c2456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2456t⟩
theorem c2456t_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456t.values = true := by
  decide +kernel
noncomputable def c2456 : VerifiedNonhalting4 := ⟨c2456M,
  GhostNGram.check_neverHalts c2456M c2456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2456t_closed)⟩
noncomputable def c2457M : Machine 4 := unpackMachine4 815573297
noncomputable def c2457tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7f0c30c7c310c3330c00c000cc030f0c
noncomputable def c2457tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cfc3303cfc323034ccdf334c3e
noncomputable def c2457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2457tl c2457tr
noncomputable def c2457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2457t⟩
theorem c2457tl_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457tl.values = true := by
  decide +kernel
theorem c2457tr_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457tr.values = true := by
  decide +kernel
theorem c2457t_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2457tl c2457tr (by decide +kernel) c2457tl_closed c2457tr_closed
noncomputable def c2457 : VerifiedNonhalting4 := ⟨c2457M,
  GhostNGram.check_neverHalts c2457M c2457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2457t_closed)⟩
noncomputable def c2458M : Machine 4 := unpackMachine4 815573337
noncomputable def c2458tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5a432812ad2001e854055d1f4c442ad20000a040000003281015603d30900029e98b2c0000000060000062d218000014c5a450002be98b2c
noncomputable def c2458tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1574c5a32d71680f47e25c5b47d1f8805580004835a4a0000e08002800058e2ae2fa3e8d4ab89e986d92ae2fa61b64002e2d258e
noncomputable def c2458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736753154613) c2458tl c2458tr
noncomputable def c2458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1f4c1e98a62d47d007a62d27d1e7a3c0038000), (unpackWindows 5 3 5 0x1571015655a40028000), c2458t⟩
theorem c2458tl_closed : every (GhostNGram.checkLocal c2458M c2458S 2) c2458tl.values = true := by
  decide +kernel
theorem c2458tr_closed : every (GhostNGram.checkLocal c2458M c2458S 2) c2458tr.values = true := by
  decide +kernel
theorem c2458t_closed : every (GhostNGram.checkLocal c2458M c2458S 2) c2458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736753154613) c2458tl c2458tr (by decide +kernel) c2458tl_closed c2458tr_closed
noncomputable def c2458 : VerifiedNonhalting4 := ⟨c2458M,
  GhostNGram.check_neverHalts c2458M c2458S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2458t_closed)⟩
noncomputable def c2459M : Machine 4 := unpackMachine4 815573357
noncomputable def c2459tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x62ce2812ad2001e054ab480002810000000ca04000360328100014c59c5005580f0c240000000060000059b018000010c59c50055e2d4c4c
noncomputable def c2459tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x55800048301578b3670c002d9b058e000b0c59ae8002d3166ba2ae74c5a8d56928000382000a7862cb4002da98b2d2ae70c5a8d4002800058e
noncomputable def c2459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 103602197) c2459tl c2459tr
noncomputable def c2459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2d4c1e18a62d0c5b16a59b001e18b340038000), (unpackWindows 4 3 5 0x15655a40028000), c2459t⟩
theorem c2459tl_closed : every (GhostNGram.checkLocal c2459M c2459S 2) c2459tl.values = true := by
  decide +kernel
theorem c2459tr_closed : every (GhostNGram.checkLocal c2459M c2459S 2) c2459tr.values = true := by
  decide +kernel
theorem c2459t_closed : every (GhostNGram.checkLocal c2459M c2459S 2) c2459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 103602197) c2459tl c2459tr (by decide +kernel) c2459tl_closed c2459tr_closed
noncomputable def c2459 : VerifiedNonhalting4 := ⟨c2459M,
  GhostNGram.check_neverHalts c2459M c2459S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2459t_closed)⟩
noncomputable def c2460M : Machine 4 := unpackMachine4 815573377
noncomputable def c2460tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0cdfc0c8f0f1fc3c4f0cdfcc33f031000c0330c3cc3000f1
noncomputable def c2460tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcccff0330ccccf3333f0fbfc3efc0f80c3e0f0f8f033
noncomputable def c2460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c2460tl c2460tr
noncomputable def c2460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2460t⟩
theorem c2460tl_closed : every (GhostNGram.checkLocal c2460M c2460S 2) c2460tl.values = true := by
  decide +kernel
theorem c2460tr_closed : every (GhostNGram.checkLocal c2460M c2460S 2) c2460tr.values = true := by
  decide +kernel
theorem c2460t_closed : every (GhostNGram.checkLocal c2460M c2460S 2) c2460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c2460tl c2460tr (by decide +kernel) c2460tl_closed c2460tr_closed
noncomputable def c2460 : VerifiedNonhalting4 := ⟨c2460M,
  GhostNGram.check_neverHalts c2460M c2460S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2460t_closed)⟩
noncomputable def c2461M : Machine 4 := unpackMachine4 815573437
noncomputable def c2461tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc0f3f0fcfc3f0f0000c00f303c3c033f0
noncomputable def c2461tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcf03f3c3fcf3f33cfffc0333c3ccf00f3c
noncomputable def c2461tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c2461tll c2461tlr
noncomputable def c2461trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f34f3cdfcf37f0cd003c40cf13c33433cd
noncomputable def c2461trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffccf0333cfcc303e3ff37ffcdfc0c83f3e
noncomputable def c2461tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c2461trl c2461trr
noncomputable def c2461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258097) c2461tl c2461tr
noncomputable def c2461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c2461t⟩
theorem c2461tll_closed : every (GhostNGram.checkLocal c2461M c2461S 2) c2461tll.values = true := by
  decide +kernel
theorem c2461tlr_closed : every (GhostNGram.checkLocal c2461M c2461S 2) c2461tlr.values = true := by
  decide +kernel
theorem c2461tl_closed : every (GhostNGram.checkLocal c2461M c2461S 2) c2461tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c2461tll c2461tlr (by decide +kernel) c2461tll_closed c2461tlr_closed
theorem c2461trl_closed : every (GhostNGram.checkLocal c2461M c2461S 2) c2461trl.values = true := by
  decide +kernel
theorem c2461trr_closed : every (GhostNGram.checkLocal c2461M c2461S 2) c2461trr.values = true := by
  decide +kernel
theorem c2461tr_closed : every (GhostNGram.checkLocal c2461M c2461S 2) c2461tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c2461trl c2461trr (by decide +kernel) c2461trl_closed c2461trr_closed
theorem c2461t_closed : every (GhostNGram.checkLocal c2461M c2461S 2) c2461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258097) c2461tl c2461tr (by decide +kernel) c2461tl_closed c2461tr_closed
noncomputable def c2461 : VerifiedNonhalting4 := ⟨c2461M,
  GhostNGram.check_neverHalts c2461M c2461S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2461t_closed)⟩
noncomputable def c2462M : Machine 4 := unpackMachine4 815573457
noncomputable def c2462t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fbc33f0c8ccdf334c3e33c7c3103c4f3c00c033cfcf3cf1
noncomputable def c2462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2462t⟩
theorem c2462t_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462t.values = true := by
  decide +kernel
noncomputable def c2462 : VerifiedNonhalting4 := ⟨c2462M,
  GhostNGram.check_neverHalts c2462M c2462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2462t_closed)⟩
noncomputable def c2463M : Machine 4 := unpackMachine4 815573477
noncomputable def c2463tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcf00f3c0fcf0f33c000c00f300ccf3f33c
noncomputable def c2463tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3433cd3cf34f0cdfc0c400f1033c7f0cd
noncomputable def c2463tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261948) c2463tll c2463tlr
noncomputable def c2463trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfcbf0f20cfcbf0320ff34ffcdfff34f0f2
noncomputable def c2463trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffccf0333cfcc303e0ffc8fff2fffc83f3e
noncomputable def c2463tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c2463trl c2463trr
noncomputable def c2463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c2463tl c2463tr
noncomputable def c2463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c2463t⟩
theorem c2463tll_closed : every (GhostNGram.checkLocal c2463M c2463S 2) c2463tll.values = true := by
  decide +kernel
theorem c2463tlr_closed : every (GhostNGram.checkLocal c2463M c2463S 2) c2463tlr.values = true := by
  decide +kernel
theorem c2463tl_closed : every (GhostNGram.checkLocal c2463M c2463S 2) c2463tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261948) c2463tll c2463tlr (by decide +kernel) c2463tll_closed c2463tlr_closed
theorem c2463trl_closed : every (GhostNGram.checkLocal c2463M c2463S 2) c2463trl.values = true := by
  decide +kernel
theorem c2463trr_closed : every (GhostNGram.checkLocal c2463M c2463S 2) c2463trr.values = true := by
  decide +kernel
theorem c2463tr_closed : every (GhostNGram.checkLocal c2463M c2463S 2) c2463tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c2463trl c2463trr (by decide +kernel) c2463trl_closed c2463trr_closed
theorem c2463t_closed : every (GhostNGram.checkLocal c2463M c2463S 2) c2463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c2463tl c2463tr (by decide +kernel) c2463tl_closed c2463tr_closed
noncomputable def c2463 : VerifiedNonhalting4 := ⟨c2463M,
  GhostNGram.check_neverHalts c2463M c2463S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2463t_closed)⟩
noncomputable def c2464M : Machine 4 := unpackMachine4 815573497
noncomputable def c2464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc3333cfc323337ccd30f80f1fcf3c310cf003030f3c3c3cf3c0d
noncomputable def c2464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2464t⟩
theorem c2464t_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464t.values = true := by
  decide +kernel
noncomputable def c2464 : VerifiedNonhalting4 := ⟨c2464M,
  GhostNGram.check_neverHalts c2464M c2464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2464t_closed)⟩
noncomputable def c2465M : Machine 4 := unpackMachine4 815573557
noncomputable def c2465tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x29e59b2d000ac666cf400066d12812ad20000a0400000032812ad2001e454057b18ccd4015f26333500004b36894000000006000003336894015603cb2900579e4ccd4
noncomputable def c2465tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15f2666b6c0579e59adb000b2cd9f180558000483015ec666b6d6928000382000a0001638afa9e4c6652beac631994afac98c6652bea03c9994002b3367c6
noncomputable def c2465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 748264253) c2465tl c2465tr
noncomputable def c2465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x79664ccb199966cccd80791e4c9318c6300038000), (unpackWindows 5 3 5 0xaf015655a40028000), c2465t⟩
theorem c2465tl_closed : every (GhostNGram.checkLocal c2465M c2465S 2) c2465tl.values = true := by
  decide +kernel
theorem c2465tr_closed : every (GhostNGram.checkLocal c2465M c2465S 2) c2465tr.values = true := by
  decide +kernel
theorem c2465t_closed : every (GhostNGram.checkLocal c2465M c2465S 2) c2465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 748264253) c2465tl c2465tr (by decide +kernel) c2465tl_closed c2465tr_closed
noncomputable def c2465 : VerifiedNonhalting4 := ⟨c2465M,
  GhostNGram.check_neverHalts c2465M c2465S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2465t_closed)⟩
noncomputable def c2466M : Machine 4 := unpackMachine4 815589217
noncomputable def c2466t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf33cfbc3e0cfbf3ef0c8ccdf3340f100c3c31f034c3e
noncomputable def c2466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2466t⟩
theorem c2466t_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466t.values = true := by
  decide +kernel
noncomputable def c2466 : VerifiedNonhalting4 := ⟨c2466M,
  GhostNGram.check_neverHalts c2466M c2466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2466t_closed)⟩
noncomputable def c2467M : Machine 4 := unpackMachine4 2095597217
noncomputable def c2467tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc4cf1f3c43f1c3c3c3100c303003c00f1
noncomputable def c2467tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3fc33f03c30ff0f8cfef337c3230fbcfe
noncomputable def c2467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2467tl c2467tr
noncomputable def c2467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2467t⟩
theorem c2467tl_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467tl.values = true := by
  decide +kernel
theorem c2467tr_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467tr.values = true := by
  decide +kernel
theorem c2467t_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2467tl c2467tr (by decide +kernel) c2467tl_closed c2467tr_closed
noncomputable def c2467 : VerifiedNonhalting4 := ⟨c2467M,
  GhostNGram.check_neverHalts c2467M c2467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2467t_closed)⟩
noncomputable def c2468M : Machine 4 := unpackMachine4 815653237
noncomputable def c2468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfc3230f8cfd03c70f1f3f7fcccf30fccc33003000300cc0f33c31
noncomputable def c2468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2468t⟩
theorem c2468t_closed : every (GhostNGram.checkLocal c2468M c2468S 1) c2468t.values = true := by
  decide +kernel
noncomputable def c2468 : VerifiedNonhalting4 := ⟨c2468M,
  GhostNGram.check_neverHalts c2468M c2468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2468t_closed)⟩
noncomputable def c2469M : Machine 4 := unpackMachine4 815653337
noncomputable def c2469tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5a432812ad2001ea54055d5f5c442ad20000a040000003281015603d70900029eb8b2c0000000060000062d218000015c5a450002beb8b2c
noncomputable def c2469tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1575c5a32d71680f57e25c5b57d5f8805580004835a4a0000e08002800058e2ae2fabead4ab89eb86d92ae2fae1b64002e2d258e
noncomputable def c2469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736753285813) c2469tl c2469tr
noncomputable def c2469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1f5c1eb8ae2d57d407ae2d27d5e7abc0038000), (unpackWindows 5 3 5 0x1571015655a40028000), c2469t⟩
theorem c2469tl_closed : every (GhostNGram.checkLocal c2469M c2469S 2) c2469tl.values = true := by
  decide +kernel
theorem c2469tr_closed : every (GhostNGram.checkLocal c2469M c2469S 2) c2469tr.values = true := by
  decide +kernel
theorem c2469t_closed : every (GhostNGram.checkLocal c2469M c2469S 2) c2469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736753285813) c2469tl c2469tr (by decide +kernel) c2469tl_closed c2469tr_closed
noncomputable def c2469 : VerifiedNonhalting4 := ⟨c2469M,
  GhostNGram.check_neverHalts c2469M c2469S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2469t_closed)⟩
noncomputable def c2470M : Machine 4 := unpackMachine4 815653377
noncomputable def c2470tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f032003c4f0fdfc3f7f3cc000c033cc3cf33f031
noncomputable def c2470tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfcc33f33cfcfff3e03cf83f3e3fcf8f033
noncomputable def c2470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c2470tl c2470tr
noncomputable def c2470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2470t⟩
theorem c2470tl_closed : every (GhostNGram.checkLocal c2470M c2470S 2) c2470tl.values = true := by
  decide +kernel
theorem c2470tr_closed : every (GhostNGram.checkLocal c2470M c2470S 2) c2470tr.values = true := by
  decide +kernel
theorem c2470t_closed : every (GhostNGram.checkLocal c2470M c2470S 2) c2470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c2470tl c2470tr (by decide +kernel) c2470tl_closed c2470tr_closed
noncomputable def c2470 : VerifiedNonhalting4 := ⟨c2470M,
  GhostNGram.check_neverHalts c2470M c2470S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2470t_closed)⟩
noncomputable def c2471M : Machine 4 := unpackMachine4 815653437
noncomputable def c2471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f0c8c3e33f7c3103c7cfd3ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c2471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2471t⟩
theorem c2471t_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471t.values = true := by
  decide +kernel
noncomputable def c2471 : VerifiedNonhalting4 := ⟨c2471M,
  GhostNGram.check_neverHalts c2471M c2471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2471t_closed)⟩
noncomputable def c2472M : Machine 4 := unpackMachine4 815653457
noncomputable def c2472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0cccfdf3f7c32fff3c3100c03fc3ff00f1
noncomputable def c2472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2472t⟩
theorem c2472t_closed : every (GhostNGram.checkLocal c2472M c2472S 1) c2472t.values = true := by
  decide +kernel
noncomputable def c2472 : VerifiedNonhalting4 := ⟨c2472M,
  GhostNGram.check_neverHalts c2472M c2472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2472t_closed)⟩
noncomputable def c2473M : Machine 4 := unpackMachine4 4655685217
noncomputable def c2473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8cf2f3cb03ec3c703200c3c3103c7c32
noncomputable def c2473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc33f03cccf3ffbffef3f83fecff8c33
noncomputable def c2473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2473tl c2473tr
noncomputable def c2473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2473t⟩
theorem c2473tl_closed : every (GhostNGram.checkLocal c2473M c2473S 1) c2473tl.values = true := by
  decide +kernel
theorem c2473tr_closed : every (GhostNGram.checkLocal c2473M c2473S 1) c2473tr.values = true := by
  decide +kernel
theorem c2473t_closed : every (GhostNGram.checkLocal c2473M c2473S 1) c2473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2473tl c2473tr (by decide +kernel) c2473tl_closed c2473tr_closed
noncomputable def c2473 : VerifiedNonhalting4 := ⟨c2473M,
  GhostNGram.check_neverHalts c2473M c2473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2473t_closed)⟩
noncomputable def c2474M : Machine 4 := unpackMachine4 8495685337
noncomputable def c2474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc0f30f8cfef3fbc3103c4c0c00c000cf033c32
noncomputable def c2474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2474t⟩
theorem c2474t_closed : every (GhostNGram.checkLocal c2474M c2474S 1) c2474t.values = true := by
  decide +kernel
noncomputable def c2474 : VerifiedNonhalting4 := ⟨c2474M,
  GhostNGram.check_neverHalts c2474M c2474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2474t_closed)⟩
noncomputable def c2475M : Machine 4 := unpackMachine4 8495685377
noncomputable def c2475t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc0ff3fbc3e33f8c3300f80f1f0cbc0c00c0c0cf0c4c3e
noncomputable def c2475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2475t⟩
theorem c2475t_closed : every (GhostNGram.checkLocal c2475M c2475S 1) c2475t.values = true := by
  decide +kernel
noncomputable def c2475 : VerifiedNonhalting4 := ⟨c2475M,
  GhostNGram.check_neverHalts c2475M c2475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2475t_closed)⟩
noncomputable def c2476M : Machine 4 := unpackMachine4 8495685397
noncomputable def c2476t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303c03333fbcfef0cfc32f0c40f1f0300300030c0c30c4c3e
noncomputable def c2476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2476t⟩
theorem c2476t_closed : every (GhostNGram.checkLocal c2476M c2476S 1) c2476t.values = true := by
  decide +kernel
noncomputable def c2476 : VerifiedNonhalting4 := ⟨c2476M,
  GhostNGram.check_neverHalts c2476M c2476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2476t_closed)⟩
noncomputable def c2477M : Machine 4 := unpackMachine4 8495685537
noncomputable def c2477tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f0333c0fcf0f03c000c003f003fc3f03c
noncomputable def c2477tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfff3f3fc03ff033fcfc3f00cfc00ff0f3fc
noncomputable def c2477tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61692) c2477tll c2477tlr
noncomputable def c2477tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff3cfccf3cf3ff00f0fff8f0333c33ff0fe0c0f8f0fe03fc7fffcfc0c400f1fc0c833fe
noncomputable def c2477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65532) c2477tl c2477tr
noncomputable def c2477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xfcf0c0), c2477t⟩
theorem c2477tll_closed : every (GhostNGram.checkLocal c2477M c2477S 2) c2477tll.values = true := by
  decide +kernel
theorem c2477tlr_closed : every (GhostNGram.checkLocal c2477M c2477S 2) c2477tlr.values = true := by
  decide +kernel
theorem c2477tl_closed : every (GhostNGram.checkLocal c2477M c2477S 2) c2477tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61692) c2477tll c2477tlr (by decide +kernel) c2477tll_closed c2477tlr_closed
theorem c2477tr_closed : every (GhostNGram.checkLocal c2477M c2477S 2) c2477tr.values = true := by
  decide +kernel
theorem c2477t_closed : every (GhostNGram.checkLocal c2477M c2477S 2) c2477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65532) c2477tl c2477tr (by decide +kernel) c2477tl_closed c2477tr_closed
noncomputable def c2477 : VerifiedNonhalting4 := ⟨c2477M,
  GhostNGram.check_neverHalts c2477M c2477S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2477t_closed)⟩
noncomputable def c2478M : Machine 4 := unpackMachine4 14895741217
noncomputable def c2478tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x188eacf4ab4807ab3d000118eacf40558f56c2500011d58a040005b16615000bab62cb4000000328103eb6c463a0ab4800028103eb18c63a000000001804bea00006000faead88d803eb88c63a000062cc281
noncomputable def c2478tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1f88eab3c007db16acf001f18eab3c0558000483000b18ea768002e23a9da5a5e0002a7c00047537962ad2001de5800062d37965a4a0000e08007c631d55001f88c7554007db11d55000a0001638002db169b2
noncomputable def c2478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1552496475477) c2478tl c2478tr
noncomputable def c2478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x188ea31d007ad5b03d5ad8b5b11c46318c40018000), (unpackWindows 6 3 5 0x1697800f015655a40028000), c2478t⟩
theorem c2478tl_closed : every (GhostNGram.checkLocal c2478M c2478S 2) c2478tl.values = true := by
  decide +kernel
theorem c2478tr_closed : every (GhostNGram.checkLocal c2478M c2478S 2) c2478tr.values = true := by
  decide +kernel
theorem c2478t_closed : every (GhostNGram.checkLocal c2478M c2478S 2) c2478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1552496475477) c2478tl c2478tr (by decide +kernel) c2478tl_closed c2478tr_closed
noncomputable def c2478 : VerifiedNonhalting4 := ⟨c2478M,
  GhostNGram.check_neverHalts c2478M c2478S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2478t_closed)⟩
noncomputable def c2479M : Machine 4 := unpackMachine4 14895749217
noncomputable def c2479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e3337ccdf0c80f100c3c30f0c7c0d
noncomputable def c2479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff0cccf3f3cccfe0cf8f3efcfbcfe
noncomputable def c2479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2479tl c2479tr
noncomputable def c2479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2479t⟩
theorem c2479tl_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479tl.values = true := by
  decide +kernel
theorem c2479tr_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479tr.values = true := by
  decide +kernel
theorem c2479t_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2479tl c2479tr (by decide +kernel) c2479tl_closed c2479tr_closed
noncomputable def c2479 : VerifiedNonhalting4 := ⟨c2479M,
  GhostNGram.check_neverHalts c2479M c2479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2479t_closed)⟩
noncomputable def c2480M : Machine 4 := unpackMachine4 21295685337
noncomputable def c2480tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1890ca04ab8df1a6e12ae37c5f150ab480002810000000ca04002df1ac2c01578be35100006358914000000006000006b1218001560be3490ab48017c54
noncomputable def c2480tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x171ae2f8bbf01578d6232c05580004835a6a0002e7d71a82f8bbf2ae37c3ead971682f87ea000a0001638002eb1258e2ad2001ea59716e2f87ea
noncomputable def c2480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1551154283394) c2480tl c2480tr
noncomputable def c2480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbe358d6317c02f8be2e005f5890000), (unpackWindows 5 3 5 0x1571015655a40028000), c2480t⟩
theorem c2480tl_closed : every (GhostNGram.checkLocal c2480M c2480S 2) c2480tl.values = true := by
  decide +kernel
theorem c2480tr_closed : every (GhostNGram.checkLocal c2480M c2480S 2) c2480tr.values = true := by
  decide +kernel
theorem c2480t_closed : every (GhostNGram.checkLocal c2480M c2480S 2) c2480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1551154283394) c2480tl c2480tr (by decide +kernel) c2480tl_closed c2480tr_closed
noncomputable def c2480 : VerifiedNonhalting4 := ⟨c2480M,
  GhostNGram.check_neverHalts c2480M c2480S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2480t_closed)⟩
noncomputable def c2481M : Machine 4 := unpackMachine4 21295685397
noncomputable def c2481tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x49e32815a4a0000e08ab480119342ad20000a040000003281000b19564b0002d65792c00000000600000564f1800001793c600002de5792c
noncomputable def c2481tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1572bcaefd696800089f015608caa9c055cab2bbf0156000120c0004ab2797000b593d638002de4f58e2ad2001da580004af2797
noncomputable def c2481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090062) c2481tl c2481tr
noncomputable def c2481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2f2bd6578cab2bca55902320023793eb278000), (unpackWindows 4 3 5 0x15655a40028000), c2481t⟩
theorem c2481tl_closed : every (GhostNGram.checkLocal c2481M c2481S 2) c2481tl.values = true := by
  decide +kernel
theorem c2481tr_closed : every (GhostNGram.checkLocal c2481M c2481S 2) c2481tr.values = true := by
  decide +kernel
theorem c2481t_closed : every (GhostNGram.checkLocal c2481M c2481S 2) c2481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090062) c2481tl c2481tr (by decide +kernel) c2481tl_closed c2481tr_closed
noncomputable def c2481 : VerifiedNonhalting4 := ⟨c2481M,
  GhostNGram.check_neverHalts c2481M c2481S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2481t_closed)⟩
noncomputable def c2482M : Machine 4 := unpackMachine4 21295685537
noncomputable def c2482tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13ff3ffcf0c7cfc00c03f033f03fc
noncomputable def c2482tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0cfc3ff3ffcfef0c8c3e33f8ffe
noncomputable def c2482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2482tl c2482tr
noncomputable def c2482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2482t⟩
theorem c2482tl_closed : every (GhostNGram.checkLocal c2482M c2482S 1) c2482tl.values = true := by
  decide +kernel
theorem c2482tr_closed : every (GhostNGram.checkLocal c2482M c2482S 1) c2482tr.values = true := by
  decide +kernel
theorem c2482t_closed : every (GhostNGram.checkLocal c2482M c2482S 1) c2482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2482tl c2482tr (by decide +kernel) c2482tl_closed c2482tr_closed
noncomputable def c2482 : VerifiedNonhalting4 := ⟨c2482M,
  GhostNGram.check_neverHalts c2482M c2482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2482t_closed)⟩
noncomputable def c2483M : Machine 4 := unpackMachine4 21295685597
noncomputable def c2483tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4de32815a4a0000e08ab480119b42ad20000a040000003281000b19d66b0002d6779ac00000000600000566f180000179bc600002de779ac
noncomputable def c2483tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1573bceefd696800089f015608cea9c055ceb3bbf0156000120c0004eb3797000b59bd638002de6f58e2ad2001da580004ef3797
noncomputable def c2483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090062) c2483tl c2483tr
noncomputable def c2483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2f3bd6778ceb3bce7598233002379beb378000), (unpackWindows 4 3 5 0x15655a40028000), c2483t⟩
theorem c2483tl_closed : every (GhostNGram.checkLocal c2483M c2483S 2) c2483tl.values = true := by
  decide +kernel
theorem c2483tr_closed : every (GhostNGram.checkLocal c2483M c2483S 2) c2483tr.values = true := by
  decide +kernel
theorem c2483t_closed : every (GhostNGram.checkLocal c2483M c2483S 2) c2483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090062) c2483tl c2483tr (by decide +kernel) c2483tl_closed c2483tr_closed
noncomputable def c2483 : VerifiedNonhalting4 := ⟨c2483M,
  GhostNGram.check_neverHalts c2483M c2483S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2483t_closed)⟩
noncomputable def c2484M : Machine 4 := unpackMachine4 8495845237
noncomputable def c2484tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c4cf13c33f0cf0c4c0cf0300f000c3030c3c030c
noncomputable def c2484tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccff3fbc33f03cc3ef0fbff10fc4ff1f0c8cfe
noncomputable def c2484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2484tl c2484tr
noncomputable def c2484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2484t⟩
theorem c2484tl_closed : every (GhostNGram.checkLocal c2484M c2484S 1) c2484tl.values = true := by
  decide +kernel
theorem c2484tr_closed : every (GhostNGram.checkLocal c2484M c2484S 1) c2484tr.values = true := by
  decide +kernel
theorem c2484t_closed : every (GhostNGram.checkLocal c2484M c2484S 1) c2484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2484tl c2484tr (by decide +kernel) c2484tl_closed c2484tr_closed
noncomputable def c2484 : VerifiedNonhalting4 := ⟨c2484M,
  GhostNGram.check_neverHalts c2484M c2484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2484t_closed)⟩
noncomputable def c2485M : Machine 4 := unpackMachine4 8495845257
noncomputable def c2485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc3ec3c7c32f0cff0cf0c730c00c030c3c300f1
noncomputable def c2485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2485t⟩
theorem c2485t_closed : every (GhostNGram.checkLocal c2485M c2485S 1) c2485t.values = true := by
  decide +kernel
noncomputable def c2485 : VerifiedNonhalting4 := ⟨c2485M,
  GhostNGram.check_neverHalts c2485M c2485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2485t_closed)⟩
noncomputable def c2486M : Machine 4 := unpackMachine4 8495845337
noncomputable def c2486tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5a432812ae27a61b64055d1f4c442ad20000a040000003281015603d30900029e98b2c0000000060000062d218000014c5a450002be98b2c
noncomputable def c2486tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1574c5a32cab48007a172ae27a3e8dcab8be8fa375c5a03d1f89716d1f47e25a4a0000e08002800058e000b8b496380558000483
noncomputable def c2486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736786745049) c2486tl c2486tr
noncomputable def c2486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1f4c1e98a62d47d007a62d27d1e7a3c0038000), (unpackWindows 5 3 5 0x1571015655a40028000), c2486t⟩
theorem c2486tl_closed : every (GhostNGram.checkLocal c2486M c2486S 2) c2486tl.values = true := by
  decide +kernel
theorem c2486tr_closed : every (GhostNGram.checkLocal c2486M c2486S 2) c2486tr.values = true := by
  decide +kernel
theorem c2486t_closed : every (GhostNGram.checkLocal c2486M c2486S 2) c2486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736786745049) c2486tl c2486tr (by decide +kernel) c2486tl_closed c2486tr_closed
noncomputable def c2486 : VerifiedNonhalting4 := ⟨c2486M,
  GhostNGram.check_neverHalts c2486M c2486S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2486t_closed)⟩
noncomputable def c2487M : Machine 4 := unpackMachine4 8495845377
noncomputable def c2487tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303efc0f8f0f1fc3c7f032fcc33f031000c0330c3cc3000f1
noncomputable def c2487tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc33cf333fccccf0cf3c0cff0330f0f8fc3eff0f83333
noncomputable def c2487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3134) c2487tl c2487tr
noncomputable def c2487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2487t⟩
theorem c2487tl_closed : every (GhostNGram.checkLocal c2487M c2487S 2) c2487tl.values = true := by
  decide +kernel
theorem c2487tr_closed : every (GhostNGram.checkLocal c2487M c2487S 2) c2487tr.values = true := by
  decide +kernel
theorem c2487t_closed : every (GhostNGram.checkLocal c2487M c2487S 2) c2487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3134) c2487tl c2487tr (by decide +kernel) c2487tl_closed c2487tr_closed
noncomputable def c2487 : VerifiedNonhalting4 := ⟨c2487M,
  GhostNGram.check_neverHalts c2487M c2487S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2487t_closed)⟩
noncomputable def c2488M : Machine 4 := unpackMachine4 8495845397
noncomputable def c2488tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5a4a0000e08002800058e00130a49ae4004d2f06d100137bc1b440005ef0a242ad20000a0405580f0a2400000000600000429271400014bc28900000003281
noncomputable def c2488tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4d2f783700137bde0dcab48007817000a78524bc004c2978370156000120c000524e483025b4bdef08096def7bc2025a7852f280005e14483
noncomputable def c2488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40469363650) c2488tl c2488tr
noncomputable def c2488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2f7bd2f7852e78521495ef0a5e003c00038000), (unpackWindows 5 3 5 0xab2ad200240028000), c2488t⟩
theorem c2488tl_closed : every (GhostNGram.checkLocal c2488M c2488S 2) c2488tl.values = true := by
  decide +kernel
theorem c2488tr_closed : every (GhostNGram.checkLocal c2488M c2488S 2) c2488tr.values = true := by
  decide +kernel
theorem c2488t_closed : every (GhostNGram.checkLocal c2488M c2488S 2) c2488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40469363650) c2488tl c2488tr (by decide +kernel) c2488tl_closed c2488tr_closed
noncomputable def c2488 : VerifiedNonhalting4 := ⟨c2488M,
  GhostNGram.check_neverHalts c2488M c2488S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2488t_closed)⟩
noncomputable def c2489M : Machine 4 := unpackMachine4 8495845457
noncomputable def c2489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccff0fbc3230fbc3333c7c3103c4f3c00c033cfcf3cf1
noncomputable def c2489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2489t⟩
theorem c2489t_closed : every (GhostNGram.checkLocal c2489M c2489S 1) c2489t.values = true := by
  decide +kernel
noncomputable def c2489 : VerifiedNonhalting4 := ⟨c2489M,
  GhostNGram.check_neverHalts c2489M c2489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2489t_closed)⟩
noncomputable def c2490M : Machine 4 := unpackMachine4 8495845537
noncomputable def c2490tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff0f3fcfcff003fc3f3f3fcfc0cff00cfcfccf03f3c0ccf0003000fc00ff03ccf03cfc
noncomputable def c2490tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffcf3f33cf3cf3c33c3ffe3c0cff0cf0c0f80ff1fc0cbf0313fff3fffc003c433fe
noncomputable def c2490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c2490tl c2490tr
noncomputable def c2490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xfcf0c0), c2490t⟩
theorem c2490tl_closed : every (GhostNGram.checkLocal c2490M c2490S 2) c2490tl.values = true := by
  decide +kernel
theorem c2490tr_closed : every (GhostNGram.checkLocal c2490M c2490S 2) c2490tr.values = true := by
  decide +kernel
theorem c2490t_closed : every (GhostNGram.checkLocal c2490M c2490S 2) c2490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c2490tl c2490tr (by decide +kernel) c2490tl_closed c2490tr_closed
noncomputable def c2490 : VerifiedNonhalting4 := ⟨c2490M,
  GhostNGram.check_neverHalts c2490M c2490S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2490t_closed)⟩
noncomputable def c2491M : Machine 4 := unpackMachine4 9775853217
noncomputable def c2491tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc4c0df3c43f13fc7c3103c40f000c3030c3c0cf1
noncomputable def c2491tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccff3fbc33f03cc3ef0fbf0d0c34f0df0c8cfe
noncomputable def c2491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2491tl c2491tr
noncomputable def c2491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2491t⟩
theorem c2491tl_closed : every (GhostNGram.checkLocal c2491M c2491S 1) c2491tl.values = true := by
  decide +kernel
theorem c2491tr_closed : every (GhostNGram.checkLocal c2491M c2491S 1) c2491tr.values = true := by
  decide +kernel
theorem c2491t_closed : every (GhostNGram.checkLocal c2491M c2491S 1) c2491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2491tl c2491tr (by decide +kernel) c2491tl_closed c2491tr_closed
noncomputable def c2491 : VerifiedNonhalting4 := ⟨c2491M,
  GhostNGram.check_neverHalts c2491M c2491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2491t_closed)⟩
noncomputable def c2492M : Machine 4 := unpackMachine4 11055853217
noncomputable def c2492tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ef3c7c0df0c80f100c3030f0c4cf1
noncomputable def c2492tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fcf3333fc330cf8f3efcf8cf3
noncomputable def c2492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2492tl c2492tr
noncomputable def c2492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2492t⟩
theorem c2492tl_closed : every (GhostNGram.checkLocal c2492M c2492S 1) c2492tl.values = true := by
  decide +kernel
theorem c2492tr_closed : every (GhostNGram.checkLocal c2492M c2492S 1) c2492tr.values = true := by
  decide +kernel
theorem c2492t_closed : every (GhostNGram.checkLocal c2492M c2492S 1) c2492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2492tl c2492tr (by decide +kernel) c2492tl_closed c2492tr_closed
noncomputable def c2492 : VerifiedNonhalting4 := ⟨c2492M,
  GhostNGram.check_neverHalts c2492M c2492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2492t_closed)⟩
noncomputable def c2493M : Machine 4 := unpackMachine4 12335845217
noncomputable def c2493tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2675ad6ac80999d90aba000a0001638099b215ab202670ad6ac8004c2ac9c100135ab2704000000328100000000600ab480002810012c83a6c56928000382
noncomputable def c2493tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4c2b564f00135ad593c00056ac827000a7641cbc004b21564f0000c83985c05580ec8270001073120c00055904832ad2001d85c00042ac827
noncomputable def c2493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22951232643) c2493tl c2493tr
noncomputable def c2493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2b5ac2b5642a764190756ac855803b00038000), (unpackWindows 5 3 5 0xab2ad200240028000), c2493t⟩
theorem c2493tl_closed : every (GhostNGram.checkLocal c2493M c2493S 2) c2493tl.values = true := by
  decide +kernel
theorem c2493tr_closed : every (GhostNGram.checkLocal c2493M c2493S 2) c2493tr.values = true := by
  decide +kernel
theorem c2493t_closed : every (GhostNGram.checkLocal c2493M c2493S 2) c2493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22951232643) c2493tl c2493tr (by decide +kernel) c2493tl_closed c2493tr_closed
noncomputable def c2493 : VerifiedNonhalting4 := ⟨c2493M,
  GhostNGram.check_neverHalts c2493M c2493S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2493t_closed)⟩
noncomputable def c2494M : Machine 4 := unpackMachine4 14895845337
noncomputable def c2494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc3230fbc33f033c3100c000c30300f1
noncomputable def c2494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2494t⟩
theorem c2494t_closed : every (GhostNGram.checkLocal c2494M c2494S 1) c2494t.values = true := by
  decide +kernel
noncomputable def c2494 : VerifiedNonhalting4 := ⟨c2494M,
  GhostNGram.check_neverHalts c2494M c2494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2494t_closed)⟩
noncomputable def c2495M : Machine 4 := unpackMachine4 14895845537
noncomputable def c2495tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fff3fffcfcff00ffc0fff3f0fc0cff3f03c000c00ff03c3f0f3fc
noncomputable def c2495tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3ff3fffcf0333c3fff0ff0c0f833fe003c40ff1fc0c83ffe
noncomputable def c2495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258097) c2495tl c2495tr
noncomputable def c2495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2495t⟩
theorem c2495tl_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495tl.values = true := by
  decide +kernel
theorem c2495tr_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495tr.values = true := by
  decide +kernel
theorem c2495t_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258097) c2495tl c2495tr (by decide +kernel) c2495tl_closed c2495tr_closed
noncomputable def c2495 : VerifiedNonhalting4 := ⟨c2495M,
  GhostNGram.check_neverHalts c2495M c2495S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2495t_closed)⟩
noncomputable def c2496M : Machine 4 := unpackMachine4 21295845237
noncomputable def c2496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3333ffc3203c70f130fbfcccf30fccc33003000300cc0f33c31
noncomputable def c2496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2496t⟩
theorem c2496t_closed : every (GhostNGram.checkLocal c2496M c2496S 1) c2496t.values = true := by
  decide +kernel
noncomputable def c2496 : VerifiedNonhalting4 := ⟨c2496M,
  GhostNGram.check_neverHalts c2496M c2496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2496t_closed)⟩
noncomputable def c2497M : Machine 4 := unpackMachine4 21295845277
noncomputable def c2497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7fccf0c40f10f333cc00c00ccc330fcc
noncomputable def c2497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0ccc3f33ff0fe00f8c3e03f8c33
noncomputable def c2497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2497tl c2497tr
noncomputable def c2497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2497t⟩
theorem c2497tl_closed : every (GhostNGram.checkLocal c2497M c2497S 1) c2497tl.values = true := by
  decide +kernel
theorem c2497tr_closed : every (GhostNGram.checkLocal c2497M c2497S 1) c2497tr.values = true := by
  decide +kernel
theorem c2497t_closed : every (GhostNGram.checkLocal c2497M c2497S 1) c2497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2497tl c2497tr (by decide +kernel) c2497tl_closed c2497tr_closed
noncomputable def c2497 : VerifiedNonhalting4 := ⟨c2497M,
  GhostNGram.check_neverHalts c2497M c2497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2497t_closed)⟩
noncomputable def c2498M : Machine 4 := unpackMachine4 21295845337
noncomputable def c2498tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5a432812ae27ae1b64055d5f5c442ad20000a040000003281015603d70900029eb8b2c0000000060000062d218000015c5a450002beb8b2c
noncomputable def c2498tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1575c5a32cab48007a972ae27abeadcab8beafab75c5a03d5f89716d5f57e25a4a0000e08002800058e000b8b496380558000483
noncomputable def c2498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736786876121) c2498tl c2498tr
noncomputable def c2498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1f5c1eb8ae2d57d407ae2d27d5e7abc0038000), (unpackWindows 5 3 5 0x1571015655a40028000), c2498t⟩
theorem c2498tl_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498tl.values = true := by
  decide +kernel
theorem c2498tr_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498tr.values = true := by
  decide +kernel
theorem c2498t_closed : every (GhostNGram.checkLocal c2498M c2498S 2) c2498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736786876121) c2498tl c2498tr (by decide +kernel) c2498tl_closed c2498tr_closed
noncomputable def c2498 : VerifiedNonhalting4 := ⟨c2498M,
  GhostNGram.check_neverHalts c2498M c2498S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2498t_closed)⟩
noncomputable def c2499M : Machine 4 := unpackMachine4 21295845477
noncomputable def c2499tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7ffcf0c43fc00c0cfcf3f0ffc
noncomputable def c2499tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffcfe30fbc3e33fbc33
noncomputable def c2499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2499tl c2499tr
noncomputable def c2499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2499t⟩
theorem c2499tl_closed : every (GhostNGram.checkLocal c2499M c2499S 1) c2499tl.values = true := by
  decide +kernel
theorem c2499tr_closed : every (GhostNGram.checkLocal c2499M c2499S 1) c2499tr.values = true := by
  decide +kernel
theorem c2499t_closed : every (GhostNGram.checkLocal c2499M c2499S 1) c2499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2499tl c2499tr (by decide +kernel) c2499tl_closed c2499tr_closed
noncomputable def c2499 : VerifiedNonhalting4 := ⟨c2499M,
  GhostNGram.check_neverHalts c2499M c2499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2499t_closed)⟩
noncomputable def c2500M : Machine 4 := unpackMachine4 21295845497
noncomputable def c2500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc3230fbc33fff3c3100c03fc3ff00f1
noncomputable def c2500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2500t⟩
theorem c2500t_closed : every (GhostNGram.checkLocal c2500M c2500S 1) c2500t.values = true := by
  decide +kernel
noncomputable def c2500 : VerifiedNonhalting4 := ⟨c2500M,
  GhostNGram.check_neverHalts c2500M c2500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2500t_closed)⟩
noncomputable def c2501M : Machine 4 := unpackMachine4 21295845537
noncomputable def c2501tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13ff3ffcf0c7cfc00c03f033f03fc
noncomputable def c2501tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fccfff3fcffef0c8c3e33fbc33
noncomputable def c2501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2501tl c2501tr
noncomputable def c2501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2501t⟩
theorem c2501tl_closed : every (GhostNGram.checkLocal c2501M c2501S 1) c2501tl.values = true := by
  decide +kernel
theorem c2501tr_closed : every (GhostNGram.checkLocal c2501M c2501S 1) c2501tr.values = true := by
  decide +kernel
theorem c2501t_closed : every (GhostNGram.checkLocal c2501M c2501S 1) c2501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2501tl c2501tr (by decide +kernel) c2501tl_closed c2501tr_closed
noncomputable def c2501 : VerifiedNonhalting4 := ⟨c2501M,
  GhostNGram.check_neverHalts c2501M c2501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2501t_closed)⟩
noncomputable def c2502M : Machine 4 := unpackMachine4 23855845217
noncomputable def c2502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcffefffbc33f0c8c3e00c3c3103c43fe
noncomputable def c2502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2502t⟩
theorem c2502t_closed : every (GhostNGram.checkLocal c2502M c2502S 1) c2502t.values = true := by
  decide +kernel
noncomputable def c2502 : VerifiedNonhalting4 := ⟨c2502M,
  GhostNGram.check_neverHalts c2502M c2502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2502t_closed)⟩
noncomputable def c2503M : Machine 4 := unpackMachine4 877813277
noncomputable def c2503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x334ccdfc3030c3c300f13030f30fcc3c3000c0c300cc3c0c
noncomputable def c2503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfccfcf3fcfbc3e3cfbc33f3080c2c30b302c00bc02fc08c3e
noncomputable def c2503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2503tl c2503tr
noncomputable def c2503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2503t⟩
theorem c2503tl_closed : every (GhostNGram.checkLocal c2503M c2503S 1) c2503tl.values = true := by
  decide +kernel
theorem c2503tr_closed : every (GhostNGram.checkLocal c2503M c2503S 1) c2503tr.values = true := by
  decide +kernel
theorem c2503t_closed : every (GhostNGram.checkLocal c2503M c2503S 1) c2503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2503tl c2503tr (by decide +kernel) c2503tl_closed c2503tr_closed
noncomputable def c2503 : VerifiedNonhalting4 := ⟨c2503M,
  GhostNGram.check_neverHalts c2503M c2503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2503t_closed)⟩
noncomputable def c2504M : Machine 4 := unpackMachine4 877821277
noncomputable def c2504tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3000c3033c0c0cc0f3000c0c30f0c3f30
noncomputable def c2504tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc37c0d0c34f0d03c400dfc300310cc4c0d
noncomputable def c2504tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c2504tll c2504tlr
noncomputable def c2504trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc08302cc08f02c008c023337ccd000bc02
noncomputable def c2504trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cff3ef0cff3330fbc3ec308cc2f308f3e
noncomputable def c2504tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c2504trl c2504trr
noncomputable def c2504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2504tl c2504tr
noncomputable def c2504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2504t⟩
theorem c2504tll_closed : every (GhostNGram.checkLocal c2504M c2504S 1) c2504tll.values = true := by
  decide +kernel
theorem c2504tlr_closed : every (GhostNGram.checkLocal c2504M c2504S 1) c2504tlr.values = true := by
  decide +kernel
theorem c2504tl_closed : every (GhostNGram.checkLocal c2504M c2504S 1) c2504tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c2504tll c2504tlr (by decide +kernel) c2504tll_closed c2504tlr_closed
theorem c2504trl_closed : every (GhostNGram.checkLocal c2504M c2504S 1) c2504trl.values = true := by
  decide +kernel
theorem c2504trr_closed : every (GhostNGram.checkLocal c2504M c2504S 1) c2504trr.values = true := by
  decide +kernel
theorem c2504tr_closed : every (GhostNGram.checkLocal c2504M c2504S 1) c2504tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c2504trl c2504trr (by decide +kernel) c2504trl_closed c2504trr_closed
theorem c2504t_closed : every (GhostNGram.checkLocal c2504M c2504S 1) c2504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2504tl c2504tr (by decide +kernel) c2504tl_closed c2504tr_closed
noncomputable def c2504 : VerifiedNonhalting4 := ⟨c2504M,
  GhostNGram.check_neverHalts c2504M c2504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2504t_closed)⟩
noncomputable def c2505M : Machine 4 := unpackMachine4 877829277
noncomputable def c2505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3370020337f0c03c4ccdf033f303033c3000c0c303cc0f0c
noncomputable def c2505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf3f0ccf3efcfbf33f0fbcc230fbf020c0b302c30833e
noncomputable def c2505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2505tl c2505tr
noncomputable def c2505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2505t⟩
theorem c2505tl_closed : every (GhostNGram.checkLocal c2505M c2505S 1) c2505tl.values = true := by
  decide +kernel
theorem c2505tr_closed : every (GhostNGram.checkLocal c2505M c2505S 1) c2505tr.values = true := by
  decide +kernel
theorem c2505t_closed : every (GhostNGram.checkLocal c2505M c2505S 1) c2505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2505tl c2505tr (by decide +kernel) c2505tl_closed c2505tr_closed
noncomputable def c2505 : VerifiedNonhalting4 := ⟨c2505M,
  GhostNGram.check_neverHalts c2505M c2505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2505t_closed)⟩
noncomputable def c2506M : Machine 4 := unpackMachine4 877765337
noncomputable def c2506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc0230fbc0c00c000c30300f1
noncomputable def c2506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2506t⟩
theorem c2506t_closed : every (GhostNGram.checkLocal c2506M c2506S 1) c2506t.values = true := by
  decide +kernel
noncomputable def c2506 : VerifiedNonhalting4 := ⟨c2506M,
  GhostNGram.check_neverHalts c2506M c2506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2506t_closed)⟩
noncomputable def c2507M : Machine 4 := unpackMachine4 877813357
noncomputable def c2507t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef0ccc023037c0df00803103c4c0c00c000cf03000d
noncomputable def c2507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2507t⟩
theorem c2507t_closed : every (GhostNGram.checkLocal c2507M c2507S 1) c2507t.values = true := by
  decide +kernel
noncomputable def c2507 : VerifiedNonhalting4 := ⟨c2507M,
  GhostNGram.check_neverHalts c2507M c2507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2507t_closed)⟩
noncomputable def c2508M : Machine 4 := unpackMachine4 877829357
noncomputable def c2508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc3330fbc0200fbc3ef03400d3037c0c00c0c0c03c4002
noncomputable def c2508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2508t⟩
theorem c2508t_closed : every (GhostNGram.checkLocal c2508M c2508S 1) c2508t.values = true := by
  decide +kernel
noncomputable def c2508 : VerifiedNonhalting4 := ⟨c2508M,
  GhostNGram.check_neverHalts c2508M c2508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2508t_closed)⟩
noncomputable def c2509M : Machine 4 := unpackMachine4 877893357
noncomputable def c2509tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf10c0f40c3100330003100cc4fc0c00c30f00c000c0000c03030f30c
noncomputable def c2509tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc333cccc3c3efc308303e3c0cc3302fcc083c020c00bf002ff00830c2
noncomputable def c2509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15421) c2509tl c2509tr
noncomputable def c2509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c2509t⟩
theorem c2509tl_closed : every (GhostNGram.checkLocal c2509M c2509S 2) c2509tl.values = true := by
  decide +kernel
theorem c2509tr_closed : every (GhostNGram.checkLocal c2509M c2509S 2) c2509tr.values = true := by
  decide +kernel
theorem c2509t_closed : every (GhostNGram.checkLocal c2509M c2509S 2) c2509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15421) c2509tl c2509tr (by decide +kernel) c2509tl_closed c2509tr_closed
noncomputable def c2509 : VerifiedNonhalting4 := ⟨c2509M,
  GhostNGram.check_neverHalts c2509M c2509S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2509t_closed)⟩
noncomputable def c2510M : Machine 4 := unpackMachine4 877765377
noncomputable def c2510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccc3ef0f8c3303c7c0200c0c0cf03003e
noncomputable def c2510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2510t⟩
theorem c2510t_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510t.values = true := by
  decide +kernel
noncomputable def c2510 : VerifiedNonhalting4 := ⟨c2510M,
  GhostNGram.check_neverHalts c2510M c2510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2510t_closed)⟩
noncomputable def c2511M : Machine 4 := unpackMachine4 8557765397
noncomputable def c2511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fc3330f8033003c0f13008c0c00c000cf033c02
noncomputable def c2511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2511t⟩
theorem c2511t_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511t.values = true := by
  decide +kernel
noncomputable def c2511 : VerifiedNonhalting4 := ⟨c2511M,
  GhostNGram.check_neverHalts c2511M c2511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2511t_closed)⟩
noncomputable def c2512M : Machine 4 := unpackMachine4 11117765397
noncomputable def c2512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff0cfc3e30cc00f00f8002f00bc0c00c0c0c03c4c3e
noncomputable def c2512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2512t⟩
theorem c2512t_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512t.values = true := by
  decide +kernel
noncomputable def c2512 : VerifiedNonhalting4 := ⟨c2512M,
  GhostNGram.check_neverHalts c2512M c2512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2512t_closed)⟩
noncomputable def c2513M : Machine 4 := unpackMachine4 21357765397
noncomputable def c2513tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3030c3c30c0c00c00f00033c0c
noncomputable def c2513tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0bc023c083f13333ccc03c4c02
noncomputable def c2513tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c2513tll c2513tlr
noncomputable def c2513trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfe00ccf3ef308c3ef0fbf3e
noncomputable def c2513trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ffccfcf300ffc3f
noncomputable def c2513tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c2513trl c2513trr
noncomputable def c2513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2513tl c2513tr
noncomputable def c2513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2513t⟩
theorem c2513tll_closed : every (GhostNGram.checkLocal c2513M c2513S 1) c2513tll.values = true := by
  decide +kernel
theorem c2513tlr_closed : every (GhostNGram.checkLocal c2513M c2513S 1) c2513tlr.values = true := by
  decide +kernel
theorem c2513tl_closed : every (GhostNGram.checkLocal c2513M c2513S 1) c2513tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c2513tll c2513tlr (by decide +kernel) c2513tll_closed c2513tlr_closed
theorem c2513trl_closed : every (GhostNGram.checkLocal c2513M c2513S 1) c2513trl.values = true := by
  decide +kernel
theorem c2513trr_closed : every (GhostNGram.checkLocal c2513M c2513S 1) c2513trr.values = true := by
  decide +kernel
theorem c2513tr_closed : every (GhostNGram.checkLocal c2513M c2513S 1) c2513tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c2513trl c2513trr (by decide +kernel) c2513trl_closed c2513trr_closed
theorem c2513t_closed : every (GhostNGram.checkLocal c2513M c2513S 1) c2513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2513tl c2513tr (by decide +kernel) c2513tl_closed c2513tr_closed
noncomputable def c2513 : VerifiedNonhalting4 := ⟨c2513M,
  GhostNGram.check_neverHalts c2513M c2513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2513t_closed)⟩
noncomputable def c2514M : Machine 4 := unpackMachine4 23917765397
noncomputable def c2514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef0f80c2f00bf02f308f0cfc30c0c00c0330f0300f1
noncomputable def c2514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f00fcc3ff0ffc33fccccfefcf80fef3fbcf3
noncomputable def c2514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2514tl c2514tr
noncomputable def c2514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2514t⟩
theorem c2514tl_closed : every (GhostNGram.checkLocal c2514M c2514S 1) c2514tl.values = true := by
  decide +kernel
theorem c2514tr_closed : every (GhostNGram.checkLocal c2514M c2514S 1) c2514tr.values = true := by
  decide +kernel
theorem c2514t_closed : every (GhostNGram.checkLocal c2514M c2514S 1) c2514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2514tl c2514tr (by decide +kernel) c2514tl_closed c2514tr_closed
noncomputable def c2514 : VerifiedNonhalting4 := ⟨c2514M,
  GhostNGram.check_neverHalts c2514M c2514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2514t_closed)⟩
noncomputable def c2515M : Machine 4 := unpackMachine4 877829437
noncomputable def c2515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc3333ccf3ef0f833efcfbc023337ccdf0f0030f0c0c3c03c4c3e
noncomputable def c2515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2515t⟩
theorem c2515t_closed : every (GhostNGram.checkLocal c2515M c2515S 1) c2515t.values = true := by
  decide +kernel
noncomputable def c2515 : VerifiedNonhalting4 := ⟨c2515M,
  GhostNGram.check_neverHalts c2515M c2515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2515t_closed)⟩
noncomputable def c2516M : Machine 4 := unpackMachine4 877893437
noncomputable def c2516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f008c3e33f7ffc03c7cfd0ff0cfcf3f0c3c00c3c30f0f0ffc
noncomputable def c2516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2516t⟩
theorem c2516t_closed : every (GhostNGram.checkLocal c2516M c2516S 1) c2516t.values = true := by
  decide +kernel
noncomputable def c2516 : VerifiedNonhalting4 := ⟨c2516M,
  GhostNGram.check_neverHalts c2516M c2516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2516t_closed)⟩
noncomputable def c2517M : Machine 4 := unpackMachine4 8557765537
noncomputable def c2517tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f3f3c03f3c3c00c03f030f0f3c
noncomputable def c2517tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30bc02fc080f10ff0ffcfff03f1
noncomputable def c2517tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2517tll c2517tlr
noncomputable def c2517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33fff3fccfcf3f03fffef3f8ffefcf8c3ef0f8f3e33fbc33
noncomputable def c2517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c2517tl c2517tr
noncomputable def c2517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2517t⟩
theorem c2517tll_closed : every (GhostNGram.checkLocal c2517M c2517S 1) c2517tll.values = true := by
  decide +kernel
theorem c2517tlr_closed : every (GhostNGram.checkLocal c2517M c2517S 1) c2517tlr.values = true := by
  decide +kernel
theorem c2517tl_closed : every (GhostNGram.checkLocal c2517M c2517S 1) c2517tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2517tll c2517tlr (by decide +kernel) c2517tll_closed c2517tlr_closed
theorem c2517tr_closed : every (GhostNGram.checkLocal c2517M c2517S 1) c2517tr.values = true := by
  decide +kernel
theorem c2517t_closed : every (GhostNGram.checkLocal c2517M c2517S 1) c2517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c2517tl c2517tr (by decide +kernel) c2517tl_closed c2517tr_closed
noncomputable def c2517 : VerifiedNonhalting4 := ⟨c2517M,
  GhostNGram.check_neverHalts c2517M c2517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2517t_closed)⟩
noncomputable def c2518M : Machine 4 := unpackMachine4 11117765537
noncomputable def c2518tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f1f00bffc0ff0ffc03c40fc33f0c3c00c03f0f0f3cfc
noncomputable def c2518tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fff3f0cfcf3f03fcfe3ffbf3ef0f8f3e33fbffe
noncomputable def c2518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2518tl c2518tr
noncomputable def c2518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2518t⟩
theorem c2518tl_closed : every (GhostNGram.checkLocal c2518M c2518S 1) c2518tl.values = true := by
  decide +kernel
theorem c2518tr_closed : every (GhostNGram.checkLocal c2518M c2518S 1) c2518tr.values = true := by
  decide +kernel
theorem c2518t_closed : every (GhostNGram.checkLocal c2518M c2518S 1) c2518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2518tl c2518tr (by decide +kernel) c2518tl_closed c2518tr_closed
noncomputable def c2518 : VerifiedNonhalting4 := ⟨c2518M,
  GhostNGram.check_neverHalts c2518M c2518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2518t_closed)⟩
noncomputable def c2519M : Machine 4 := unpackMachine4 12397765537
noncomputable def c2519tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f0f3cfcf00fc00f0c3c00c00f00fc3c3c
noncomputable def c2519tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30bc023c0bf0203c43f10ff0ffcfff0c02
noncomputable def c2519tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2519tll c2519tlr
noncomputable def c2519trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccffefff8033fcf8cfe30fbc3e3cfbcfe
noncomputable def c2519trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33cc0ff3cfff3003fc0f
noncomputable def c2519tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c2519trl c2519trr
noncomputable def c2519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c2519tl c2519tr
noncomputable def c2519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2519t⟩
theorem c2519tll_closed : every (GhostNGram.checkLocal c2519M c2519S 1) c2519tll.values = true := by
  decide +kernel
theorem c2519tlr_closed : every (GhostNGram.checkLocal c2519M c2519S 1) c2519tlr.values = true := by
  decide +kernel
theorem c2519tl_closed : every (GhostNGram.checkLocal c2519M c2519S 1) c2519tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2519tll c2519tlr (by decide +kernel) c2519tll_closed c2519tlr_closed
theorem c2519trl_closed : every (GhostNGram.checkLocal c2519M c2519S 1) c2519trl.values = true := by
  decide +kernel
theorem c2519trr_closed : every (GhostNGram.checkLocal c2519M c2519S 1) c2519trr.values = true := by
  decide +kernel
theorem c2519tr_closed : every (GhostNGram.checkLocal c2519M c2519S 1) c2519tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c2519trl c2519trr (by decide +kernel) c2519trl_closed c2519trr_closed
theorem c2519t_closed : every (GhostNGram.checkLocal c2519M c2519S 1) c2519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c2519tl c2519tr (by decide +kernel) c2519tl_closed c2519tr_closed
noncomputable def c2519 : VerifiedNonhalting4 := ⟨c2519M,
  GhostNGram.check_neverHalts c2519M c2519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2519t_closed)⟩
noncomputable def c2520M : Machine 4 := unpackMachine4 14957765537
noncomputable def c2520tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcff00ffc00ff033fc3cff030fc3c3f0f03c000c00ff0fc0f3f0fc
noncomputable def c2520tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cffcffff0fff8f0333c3fff0020c0f800f13fff3fffc03fc433fe
noncomputable def c2520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c2520tl c2520tr
noncomputable def c2520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2520t⟩
theorem c2520tl_closed : every (GhostNGram.checkLocal c2520M c2520S 2) c2520tl.values = true := by
  decide +kernel
theorem c2520tr_closed : every (GhostNGram.checkLocal c2520M c2520S 2) c2520tr.values = true := by
  decide +kernel
theorem c2520t_closed : every (GhostNGram.checkLocal c2520M c2520S 2) c2520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c2520tl c2520tr (by decide +kernel) c2520tl_closed c2520tr_closed
noncomputable def c2520 : VerifiedNonhalting4 := ⟨c2520M,
  GhostNGram.check_neverHalts c2520M c2520S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2520t_closed)⟩
noncomputable def c2521M : Machine 4 := unpackMachine4 17517765537
noncomputable def c2521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c7cfc0ff0ffcf0f00fc00c03f030f0cfc
noncomputable def c2521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffffef0cfc3f33fbcfef008c3ef0f8ffe
noncomputable def c2521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2521tl c2521tr
noncomputable def c2521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2521t⟩
theorem c2521tl_closed : every (GhostNGram.checkLocal c2521M c2521S 1) c2521tl.values = true := by
  decide +kernel
theorem c2521tr_closed : every (GhostNGram.checkLocal c2521M c2521S 1) c2521tr.values = true := by
  decide +kernel
theorem c2521t_closed : every (GhostNGram.checkLocal c2521M c2521S 1) c2521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2521tl c2521tr (by decide +kernel) c2521tl_closed c2521tr_closed
noncomputable def c2521 : VerifiedNonhalting4 := ⟨c2521M,
  GhostNGram.check_neverHalts c2521M c2521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2521t_closed)⟩
noncomputable def c2522M : Machine 4 := unpackMachine4 18797765537
noncomputable def c2522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcf0f00fc00c03f030f0cfc
noncomputable def c2522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0cfc3ff3fccfe0fc7c0230f8ffe
noncomputable def c2522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2522tl c2522tr
noncomputable def c2522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2522t⟩
theorem c2522tl_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522tl.values = true := by
  decide +kernel
theorem c2522tr_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522tr.values = true := by
  decide +kernel
theorem c2522t_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2522tl c2522tr (by decide +kernel) c2522tl_closed c2522tr_closed
noncomputable def c2522 : VerifiedNonhalting4 := ⟨c2522M,
  GhostNGram.check_neverHalts c2522M c2522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2522t_closed)⟩
noncomputable def c2523M : Machine 4 := unpackMachine4 21357765537
noncomputable def c2523tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcf0f00fc00c03f030f0cfc
noncomputable def c2523tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0cfc3ff3fccfe0fc7c0230f8ffe
noncomputable def c2523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2523tl c2523tr
noncomputable def c2523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2523t⟩
theorem c2523tl_closed : every (GhostNGram.checkLocal c2523M c2523S 1) c2523tl.values = true := by
  decide +kernel
theorem c2523tr_closed : every (GhostNGram.checkLocal c2523M c2523S 1) c2523tr.values = true := by
  decide +kernel
theorem c2523t_closed : every (GhostNGram.checkLocal c2523M c2523S 1) c2523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2523tl c2523tr (by decide +kernel) c2523tl_closed c2523tr_closed
noncomputable def c2523 : VerifiedNonhalting4 := ⟨c2523M,
  GhostNGram.check_neverHalts c2523M c2523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2523t_closed)⟩
noncomputable def c2524M : Machine 4 := unpackMachine4 23917765537
noncomputable def c2524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c7cfc0ff0ffcf0f00fc00c03f030f0cfc
noncomputable def c2524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc33f0ffcfff3f8ffef008c3e33fbffe
noncomputable def c2524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2524tl c2524tr
noncomputable def c2524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2524t⟩
theorem c2524tl_closed : every (GhostNGram.checkLocal c2524M c2524S 1) c2524tl.values = true := by
  decide +kernel
theorem c2524tr_closed : every (GhostNGram.checkLocal c2524M c2524S 1) c2524tr.values = true := by
  decide +kernel
theorem c2524t_closed : every (GhostNGram.checkLocal c2524M c2524S 1) c2524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2524tl c2524tr (by decide +kernel) c2524tl_closed c2524tr_closed
noncomputable def c2524 : VerifiedNonhalting4 := ⟨c2524M,
  GhostNGram.check_neverHalts c2524M c2524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2524t_closed)⟩
noncomputable def c2525M : Machine 4 := unpackMachine4 25197765537
noncomputable def c2525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f10ff0ffcfff00fc33f0c3c00c03f0f0f3cfc
noncomputable def c2525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff0cc3f330f8cfe3ffbc3f
noncomputable def c2525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2525tl c2525tr
noncomputable def c2525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2525t⟩
theorem c2525tl_closed : every (GhostNGram.checkLocal c2525M c2525S 1) c2525tl.values = true := by
  decide +kernel
theorem c2525tr_closed : every (GhostNGram.checkLocal c2525M c2525S 1) c2525tr.values = true := by
  decide +kernel
theorem c2525t_closed : every (GhostNGram.checkLocal c2525M c2525S 1) c2525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2525tl c2525tr (by decide +kernel) c2525tl_closed c2525tr_closed
noncomputable def c2525 : VerifiedNonhalting4 := ⟨c2525M,
  GhostNGram.check_neverHalts c2525M c2525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2525t_closed)⟩
noncomputable def c2526M : Machine 4 := unpackMachine4 877813557
noncomputable def c2526tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3337f3c03c40cdf0f033c00c033030f0f3c
noncomputable def c2526tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cff3ef0cff3330fbc3ef00bf02f308f3e
noncomputable def c2526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2526tl c2526tr
noncomputable def c2526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2526t⟩
theorem c2526tl_closed : every (GhostNGram.checkLocal c2526M c2526S 1) c2526tl.values = true := by
  decide +kernel
theorem c2526tr_closed : every (GhostNGram.checkLocal c2526M c2526S 1) c2526tr.values = true := by
  decide +kernel
theorem c2526t_closed : every (GhostNGram.checkLocal c2526M c2526S 1) c2526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2526tl c2526tr (by decide +kernel) c2526tl_closed c2526tr_closed
noncomputable def c2526 : VerifiedNonhalting4 := ⟨c2526M,
  GhostNGram.check_neverHalts c2526M c2526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2526t_closed)⟩
noncomputable def c2527M : Machine 4 := unpackMachine4 877821557
noncomputable def c2527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3430d3c34c0d03c400df0340313cf3f3cf0f003000f0c3c0cf0331
noncomputable def c2527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cff333cf8c3ef0fbf3e3308f02fc08c023337ccdf00bcc2
noncomputable def c2527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2527tl c2527tr
noncomputable def c2527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2527t⟩
theorem c2527tl_closed : every (GhostNGram.checkLocal c2527M c2527S 1) c2527tl.values = true := by
  decide +kernel
theorem c2527tr_closed : every (GhostNGram.checkLocal c2527M c2527S 1) c2527tr.values = true := by
  decide +kernel
theorem c2527t_closed : every (GhostNGram.checkLocal c2527M c2527S 1) c2527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2527tl c2527tr (by decide +kernel) c2527tl_closed c2527tr_closed
noncomputable def c2527 : VerifiedNonhalting4 := ⟨c2527M,
  GhostNGram.check_neverHalts c2527M c2527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2527t_closed)⟩
noncomputable def c2528M : Machine 4 := unpackMachine4 877829557
noncomputable def c2528tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c020c080cd3337ccd3cf3f3c00c0c3cf0f00f1
noncomputable def c2528tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cfc33fccccf30cf8f3ef308c3ef0fbf3e
noncomputable def c2528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c2528tl c2528tr
noncomputable def c2528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2528t⟩
theorem c2528tl_closed : every (GhostNGram.checkLocal c2528M c2528S 1) c2528tl.values = true := by
  decide +kernel
theorem c2528tr_closed : every (GhostNGram.checkLocal c2528M c2528S 1) c2528tr.values = true := by
  decide +kernel
theorem c2528t_closed : every (GhostNGram.checkLocal c2528M c2528S 1) c2528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c2528tl c2528tr (by decide +kernel) c2528tl_closed c2528tr_closed
noncomputable def c2528 : VerifiedNonhalting4 := ⟨c2528M,
  GhostNGram.check_neverHalts c2528M c2528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2528t_closed)⟩
noncomputable def c2529M : Machine 4 := unpackMachine4 2157765577
noncomputable def c2529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc33303ccfef0f80fef3fbc0233c7cf1f0f0030c0c0c3c03c4c3e
noncomputable def c2529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2529t⟩
theorem c2529t_closed : every (GhostNGram.checkLocal c2529M c2529S 1) c2529t.values = true := by
  decide +kernel
noncomputable def c2529 : VerifiedNonhalting4 := ⟨c2529M,
  GhostNGram.check_neverHalts c2529M c2529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2529t_closed)⟩
noncomputable def c2530M : Machine 4 := unpackMachine4 3437765577
noncomputable def c2530tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf1fccf3c031cccf3c33c0ccf0f33c00cf0f03cfc0f0c03c000c00330f00f0c33c
noncomputable def c2530tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf308fcc203308f0c2fc3083cc20c30b3002fc008ccf1f03c40cf1f33c730c2
noncomputable def c2530tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c2530tll c2530tlr
noncomputable def c2530trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf33f83cfe033f8f0fefc3f8ccfe0c3fb333efccfbf03e0c0fb303e0ccfb30fe
noncomputable def c2530trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc3ff30f0cc3cf00ffc03f330f3f3ccf0f3fc3ccf0333f3fbfcfefc0cffcf3
noncomputable def c2530tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212222) c2530trl c2530trr
noncomputable def c2530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261314) c2530tl c2530tr
noncomputable def c2530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c2530t⟩
theorem c2530tll_closed : every (GhostNGram.checkLocal c2530M c2530S 2) c2530tll.values = true := by
  decide +kernel
theorem c2530tlr_closed : every (GhostNGram.checkLocal c2530M c2530S 2) c2530tlr.values = true := by
  decide +kernel
theorem c2530tl_closed : every (GhostNGram.checkLocal c2530M c2530S 2) c2530tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c2530tll c2530tlr (by decide +kernel) c2530tll_closed c2530tlr_closed
theorem c2530trl_closed : every (GhostNGram.checkLocal c2530M c2530S 2) c2530trl.values = true := by
  decide +kernel
theorem c2530trr_closed : every (GhostNGram.checkLocal c2530M c2530S 2) c2530trr.values = true := by
  decide +kernel
theorem c2530tr_closed : every (GhostNGram.checkLocal c2530M c2530S 2) c2530tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212222) c2530trl c2530trr (by decide +kernel) c2530trl_closed c2530trr_closed
theorem c2530t_closed : every (GhostNGram.checkLocal c2530M c2530S 2) c2530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261314) c2530tl c2530tr (by decide +kernel) c2530tl_closed c2530tr_closed
noncomputable def c2530 : VerifiedNonhalting4 := ⟨c2530M,
  GhostNGram.check_neverHalts c2530M c2530S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2530t_closed)⟩
noncomputable def c2531M : Machine 4 := unpackMachine4 5997765577
noncomputable def c2531tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf1fccf000f1cccf3c33c0ccf0f33c00cf0f03cfc0f0c03c000c00330f00f0c33c
noncomputable def c2531tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0f8333e0c0f8fcc2ff30b303e0f30bf0c20330b30c2fc00830c23c30b3cc2
noncomputable def c2531tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c2531tll c2531tlr
noncomputable def c2531trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf00ccf0333f3f83cfecf3fbfcfe333fbf0fe033fb30fefccf830fe3c3fbccfe
noncomputable def c2531trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc3ff30f0cc3cf00ffc03f330f3f3ccccf3f33ccf0f3303cfc0f3fc3cffcf3
noncomputable def c2531tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c2531trl c2531trr
noncomputable def c2531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209726) c2531tl c2531tr
noncomputable def c2531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c2531t⟩
theorem c2531tll_closed : every (GhostNGram.checkLocal c2531M c2531S 2) c2531tll.values = true := by
  decide +kernel
theorem c2531tlr_closed : every (GhostNGram.checkLocal c2531M c2531S 2) c2531tlr.values = true := by
  decide +kernel
theorem c2531tl_closed : every (GhostNGram.checkLocal c2531M c2531S 2) c2531tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c2531tll c2531tlr (by decide +kernel) c2531tll_closed c2531tlr_closed
theorem c2531trl_closed : every (GhostNGram.checkLocal c2531M c2531S 2) c2531trl.values = true := by
  decide +kernel
theorem c2531trr_closed : every (GhostNGram.checkLocal c2531M c2531S 2) c2531trr.values = true := by
  decide +kernel
theorem c2531tr_closed : every (GhostNGram.checkLocal c2531M c2531S 2) c2531tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c2531trl c2531trr (by decide +kernel) c2531trl_closed c2531trr_closed
theorem c2531t_closed : every (GhostNGram.checkLocal c2531M c2531S 2) c2531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209726) c2531tl c2531tr (by decide +kernel) c2531tl_closed c2531tr_closed
noncomputable def c2531 : VerifiedNonhalting4 := ⟨c2531M,
  GhostNGram.check_neverHalts c2531M c2531S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2531t_closed)⟩
noncomputable def c2532M : Machine 4 := unpackMachine4 8557765577
noncomputable def c2532tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc230fbf0203c7c02030bc3c3cf003c00c033030f3f3c
noncomputable def c2532tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0ff3ccc0ff03fcfef0cc0fe3cfbf3e33fbf33
noncomputable def c2532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2532tl c2532tr
noncomputable def c2532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2532t⟩
theorem c2532tl_closed : every (GhostNGram.checkLocal c2532M c2532S 1) c2532tl.values = true := by
  decide +kernel
theorem c2532tr_closed : every (GhostNGram.checkLocal c2532M c2532S 1) c2532tr.values = true := by
  decide +kernel
theorem c2532t_closed : every (GhostNGram.checkLocal c2532M c2532S 1) c2532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2532tl c2532tr (by decide +kernel) c2532tl_closed c2532tr_closed
noncomputable def c2532 : VerifiedNonhalting4 := ⟨c2532M,
  GhostNGram.check_neverHalts c2532M c2532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2532t_closed)⟩
noncomputable def c2533M : Machine 4 := unpackMachine4 11117765577
noncomputable def c2533t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff0ccc0ff3f80fe33f8c3330fbc0200fbc3c00c0c3c03c7c3e
noncomputable def c2533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2533t⟩
theorem c2533t_closed : every (GhostNGram.checkLocal c2533M c2533S 1) c2533t.values = true := by
  decide +kernel
noncomputable def c2533 : VerifiedNonhalting4 := ⟨c2533M,
  GhostNGram.check_neverHalts c2533M c2533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2533t_closed)⟩
noncomputable def c2534M : Machine 4 := unpackMachine4 12397765577
noncomputable def c2534tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3e030bcc23c08c02f00bf02fcf3c3c3cf003c00c033030f00f1
noncomputable def c2534tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f303fcf3003fc0ff0cfcfe00cc0fe3cfbf3e33fbf33
noncomputable def c2534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2534tl c2534tr
noncomputable def c2534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2534t⟩
theorem c2534tl_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534tl.values = true := by
  decide +kernel
theorem c2534tr_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534tr.values = true := by
  decide +kernel
theorem c2534t_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2534tl c2534tr (by decide +kernel) c2534tl_closed c2534tr_closed
noncomputable def c2534 : VerifiedNonhalting4 := ⟨c2534M,
  GhostNGram.check_neverHalts c2534M c2534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2534t_closed)⟩
noncomputable def c2535M : Machine 4 := unpackMachine4 16237765577
noncomputable def c2535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffcfe03f8cfef0cc0f1f00bc3c00c0c3cf0c4c3e
noncomputable def c2535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2535t⟩
theorem c2535t_closed : every (GhostNGram.checkLocal c2535M c2535S 1) c2535t.values = true := by
  decide +kernel
noncomputable def c2535 : VerifiedNonhalting4 := ⟨c2535M,
  GhostNGram.check_neverHalts c2535M c2535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2535t_closed)⟩
noncomputable def c2536M : Machine 4 := unpackMachine4 17517765577
noncomputable def c2536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f33fbcfef0cfc0230fbc3c00c0c3c03c40fe
noncomputable def c2536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2536t⟩
theorem c2536t_closed : every (GhostNGram.checkLocal c2536M c2536S 1) c2536t.values = true := by
  decide +kernel
noncomputable def c2536 : VerifiedNonhalting4 := ⟨c2536M,
  GhostNGram.check_neverHalts c2536M c2536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2536t_closed)⟩
noncomputable def c2537M : Machine 4 := unpackMachine4 18797765577
noncomputable def c2537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f33fbcfef0cfc0230fbc3c00c0c3c03c40fe
noncomputable def c2537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2537t⟩
theorem c2537t_closed : every (GhostNGram.checkLocal c2537M c2537S 1) c2537t.values = true := by
  decide +kernel
noncomputable def c2537 : VerifiedNonhalting4 := ⟨c2537M,
  GhostNGram.check_neverHalts c2537M c2537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2537t_closed)⟩
noncomputable def c2538M : Machine 4 := unpackMachine4 21357765577
noncomputable def c2538tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff00fc33f3cfcf0f0f3c00c033030f3f3c
noncomputable def c2538tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e0f0bfc230fbf02fff00f1f00bcc2
noncomputable def c2538tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2538tll c2538tlr
noncomputable def c2538trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333ffbffef0cfcfefcf80fe33f83fe
noncomputable def c2538trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcf3fffccc3ff0fff3f
noncomputable def c2538tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2538trl c2538trr
noncomputable def c2538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2538tl c2538tr
noncomputable def c2538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2538t⟩
theorem c2538tll_closed : every (GhostNGram.checkLocal c2538M c2538S 1) c2538tll.values = true := by
  decide +kernel
theorem c2538tlr_closed : every (GhostNGram.checkLocal c2538M c2538S 1) c2538tlr.values = true := by
  decide +kernel
theorem c2538tl_closed : every (GhostNGram.checkLocal c2538M c2538S 1) c2538tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2538tll c2538tlr (by decide +kernel) c2538tll_closed c2538tlr_closed
theorem c2538trl_closed : every (GhostNGram.checkLocal c2538M c2538S 1) c2538trl.values = true := by
  decide +kernel
theorem c2538trr_closed : every (GhostNGram.checkLocal c2538M c2538S 1) c2538trr.values = true := by
  decide +kernel
theorem c2538tr_closed : every (GhostNGram.checkLocal c2538M c2538S 1) c2538tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2538trl c2538trr (by decide +kernel) c2538trl_closed c2538trr_closed
theorem c2538t_closed : every (GhostNGram.checkLocal c2538M c2538S 1) c2538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2538tl c2538tr (by decide +kernel) c2538tl_closed c2538tr_closed
noncomputable def c2538 : VerifiedNonhalting4 := ⟨c2538M,
  GhostNGram.check_neverHalts c2538M c2538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2538t_closed)⟩
noncomputable def c2539M : Machine 4 := unpackMachine4 23917765577
noncomputable def c2539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f33fbcfef0cfc0230fbc3c00c0c3c03c40fe
noncomputable def c2539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2539t⟩
theorem c2539t_closed : every (GhostNGram.checkLocal c2539M c2539S 1) c2539t.values = true := by
  decide +kernel
noncomputable def c2539 : VerifiedNonhalting4 := ⟨c2539M,
  GhostNGram.check_neverHalts c2539M c2539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2539t_closed)⟩
noncomputable def c2540M : Machine 4 := unpackMachine4 25197765577
noncomputable def c2540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff80fe33fbcfe03c7c0200c0c3cf0f0c3e
noncomputable def c2540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0fccc3ff0fccff
noncomputable def c2540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2540tl c2540tr
noncomputable def c2540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2540t⟩
theorem c2540tl_closed : every (GhostNGram.checkLocal c2540M c2540S 1) c2540tl.values = true := by
  decide +kernel
theorem c2540tr_closed : every (GhostNGram.checkLocal c2540M c2540S 1) c2540tr.values = true := by
  decide +kernel
theorem c2540t_closed : every (GhostNGram.checkLocal c2540M c2540S 1) c2540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2540tl c2540tr (by decide +kernel) c2540tl_closed c2540tr_closed
noncomputable def c2540 : VerifiedNonhalting4 := ⟨c2540M,
  GhostNGram.check_neverHalts c2540M c2540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2540t_closed)⟩
noncomputable def c2541M : Machine 4 := unpackMachine4 8557765597
noncomputable def c2541tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f02f30bf3c03c7c02f0f033c00c033030f0f3c
noncomputable def c2541tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fcf3033cccff0cff33f0f8f3efcf80f3
noncomputable def c2541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2541tl c2541tr
noncomputable def c2541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2541t⟩
theorem c2541tl_closed : every (GhostNGram.checkLocal c2541M c2541S 1) c2541tl.values = true := by
  decide +kernel
theorem c2541tr_closed : every (GhostNGram.checkLocal c2541M c2541S 1) c2541tr.values = true := by
  decide +kernel
theorem c2541t_closed : every (GhostNGram.checkLocal c2541M c2541S 1) c2541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2541tl c2541tr (by decide +kernel) c2541tl_closed c2541tr_closed
noncomputable def c2541 : VerifiedNonhalting4 := ⟨c2541M,
  GhostNGram.check_neverHalts c2541M c2541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2541t_closed)⟩
noncomputable def c2542M : Machine 4 := unpackMachine4 11117765597
noncomputable def c2542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc230fbc020c0bf023cf3f3c00c0c3cf0f00f1
noncomputable def c2542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fcf3033cccff0cff330cf8f3efcf8cf3
noncomputable def c2542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2542tl c2542tr
noncomputable def c2542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2542t⟩
theorem c2542tl_closed : every (GhostNGram.checkLocal c2542M c2542S 1) c2542tl.values = true := by
  decide +kernel
theorem c2542tr_closed : every (GhostNGram.checkLocal c2542M c2542S 1) c2542tr.values = true := by
  decide +kernel
theorem c2542t_closed : every (GhostNGram.checkLocal c2542M c2542S 1) c2542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2542tl c2542tr (by decide +kernel) c2542tl_closed c2542tr_closed
noncomputable def c2542 : VerifiedNonhalting4 := ⟨c2542M,
  GhostNGram.check_neverHalts c2542M c2542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2542t_closed)⟩
noncomputable def c2543M : Machine 4 := unpackMachine4 21357765597
noncomputable def c2543tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc7c023ff3ffc03c4cfcf3f0c3c00c03f0f0f03fc
noncomputable def c2543tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff0fcfc3f33f8ffef0cc0ff
noncomputable def c2543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2543tl c2543tr
noncomputable def c2543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2543t⟩
theorem c2543tl_closed : every (GhostNGram.checkLocal c2543M c2543S 1) c2543tl.values = true := by
  decide +kernel
theorem c2543tr_closed : every (GhostNGram.checkLocal c2543M c2543S 1) c2543tr.values = true := by
  decide +kernel
theorem c2543t_closed : every (GhostNGram.checkLocal c2543M c2543S 1) c2543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2543tl c2543tr (by decide +kernel) c2543tl_closed c2543tr_closed
noncomputable def c2543 : VerifiedNonhalting4 := ⟨c2543M,
  GhostNGram.check_neverHalts c2543M c2543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2543t_closed)⟩
noncomputable def c2544M : Machine 4 := unpackMachine4 23917765597
noncomputable def c2544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfbc3e3cfbfc2f3083c230fbc02fcf00f1f0f00300cc0c3c3cf3f02
noncomputable def c2544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcfff03ffc3ffcfccfff3cfc33fcccffef3f83fefffbff3
noncomputable def c2544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2544tl c2544tr
noncomputable def c2544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2544t⟩
theorem c2544tl_closed : every (GhostNGram.checkLocal c2544M c2544S 1) c2544tl.values = true := by
  decide +kernel
theorem c2544tr_closed : every (GhostNGram.checkLocal c2544M c2544S 1) c2544tr.values = true := by
  decide +kernel
theorem c2544t_closed : every (GhostNGram.checkLocal c2544M c2544S 1) c2544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2544tl c2544tr (by decide +kernel) c2544tl_closed c2544tr_closed
noncomputable def c2544 : VerifiedNonhalting4 := ⟨c2544M,
  GhostNGram.check_neverHalts c2544M c2544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2544t_closed)⟩
noncomputable def c2545M : Machine 4 := unpackMachine4 877973237
noncomputable def c2545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fbc33f008c0df034c3e33c7c0c03c400c00c30303033cf1
noncomputable def c2545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2545t⟩
theorem c2545t_closed : every (GhostNGram.checkLocal c2545M c2545S 1) c2545t.values = true := by
  decide +kernel
noncomputable def c2545 : VerifiedNonhalting4 := ⟨c2545M,
  GhostNGram.check_neverHalts c2545M c2545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2545t_closed)⟩
noncomputable def c2546M : Machine 4 := unpackMachine4 877973257
noncomputable def c2546tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3033c0cfcc000cc030330ccc0c3000c3030f0c0f30
noncomputable def c2546tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c733103c70f100c7031cc30f0cfc30331
noncomputable def c2546tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c2546tll c2546tlr
noncomputable def c2546trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf334c0203370cd333730d3c37c0dc034c0d0c37f0d
noncomputable def c2546trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f33f3ccf3efcfbc33f308c3e3c0bf02330bc3e
noncomputable def c2546tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2546trl c2546trr
noncomputable def c2546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c2546tl c2546tr
noncomputable def c2546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2546t⟩
theorem c2546tll_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546tll.values = true := by
  decide +kernel
theorem c2546tlr_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546tlr.values = true := by
  decide +kernel
theorem c2546tl_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c2546tll c2546tlr (by decide +kernel) c2546tll_closed c2546tlr_closed
theorem c2546trl_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546trl.values = true := by
  decide +kernel
theorem c2546trr_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546trr.values = true := by
  decide +kernel
theorem c2546tr_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2546trl c2546trr (by decide +kernel) c2546trl_closed c2546trr_closed
theorem c2546t_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c2546tl c2546tr (by decide +kernel) c2546tl_closed c2546tr_closed
noncomputable def c2546 : VerifiedNonhalting4 := ⟨c2546M,
  GhostNGram.check_neverHalts c2546M c2546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2546t_closed)⟩
noncomputable def c2547M : Machine 4 := unpackMachine4 877973277
noncomputable def c2547tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4c31f0c7c0c00c000c3030031
noncomputable def c2547tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc0230fb0023037c0d0008c02
noncomputable def c2547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c2547tl c2547tr
noncomputable def c2547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2547t⟩
theorem c2547tl_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547tl.values = true := by
  decide +kernel
theorem c2547tr_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547tr.values = true := by
  decide +kernel
theorem c2547t_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c2547tl c2547tr (by decide +kernel) c2547tl_closed c2547tr_closed
noncomputable def c2547 : VerifiedNonhalting4 := ⟨c2547M,
  GhostNGram.check_neverHalts c2547M c2547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2547t_closed)⟩
noncomputable def c2548M : Machine 4 := unpackMachine4 877973297
noncomputable def c2548tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3033c0cfcc000cc030330ccc0c3000c3030f0c0f30
noncomputable def c2548tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03430d003700d30370f133c7f0ccc30f0c03c7cf1
noncomputable def c2548tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c2548tll c2548tlr
noncomputable def c2548trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330bcc2f008f02fc08ccdf3340cd3c37f0dc334c02
noncomputable def c2548trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cfcf3cccff3303cf033f0cff3ef0f8f3e00cc333
noncomputable def c2548tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2548trl c2548trr
noncomputable def c2548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c2548tl c2548tr
noncomputable def c2548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2548t⟩
theorem c2548tll_closed : every (GhostNGram.checkLocal c2548M c2548S 1) c2548tll.values = true := by
  decide +kernel
theorem c2548tlr_closed : every (GhostNGram.checkLocal c2548M c2548S 1) c2548tlr.values = true := by
  decide +kernel
theorem c2548tl_closed : every (GhostNGram.checkLocal c2548M c2548S 1) c2548tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c2548tll c2548tlr (by decide +kernel) c2548tll_closed c2548tlr_closed
theorem c2548trl_closed : every (GhostNGram.checkLocal c2548M c2548S 1) c2548trl.values = true := by
  decide +kernel
theorem c2548trr_closed : every (GhostNGram.checkLocal c2548M c2548S 1) c2548trr.values = true := by
  decide +kernel
theorem c2548tr_closed : every (GhostNGram.checkLocal c2548M c2548S 1) c2548tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2548trl c2548trr (by decide +kernel) c2548trl_closed c2548trr_closed
theorem c2548t_closed : every (GhostNGram.checkLocal c2548M c2548S 1) c2548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c2548tl c2548tr (by decide +kernel) c2548tl_closed c2548tr_closed
noncomputable def c2548 : VerifiedNonhalting4 := ⟨c2548M,
  GhostNGram.check_neverHalts c2548M c2548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2548t_closed)⟩
noncomputable def c2549M : Machine 4 := unpackMachine4 877973337
noncomputable def c2549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfc0df008c3ef0300f100c000c3030c0d
noncomputable def c2549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2549t⟩
theorem c2549t_closed : every (GhostNGram.checkLocal c2549M c2549S 1) c2549t.values = true := by
  decide +kernel
noncomputable def c2549 : VerifiedNonhalting4 := ⟨c2549M,
  GhostNGram.check_neverHalts c2549M c2549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2549t_closed)⟩
noncomputable def c2550M : Machine 4 := unpackMachine4 877973357
noncomputable def c2550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef0ccc023037c0df00803103c4c0c00c000cf03000d
noncomputable def c2550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2550t⟩
theorem c2550t_closed : every (GhostNGram.checkLocal c2550M c2550S 1) c2550t.values = true := by
  decide +kernel
noncomputable def c2550 : VerifiedNonhalting4 := ⟨c2550M,
  GhostNGram.check_neverHalts c2550M c2550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2550t_closed)⟩
noncomputable def c2551M : Machine 4 := unpackMachine4 877973377
noncomputable def c2551tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30340f10037c0c00c000c3030031
noncomputable def c2551tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc3e30cc03e0008c02f008c3e
noncomputable def c2551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2551tl c2551tr
noncomputable def c2551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2551t⟩
theorem c2551tl_closed : every (GhostNGram.checkLocal c2551M c2551S 1) c2551tl.values = true := by
  decide +kernel
theorem c2551tr_closed : every (GhostNGram.checkLocal c2551M c2551S 1) c2551tr.values = true := by
  decide +kernel
theorem c2551t_closed : every (GhostNGram.checkLocal c2551M c2551S 1) c2551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2551tl c2551tr (by decide +kernel) c2551tl_closed c2551tr_closed
noncomputable def c2551 : VerifiedNonhalting4 := ⟨c2551M,
  GhostNGram.check_neverHalts c2551M c2551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2551t_closed)⟩
noncomputable def c2552M : Machine 4 := unpackMachine4 877973457
noncomputable def c2552t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc333037c0df008c31f0c4c3c00c003cf0f00f1
noncomputable def c2552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2552t⟩
theorem c2552t_closed : every (GhostNGram.checkLocal c2552M c2552S 1) c2552t.values = true := by
  decide +kernel
noncomputable def c2552 : VerifiedNonhalting4 := ⟨c2552M,
  GhostNGram.check_neverHalts c2552M c2552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2552t_closed)⟩
noncomputable def c2553M : Machine 4 := unpackMachine4 877973477
noncomputable def c2553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc33f034c02f0080f10034c3c00c003cf0f0c0d
noncomputable def c2553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2553t⟩
theorem c2553t_closed : every (GhostNGram.checkLocal c2553M c2553S 1) c2553t.values = true := by
  decide +kernel
noncomputable def c2553 : VerifiedNonhalting4 := ⟨c2553M,
  GhostNGram.check_neverHalts c2553M c2553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2553t_closed)⟩
noncomputable def c2554M : Machine 4 := unpackMachine4 877973497
noncomputable def c2554t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cfc0df008c3ef0f00f100c003c30f0c0d
noncomputable def c2554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2554t⟩
theorem c2554t_closed : every (GhostNGram.checkLocal c2554M c2554S 1) c2554t.values = true := by
  decide +kernel
noncomputable def c2554 : VerifiedNonhalting4 := ⟨c2554M,
  GhostNGram.check_neverHalts c2554M c2554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2554t_closed)⟩
noncomputable def c2555M : Machine 4 := unpackMachine4 877973557
noncomputable def c2555tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0dfc34c0dfcf00f1f037c3c0cf003c00c033030f0f3c
noncomputable def c2555tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccfcf33cfbf3ef0cfcc230fbc023337ccdfc0bc3e
noncomputable def c2555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2555tl c2555tr
noncomputable def c2555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2555t⟩
theorem c2555tl_closed : every (GhostNGram.checkLocal c2555M c2555S 1) c2555tl.values = true := by
  decide +kernel
theorem c2555tr_closed : every (GhostNGram.checkLocal c2555M c2555S 1) c2555tr.values = true := by
  decide +kernel
theorem c2555t_closed : every (GhostNGram.checkLocal c2555M c2555S 1) c2555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2555tl c2555tr (by decide +kernel) c2555tl_closed c2555tr_closed
noncomputable def c2555 : VerifiedNonhalting4 := ⟨c2555M,
  GhostNGram.check_neverHalts c2555M c2555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2555t_closed)⟩
noncomputable def c2556M : Machine 4 := unpackMachine4 878053237
noncomputable def c2556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc33f0f70f130f7c02f3330cc333300c00c000c03300f1
noncomputable def c2556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2556t⟩
theorem c2556t_closed : every (GhostNGram.checkLocal c2556M c2556S 1) c2556t.values = true := by
  decide +kernel
noncomputable def c2556 : VerifiedNonhalting4 := ⟨c2556M,
  GhostNGram.check_neverHalts c2556M c2556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2556t_closed)⟩
noncomputable def c2557M : Machine 4 := unpackMachine4 878053277
noncomputable def c2557t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3330f8c3300fbc3df00b03ec3c7ccc03c70cc00c00cc3330c3d
noncomputable def c2557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2557t⟩
theorem c2557t_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557t.values = true := by
  decide +kernel
noncomputable def c2557 : VerifiedNonhalting4 := ⟨c2557M,
  GhostNGram.check_neverHalts c2557M c2557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2557t_closed)⟩
noncomputable def c2558M : Machine 4 := unpackMachine4 878053337
noncomputable def c2558tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf130f4cccfc300ccf333c0c0c3000c00c03303030f0c
noncomputable def c2558tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccfcf33cfbf3ef0cfcc230fbc023cf7f3dfc0bc3e
noncomputable def c2558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2558tl c2558tr
noncomputable def c2558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2558t⟩
theorem c2558tl_closed : every (GhostNGram.checkLocal c2558M c2558S 1) c2558tl.values = true := by
  decide +kernel
theorem c2558tr_closed : every (GhostNGram.checkLocal c2558M c2558S 1) c2558tr.values = true := by
  decide +kernel
theorem c2558t_closed : every (GhostNGram.checkLocal c2558M c2558S 1) c2558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2558tl c2558tr (by decide +kernel) c2558tl_closed c2558tr_closed
noncomputable def c2558 : VerifiedNonhalting4 := ⟨c2558M,
  GhostNGram.check_neverHalts c2558M c2558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2558t_closed)⟩
noncomputable def c2559M : Machine 4 := unpackMachine4 878053377
noncomputable def c2559tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0fbf03dfc008303efc33000f1000c030cc3c330f03d
noncomputable def c2559tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f3fc0cc30f33c3cff33e00cf8333e3ccf8f033
noncomputable def c2559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c2559tl c2559tr
noncomputable def c2559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2559t⟩
theorem c2559tl_closed : every (GhostNGram.checkLocal c2559M c2559S 2) c2559tl.values = true := by
  decide +kernel
theorem c2559tr_closed : every (GhostNGram.checkLocal c2559M c2559S 2) c2559tr.values = true := by
  decide +kernel
theorem c2559t_closed : every (GhostNGram.checkLocal c2559M c2559S 2) c2559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c2559tl c2559tr (by decide +kernel) c2559tl_closed c2559tr_closed
noncomputable def c2559 : VerifiedNonhalting4 := ⟨c2559M,
  GhostNGram.check_neverHalts c2559M c2559S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2559t_closed)⟩
noncomputable def c2560M : Machine 4 := unpackMachine4 878053437
noncomputable def c2560tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3c3c00c3c3030f00fc
noncomputable def c2560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc0230f8cfd03c4c3df0f7cfd
noncomputable def c2560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2560tl c2560tr
noncomputable def c2560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2560t⟩
theorem c2560tl_closed : every (GhostNGram.checkLocal c2560M c2560S 1) c2560tl.values = true := by
  decide +kernel
theorem c2560tr_closed : every (GhostNGram.checkLocal c2560M c2560S 1) c2560tr.values = true := by
  decide +kernel
theorem c2560t_closed : every (GhostNGram.checkLocal c2560M c2560S 1) c2560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2560tl c2560tr (by decide +kernel) c2560tl_closed c2560tr_closed
noncomputable def c2560 : VerifiedNonhalting4 := ⟨c2560M,
  GhostNGram.check_neverHalts c2560M c2560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2560t_closed)⟩
noncomputable def c2561M : Machine 4 := unpackMachine4 878053457
noncomputable def c2561t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfc3df008c3ef3f00f100c00fc33f0c3d
noncomputable def c2561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2561t⟩
theorem c2561t_closed : every (GhostNGram.checkLocal c2561M c2561S 1) c2561t.values = true := by
  decide +kernel
noncomputable def c2561 : VerifiedNonhalting4 := ⟨c2561M,
  GhostNGram.check_neverHalts c2561M c2561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2561t_closed)⟩
noncomputable def c2562M : Machine 4 := unpackMachine4 878053477
noncomputable def c2562t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef0cfc3df008c3ef3f00f100c00fc33f0c3d
noncomputable def c2562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2562t⟩
theorem c2562t_closed : every (GhostNGram.checkLocal c2562M c2562S 1) c2562t.values = true := by
  decide +kernel
noncomputable def c2562 : VerifiedNonhalting4 := ⟨c2562M,
  GhostNGram.check_neverHalts c2562M c2562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2562t_closed)⟩
noncomputable def c2563M : Machine 4 := unpackMachine4 2158069217
noncomputable def c2563t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc33303ccfef0f80fef3fbc0230f7c3d33c4030c0c00f1f3c4c3e
noncomputable def c2563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2563t⟩
theorem c2563t_closed : every (GhostNGram.checkLocal c2563M c2563S 1) c2563t.values = true := by
  decide +kernel
noncomputable def c2563 : VerifiedNonhalting4 := ⟨c2563M,
  GhostNGram.check_neverHalts c2563M c2563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2563t_closed)⟩
noncomputable def c2564M : Machine 4 := unpackMachine4 8558245237
noncomputable def c2564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff0fbc0230fbc3333c7c0c03c400c00c30303033cf1
noncomputable def c2564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2564t⟩
theorem c2564t_closed : every (GhostNGram.checkLocal c2564M c2564S 1) c2564t.values = true := by
  decide +kernel
noncomputable def c2564 : VerifiedNonhalting4 := ⟨c2564M,
  GhostNGram.check_neverHalts c2564M c2564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2564t_closed)⟩
noncomputable def c2565M : Machine 4 := unpackMachine4 8558245277
noncomputable def c2565t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303cc3330f8033f0ccc02000b002f0300300030c0c03c7c02
noncomputable def c2565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2565t⟩
theorem c2565t_closed : every (GhostNGram.checkLocal c2565M c2565S 1) c2565t.values = true := by
  decide +kernel
noncomputable def c2565 : VerifiedNonhalting4 := ⟨c2565M,
  GhostNGram.check_neverHalts c2565M c2565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2565t_closed)⟩
noncomputable def c2566M : Machine 4 := unpackMachine4 8558245337
noncomputable def c2566t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cc3ef0ccc0ff0300f100c000c3033c02
noncomputable def c2566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2566t⟩
theorem c2566t_closed : every (GhostNGram.checkLocal c2566M c2566S 1) c2566t.values = true := by
  decide +kernel
noncomputable def c2566 : VerifiedNonhalting4 := ⟨c2566M,
  GhostNGram.check_neverHalts c2566M c2566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2566t_closed)⟩
noncomputable def c2567M : Machine 4 := unpackMachine4 8558245377
noncomputable def c2567tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf008002300bc0c00c000c30300f1
noncomputable def c2567tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303cc3330fbc3e00cfc33
noncomputable def c2567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2567tl c2567tr
noncomputable def c2567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2567t⟩
theorem c2567tl_closed : every (GhostNGram.checkLocal c2567M c2567S 1) c2567tl.values = true := by
  decide +kernel
theorem c2567tr_closed : every (GhostNGram.checkLocal c2567M c2567S 1) c2567tr.values = true := by
  decide +kernel
theorem c2567t_closed : every (GhostNGram.checkLocal c2567M c2567S 1) c2567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2567tl c2567tr (by decide +kernel) c2567tl_closed c2567tr_closed
noncomputable def c2567 : VerifiedNonhalting4 := ⟨c2567M,
  GhostNGram.check_neverHalts c2567M c2567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2567t_closed)⟩
noncomputable def c2568M : Machine 4 := unpackMachine4 8558245397
noncomputable def c2568t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fc3330f8033003c0f13008c0c00c000cf033c02
noncomputable def c2568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2568t⟩
theorem c2568t_closed : every (GhostNGram.checkLocal c2568M c2568S 1) c2568t.values = true := by
  decide +kernel
noncomputable def c2568 : VerifiedNonhalting4 := ⟨c2568M,
  GhostNGram.check_neverHalts c2568M c2568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2568t_closed)⟩
noncomputable def c2569M : Machine 4 := unpackMachine4 8558245457
noncomputable def c2569t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ff008c3ef0ccc31f0c4c3c00c003cf0f00f1
noncomputable def c2569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2569t⟩
theorem c2569t_closed : every (GhostNGram.checkLocal c2569M c2569S 1) c2569t.values = true := by
  decide +kernel
noncomputable def c2569 : VerifiedNonhalting4 := ⟨c2569M,
  GhostNGram.check_neverHalts c2569M c2569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2569t_closed)⟩
noncomputable def c2570M : Machine 4 := unpackMachine4 8558245477
noncomputable def c2570t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f30fbc33003c0f13008c3c00c003cf0f3c02
noncomputable def c2570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2570t⟩
theorem c2570t_closed : every (GhostNGram.checkLocal c2570M c2570S 1) c2570t.values = true := by
  decide +kernel
noncomputable def c2570 : VerifiedNonhalting4 := ⟨c2570M,
  GhostNGram.check_neverHalts c2570M c2570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2570t_closed)⟩
noncomputable def c2571M : Machine 4 := unpackMachine4 8558245497
noncomputable def c2571t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03cc3e30cfc33f0f00f100c003c30f3c02
noncomputable def c2571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2571t⟩
theorem c2571t_closed : every (GhostNGram.checkLocal c2571M c2571S 1) c2571t.values = true := by
  decide +kernel
noncomputable def c2571 : VerifiedNonhalting4 := ⟨c2571M,
  GhostNGram.check_neverHalts c2571M c2571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2571t_closed)⟩
noncomputable def c2572M : Machine 4 := unpackMachine4 8558245537
noncomputable def c2572tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0f0f3cfcf003c00c00f00fc0c3c
noncomputable def c2572tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc20fc7c02fc0bffcf3f03fc3ff00f1
noncomputable def c2572tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c2572tll c2572tlr
noncomputable def c2572trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f3f8ffefffbf3e30fbc3e3cf8cfe
noncomputable def c2572trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fc0ff3cfff3303cf0f
noncomputable def c2572tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c2572trl c2572trr
noncomputable def c2572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c2572tl c2572tr
noncomputable def c2572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2572t⟩
theorem c2572tll_closed : every (GhostNGram.checkLocal c2572M c2572S 1) c2572tll.values = true := by
  decide +kernel
theorem c2572tlr_closed : every (GhostNGram.checkLocal c2572M c2572S 1) c2572tlr.values = true := by
  decide +kernel
theorem c2572tl_closed : every (GhostNGram.checkLocal c2572M c2572S 1) c2572tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c2572tll c2572tlr (by decide +kernel) c2572tll_closed c2572tlr_closed
theorem c2572trl_closed : every (GhostNGram.checkLocal c2572M c2572S 1) c2572trl.values = true := by
  decide +kernel
theorem c2572trr_closed : every (GhostNGram.checkLocal c2572M c2572S 1) c2572trr.values = true := by
  decide +kernel
theorem c2572tr_closed : every (GhostNGram.checkLocal c2572M c2572S 1) c2572tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c2572trl c2572trr (by decide +kernel) c2572trl_closed c2572trr_closed
theorem c2572t_closed : every (GhostNGram.checkLocal c2572M c2572S 1) c2572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c2572tl c2572tr (by decide +kernel) c2572tl_closed c2572tr_closed
noncomputable def c2572 : VerifiedNonhalting4 := ⟨c2572M,
  GhostNGram.check_neverHalts c2572M c2572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2572t_closed)⟩
noncomputable def c2573M : Machine 4 := unpackMachine4 8558245577
noncomputable def c2573tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3e3cfbcc20308cc230f80f1f008c3c00c003cf0f3f02
noncomputable def c2573tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0f303fc0f0c3c333fccfcfe03f8cfef0cfcf3
noncomputable def c2573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2573tl c2573tr
noncomputable def c2573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2573t⟩
theorem c2573tl_closed : every (GhostNGram.checkLocal c2573M c2573S 1) c2573tl.values = true := by
  decide +kernel
theorem c2573tr_closed : every (GhostNGram.checkLocal c2573M c2573S 1) c2573tr.values = true := by
  decide +kernel
theorem c2573t_closed : every (GhostNGram.checkLocal c2573M c2573S 1) c2573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2573tl c2573tr (by decide +kernel) c2573tl_closed c2573tr_closed
noncomputable def c2573 : VerifiedNonhalting4 := ⟨c2573M,
  GhostNGram.check_neverHalts c2573M c2573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2573t_closed)⟩
noncomputable def c2574M : Machine 4 := unpackMachine4 8558245597
noncomputable def c2574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc230fbc02fcf00f1fc0bc3c0cf003c00c033030f0f3c
noncomputable def c2574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33ff0ff03cf0f033c0f3f3cfc333cfbf3efcccc0f
noncomputable def c2574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2574tl c2574tr
noncomputable def c2574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2574t⟩
theorem c2574tl_closed : every (GhostNGram.checkLocal c2574M c2574S 1) c2574tl.values = true := by
  decide +kernel
theorem c2574tr_closed : every (GhostNGram.checkLocal c2574M c2574S 1) c2574tr.values = true := by
  decide +kernel
theorem c2574t_closed : every (GhostNGram.checkLocal c2574M c2574S 1) c2574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2574tl c2574tr (by decide +kernel) c2574tl_closed c2574tr_closed
noncomputable def c2574 : VerifiedNonhalting4 := ⟨c2574M,
  GhostNGram.check_neverHalts c2574M c2574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2574t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part178
