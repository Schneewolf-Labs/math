import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part061
noncomputable def c2524M : Machine 4 := unpackMachine4 15263141207
noncomputable def c2524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf4f3df3c4c3df0f4031f0c4cc00003c00f300cf1
noncomputable def c2524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33f333bcce30cbc32f03bc33
noncomputable def c2524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c2524tl c2524tr
noncomputable def c2524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2524t⟩
theorem c2524tl_closed : every (GhostNGram.checkLocal c2524M c2524S 1) c2524tl.values = true := by
  decide +kernel
theorem c2524tr_closed : every (GhostNGram.checkLocal c2524M c2524S 1) c2524tr.values = true := by
  decide +kernel
theorem c2524t_closed : every (GhostNGram.checkLocal c2524M c2524S 1) c2524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c2524tl c2524tr (by decide +kernel) c2524tl_closed c2524tr_closed
noncomputable def c2524 : VerifiedNonhalting4 := ⟨c2524M,
  GhostNGram.check_neverHalts c2524M c2524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2524t_closed)⟩
noncomputable def c2525M : Machine 4 := unpackMachine4 15263149207
noncomputable def c2525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf7c3d0cf4f3df3000310003c003300c3d
noncomputable def c2525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f333bccef0c8cf2f3cbc33
noncomputable def c2525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2525tl c2525tr
noncomputable def c2525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2525t⟩
theorem c2525tl_closed : every (GhostNGram.checkLocal c2525M c2525S 1) c2525tl.values = true := by
  decide +kernel
theorem c2525tr_closed : every (GhostNGram.checkLocal c2525M c2525S 1) c2525tr.values = true := by
  decide +kernel
theorem c2525t_closed : every (GhostNGram.checkLocal c2525M c2525S 1) c2525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2525tl c2525tr (by decide +kernel) c2525tl_closed c2525tr_closed
noncomputable def c2525 : VerifiedNonhalting4 := ⟨c2525M,
  GhostNGram.check_neverHalts c2525M c2525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2525t_closed)⟩
noncomputable def c2526M : Machine 4 := unpackMachine4 15263157207
noncomputable def c2526tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc323cc833d00c4c3d3cf7cc03f03f000003c003303fc0
noncomputable def c2526tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f3cffff3f3ccff330fc333fcccfce33383cef0cccf3
noncomputable def c2526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2526tl c2526tr
noncomputable def c2526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2526t⟩
theorem c2526tl_closed : every (GhostNGram.checkLocal c2526M c2526S 1) c2526tl.values = true := by
  decide +kernel
theorem c2526tr_closed : every (GhostNGram.checkLocal c2526M c2526S 1) c2526tr.values = true := by
  decide +kernel
theorem c2526t_closed : every (GhostNGram.checkLocal c2526M c2526S 1) c2526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2526tl c2526tr (by decide +kernel) c2526tl_closed c2526tr_closed
noncomputable def c2526 : VerifiedNonhalting4 := ⟨c2526M,
  GhostNGram.check_neverHalts c2526M c2526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2526t_closed)⟩
noncomputable def c2527M : Machine 4 := unpackMachine4 15263181207
noncomputable def c2527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c80f100f433d3300fc00000c003c00031
noncomputable def c2527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffcf3ffcc03f3f3bc333038f0e333bf33
noncomputable def c2527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2527tl c2527tr
noncomputable def c2527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2527t⟩
theorem c2527tl_closed : every (GhostNGram.checkLocal c2527M c2527S 1) c2527tl.values = true := by
  decide +kernel
theorem c2527tr_closed : every (GhostNGram.checkLocal c2527M c2527S 1) c2527tr.values = true := by
  decide +kernel
theorem c2527t_closed : every (GhostNGram.checkLocal c2527M c2527S 1) c2527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2527tl c2527tr (by decide +kernel) c2527tl_closed c2527tr_closed
noncomputable def c2527 : VerifiedNonhalting4 := ⟨c2527M,
  GhostNGram.check_neverHalts c2527M c2527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2527t_closed)⟩
noncomputable def c2528M : Machine 4 := unpackMachine4 15263189207
noncomputable def c2528tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf4c3200c4c3d0cf7cc03f03f000003c003303fc0
noncomputable def c2528tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfcf3ff3cfff330ffc330ccccce03c80ce3f3bf33
noncomputable def c2528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2528tl c2528tr
noncomputable def c2528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2528t⟩
theorem c2528tl_closed : every (GhostNGram.checkLocal c2528M c2528S 1) c2528tl.values = true := by
  decide +kernel
theorem c2528tr_closed : every (GhostNGram.checkLocal c2528M c2528S 1) c2528tr.values = true := by
  decide +kernel
theorem c2528t_closed : every (GhostNGram.checkLocal c2528M c2528S 1) c2528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2528tl c2528tr (by decide +kernel) c2528tl_closed c2528tr_closed
noncomputable def c2528 : VerifiedNonhalting4 := ⟨c2528M,
  GhostNGram.check_neverHalts c2528M c2528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2528t_closed)⟩
noncomputable def c2529M : Machine 4 := unpackMachine4 16543045207
noncomputable def c2529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcc3ff33bc33f0ffc0e30cbc3233c400000c7c31f3c4cce
noncomputable def c2529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2529t⟩
theorem c2529t_closed : every (GhostNGram.checkLocal c2529M c2529S 1) c2529t.values = true := by
  decide +kernel
noncomputable def c2529 : VerifiedNonhalting4 := ⟨c2529M,
  GhostNGram.check_neverHalts c2529M c2529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2529t_closed)⟩
noncomputable def c2530M : Machine 4 := unpackMachine4 21663045267
noncomputable def c2530tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3200c433130c8ccc00000c00330fcc
noncomputable def c2530tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33b30e033b00e33c8ff2003830e
noncomputable def c2530tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2530tll c2530tlr
noncomputable def c2530trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccc3333cccc33cf38fce00cfc33
noncomputable def c2530trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fc33fffccc3ff0fcf3f
noncomputable def c2530tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2530trl c2530trr
noncomputable def c2530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2530tl c2530tr
noncomputable def c2530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2530t⟩
theorem c2530tll_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530tll.values = true := by
  decide +kernel
theorem c2530tlr_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530tlr.values = true := by
  decide +kernel
theorem c2530tl_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2530tll c2530tlr (by decide +kernel) c2530tll_closed c2530tlr_closed
theorem c2530trl_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530trl.values = true := by
  decide +kernel
theorem c2530trr_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530trr.values = true := by
  decide +kernel
theorem c2530tr_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2530trl c2530trr (by decide +kernel) c2530trl_closed c2530trr_closed
theorem c2530t_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2530tl c2530tr (by decide +kernel) c2530tl_closed c2530tr_closed
noncomputable def c2530 : VerifiedNonhalting4 := ⟨c2530M,
  GhostNGram.check_neverHalts c2530M c2530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2530t_closed)⟩
noncomputable def c2531M : Machine 4 := unpackMachine4 21663045327
noncomputable def c2531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf23fc833130c8f323330fcc00000c00c30031
noncomputable def c2531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc33ffcffcfff3cfff33f3bc33fccfc3f
noncomputable def c2531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2531tl c2531tr
noncomputable def c2531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2531t⟩
theorem c2531tl_closed : every (GhostNGram.checkLocal c2531M c2531S 1) c2531tl.values = true := by
  decide +kernel
theorem c2531tr_closed : every (GhostNGram.checkLocal c2531M c2531S 1) c2531tr.values = true := by
  decide +kernel
theorem c2531t_closed : every (GhostNGram.checkLocal c2531M c2531S 1) c2531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2531tl c2531tr (by decide +kernel) c2531tl_closed c2531tr_closed
noncomputable def c2531 : VerifiedNonhalting4 := ⟨c2531M,
  GhostNGram.check_neverHalts c2531M c2531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2531t_closed)⟩
noncomputable def c2532M : Machine 4 := unpackMachine4 21663045367
noncomputable def c2532tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3830e3338cf23cc80f23fc8c3200c4331333000003000cc3f30332
noncomputable def c2532tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcff0cfcc3ff0fcf3f3fcccf3f3cc33300cfc33fccfff3
noncomputable def c2532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c2532tl c2532tr
noncomputable def c2532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2532t⟩
theorem c2532tl_closed : every (GhostNGram.checkLocal c2532M c2532S 1) c2532tl.values = true := by
  decide +kernel
theorem c2532tr_closed : every (GhostNGram.checkLocal c2532M c2532S 1) c2532tr.values = true := by
  decide +kernel
theorem c2532t_closed : every (GhostNGram.checkLocal c2532M c2532S 1) c2532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c2532tl c2532tr (by decide +kernel) c2532tl_closed c2532tr_closed
noncomputable def c2532 : VerifiedNonhalting4 := ⟨c2532M,
  GhostNGram.check_neverHalts c2532M c2532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2532t_closed)⟩
noncomputable def c2533M : Machine 4 := unpackMachine4 21663045387
noncomputable def c2533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc8c323cc8cf23f3003100000c03330331
noncomputable def c2533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc33ffcffcfff3cfff33f3bc33fccfc3f
noncomputable def c2533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2533tl c2533tr
noncomputable def c2533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2533t⟩
theorem c2533tl_closed : every (GhostNGram.checkLocal c2533M c2533S 1) c2533tl.values = true := by
  decide +kernel
theorem c2533tr_closed : every (GhostNGram.checkLocal c2533M c2533S 1) c2533tr.values = true := by
  decide +kernel
theorem c2533t_closed : every (GhostNGram.checkLocal c2533M c2533S 1) c2533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2533tl c2533tr (by decide +kernel) c2533tl_closed c2533tr_closed
noncomputable def c2533 : VerifiedNonhalting4 := ⟨c2533M,
  GhostNGram.check_neverHalts c2533M c2533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2533t_closed)⟩
noncomputable def c2534M : Machine 4 := unpackMachine4 21663045467
noncomputable def c2534tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0ef038f0e3fc8f3233c8c0e0cc4ffc00c40fc00000c033f0c32
noncomputable def c2534tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcff0cfcc3ff0fcf3fffcff33f3cffcef338fcef0cc03f
noncomputable def c2534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2534tl c2534tr
noncomputable def c2534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2534t⟩
theorem c2534tl_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534tl.values = true := by
  decide +kernel
theorem c2534tr_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534tr.values = true := by
  decide +kernel
theorem c2534t_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2534tl c2534tr (by decide +kernel) c2534tl_closed c2534tr_closed
noncomputable def c2534 : VerifiedNonhalting4 := ⟨c2534M,
  GhostNGram.check_neverHalts c2534M c2534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2534t_closed)⟩
noncomputable def c2535M : Machine 4 := unpackMachine4 21663045487
noncomputable def c2535tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc8c323cc8cf23ff003100000c033f0331
noncomputable def c2535tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc33ffcffcfff3cfff33f3bc33fccfc3f
noncomputable def c2535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2535tl c2535tr
noncomputable def c2535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2535t⟩
theorem c2535tl_closed : every (GhostNGram.checkLocal c2535M c2535S 1) c2535tl.values = true := by
  decide +kernel
theorem c2535tr_closed : every (GhostNGram.checkLocal c2535M c2535S 1) c2535tr.values = true := by
  decide +kernel
theorem c2535t_closed : every (GhostNGram.checkLocal c2535M c2535S 1) c2535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2535tl c2535tr (by decide +kernel) c2535tl_closed c2535tr_closed
noncomputable def c2535 : VerifiedNonhalting4 := ⟨c2535M,
  GhostNGram.check_neverHalts c2535M c2535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2535t_closed)⟩
noncomputable def c2536M : Machine 4 := unpackMachine4 21663045527
noncomputable def c2536tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3233c80310cc4c3233f03fc00000c00f00ffc
noncomputable def c2536tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffc3f0cfff3ffccfcf33338fcef0cfff3
noncomputable def c2536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2536tl c2536tr
noncomputable def c2536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2536t⟩
theorem c2536tl_closed : every (GhostNGram.checkLocal c2536M c2536S 1) c2536tl.values = true := by
  decide +kernel
theorem c2536tr_closed : every (GhostNGram.checkLocal c2536M c2536S 1) c2536tr.values = true := by
  decide +kernel
theorem c2536t_closed : every (GhostNGram.checkLocal c2536M c2536S 1) c2536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2536tl c2536tr (by decide +kernel) c2536tl_closed c2536tr_closed
noncomputable def c2536 : VerifiedNonhalting4 := ⟨c2536M,
  GhostNGram.check_neverHalts c2536M c2536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2536t_closed)⟩
noncomputable def c2537M : Machine 4 := unpackMachine4 21663045567
noncomputable def c2537tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcce0fc8ff203c8c323cc8cf200c43fc3ff00fc00000c033f0331
noncomputable def c2537tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcfc33f3cfccff30ffcf3ffcc3333f3bc33fccfc3f
noncomputable def c2537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c2537tl c2537tr
noncomputable def c2537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2537t⟩
theorem c2537tl_closed : every (GhostNGram.checkLocal c2537M c2537S 1) c2537tl.values = true := by
  decide +kernel
theorem c2537tr_closed : every (GhostNGram.checkLocal c2537M c2537S 1) c2537tr.values = true := by
  decide +kernel
theorem c2537t_closed : every (GhostNGram.checkLocal c2537M c2537S 1) c2537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c2537tl c2537tr (by decide +kernel) c2537tl_closed c2537tr_closed
noncomputable def c2537 : VerifiedNonhalting4 := ⟨c2537M,
  GhostNGram.check_neverHalts c2537M c2537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2537t_closed)⟩
noncomputable def c2538M : Machine 4 := unpackMachine4 21663045587
noncomputable def c2538tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf23fc833130c8f3233f0ffc00000c00f00031
noncomputable def c2538tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fffffc33ffcffcfff3cfff33f3bc33fccfc3f
noncomputable def c2538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2538tl c2538tr
noncomputable def c2538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2538t⟩
theorem c2538tl_closed : every (GhostNGram.checkLocal c2538M c2538S 1) c2538tl.values = true := by
  decide +kernel
theorem c2538tr_closed : every (GhostNGram.checkLocal c2538M c2538S 1) c2538tr.values = true := by
  decide +kernel
theorem c2538t_closed : every (GhostNGram.checkLocal c2538M c2538S 1) c2538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2538tl c2538tr (by decide +kernel) c2538tl_closed c2538tr_closed
noncomputable def c2538 : VerifiedNonhalting4 := ⟨c2538M,
  GhostNGram.check_neverHalts c2538M c2538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2538t_closed)⟩
noncomputable def c2539M : Machine 4 := unpackMachine4 22943045207
noncomputable def c2539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fffcc03ffcccfcef0cfcf33c38f3230380f1000003130c8cce
noncomputable def c2539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2539t⟩
theorem c2539t_closed : every (GhostNGram.checkLocal c2539M c2539S 1) c2539t.values = true := by
  decide +kernel
noncomputable def c2539 : VerifiedNonhalting4 := ⟨c2539M,
  GhostNGram.check_neverHalts c2539M c2539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2539t_closed)⟩
noncomputable def c2540M : Machine 4 := unpackMachine4 1189445327
noncomputable def c2540t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc3233fbc0c000000c3030031
noncomputable def c2540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2540t⟩
theorem c2540t_closed : every (GhostNGram.checkLocal c2540M c2540S 1) c2540t.values = true := by
  decide +kernel
noncomputable def c2540 : VerifiedNonhalting4 := ⟨c2540M,
  GhostNGram.check_neverHalts c2540M c2540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2540t_closed)⟩
noncomputable def c2541M : Machine 4 := unpackMachine4 8869445387
noncomputable def c2541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303ccfe00cfc3300c4c32000000cf0300f2
noncomputable def c2541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2541t⟩
theorem c2541t_closed : every (GhostNGram.checkLocal c2541M c2541S 1) c2541t.values = true := by
  decide +kernel
noncomputable def c2541 : VerifiedNonhalting4 := ⟨c2541M,
  GhostNGram.check_neverHalts c2541M c2541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2541t_closed)⟩
noncomputable def c2542M : Machine 4 := unpackMachine4 21669445387
noncomputable def c2542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc803130c80cc0003c0cfc33ccc
noncomputable def c2542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cffcf330fc33333f8ffef0cff33
noncomputable def c2542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2542tl c2542tr
noncomputable def c2542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2542t⟩
theorem c2542tl_closed : every (GhostNGram.checkLocal c2542M c2542S 1) c2542tl.values = true := by
  decide +kernel
theorem c2542tr_closed : every (GhostNGram.checkLocal c2542M c2542S 1) c2542tr.values = true := by
  decide +kernel
theorem c2542t_closed : every (GhostNGram.checkLocal c2542M c2542S 1) c2542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2542tl c2542tr (by decide +kernel) c2542tl_closed c2542tr_closed
noncomputable def c2542 : VerifiedNonhalting4 := ⟨c2542M,
  GhostNGram.check_neverHalts c2542M c2542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2542t_closed)⟩
noncomputable def c2543M : Machine 4 := unpackMachine4 1189573427
noncomputable def c2543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc3330c8c3df0f4cfef3f00fc33f0c3c0003c00f0f0031
noncomputable def c2543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2543t⟩
theorem c2543t_closed : every (GhostNGram.checkLocal c2543M c2543S 1) c2543t.values = true := by
  decide +kernel
noncomputable def c2543 : VerifiedNonhalting4 := ⟨c2543M,
  GhostNGram.check_neverHalts c2543M c2543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2543t_closed)⟩
noncomputable def c2544M : Machine 4 := unpackMachine4 1189589427
noncomputable def c2544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fbc3330c80fe33f803130f4c3c0003c00f0f3c3d
noncomputable def c2544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2544t⟩
theorem c2544t_closed : every (GhostNGram.checkLocal c2544M c2544S 1) c2544t.values = true := by
  decide +kernel
noncomputable def c2544 : VerifiedNonhalting4 := ⟨c2544M,
  GhostNGram.check_neverHalts c2544M c2544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2544t_closed)⟩
noncomputable def c2545M : Machine 4 := unpackMachine4 6309445527
noncomputable def c2545tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4a94001eea94ab8007bd2000a0001228002ce2d48a000a001de9800280138bc00000008a040000271694000000004000004e2d100015e000267000045a2281
noncomputable def c2545tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa9500135474a94000153d57b8000a1fbdee000287c054827153755e80000e0ef7a0000383bdee001ef48054800038352940000e0d4ab8000a1f
noncomputable def c2545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1476260821970) c2545tl c2545tr
noncomputable def c2545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x2609c67168000), (unpackWindows 8 3 5 0xbdeeabdd4aba54a2a5402a40028000), c2545t⟩
theorem c2545tl_closed : every (GhostNGram.checkLocal c2545M c2545S 2) c2545tl.values = true := by
  decide +kernel
theorem c2545tr_closed : every (GhostNGram.checkLocal c2545M c2545S 2) c2545tr.values = true := by
  decide +kernel
theorem c2545t_closed : every (GhostNGram.checkLocal c2545M c2545S 2) c2545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1476260821970) c2545tl c2545tr (by decide +kernel) c2545tl_closed c2545tr_closed
noncomputable def c2545 : VerifiedNonhalting4 := ⟨c2545M,
  GhostNGram.check_neverHalts c2545M c2545S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2545t_closed)⟩
noncomputable def c2546M : Machine 4 := unpackMachine4 8869445527
noncomputable def c2546tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc43313ff3cfc0ff3ffc03f0f3cfcf0c3c00003c0f0f0cfc
noncomputable def c2546tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0ff3cfff3fc3cffef0ccff23cc8cf233fbf33
noncomputable def c2546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2546tl c2546tr
noncomputable def c2546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2546t⟩
theorem c2546tl_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546tl.values = true := by
  decide +kernel
theorem c2546tr_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546tr.values = true := by
  decide +kernel
theorem c2546t_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2546tl c2546tr (by decide +kernel) c2546tl_closed c2546tr_closed
noncomputable def c2546 : VerifiedNonhalting4 := ⟨c2546M,
  GhostNGram.check_neverHalts c2546M c2546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2546t_closed)⟩
noncomputable def c2547M : Machine 4 := unpackMachine4 12709445527
noncomputable def c2547tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf23cc80f20cc7ffc00c4c320ff0cfcf3f3c3c00003c0fcf0ffc
noncomputable def c2547tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcf3c3cc0ff03ff0fffcff33f3cc03333f8ffef0cc00f
noncomputable def c2547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2547tl c2547tr
noncomputable def c2547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2547t⟩
theorem c2547tl_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547tl.values = true := by
  decide +kernel
theorem c2547tr_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547tr.values = true := by
  decide +kernel
theorem c2547t_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2547tl c2547tr (by decide +kernel) c2547tl_closed c2547tr_closed
noncomputable def c2547 : VerifiedNonhalting4 := ⟨c2547M,
  GhostNGram.check_neverHalts c2547M c2547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2547t_closed)⟩
noncomputable def c2548M : Machine 4 := unpackMachine4 15269445527
noncomputable def c2548tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcff00ffc00ff033fc3cff030fc3c3f0f03c000000fc0fc0f3f0fc
noncomputable def c2548tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cffcffff0c3f8f0333c3fc30320cfc800313fff3fffc03cc43ff2
noncomputable def c2548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c2548tl c2548tr
noncomputable def c2548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2548t⟩
theorem c2548tl_closed : every (GhostNGram.checkLocal c2548M c2548S 2) c2548tl.values = true := by
  decide +kernel
theorem c2548tr_closed : every (GhostNGram.checkLocal c2548M c2548S 2) c2548tr.values = true := by
  decide +kernel
theorem c2548t_closed : every (GhostNGram.checkLocal c2548M c2548S 2) c2548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c2548tl c2548tr (by decide +kernel) c2548tl_closed c2548tr_closed
noncomputable def c2548 : VerifiedNonhalting4 := ⟨c2548M,
  GhostNGram.check_neverHalts c2548M c2548S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2548t_closed)⟩
noncomputable def c2549M : Machine 4 := unpackMachine4 17829445527
noncomputable def c2549tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x28019bd44bda00017900548177dbc2a5e002eed0a97aeebbb4015375df6f00000337894016a000327000066f1100000000004000006e7110000017dce250002aefb9a4
noncomputable def c2549tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x54df737c701520cddf1ca9780196de000a001ea98a97aefb6ce01520000e0c002800048a000bb9c52280004e222814bdb75dd7b0000000228100017888a04002e6f148a
noncomputable def c2549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1303121458668) c2549tl c2549tr
noncomputable def c2549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xbbec00c8337baee05defb9e6f1dce2bbac0058000), (unpackWindows 4 3 5 0x2a5e02a40028000), c2549t⟩
theorem c2549tl_closed : every (GhostNGram.checkLocal c2549M c2549S 2) c2549tl.values = true := by
  decide +kernel
theorem c2549tr_closed : every (GhostNGram.checkLocal c2549M c2549S 2) c2549tr.values = true := by
  decide +kernel
theorem c2549t_closed : every (GhostNGram.checkLocal c2549M c2549S 2) c2549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1303121458668) c2549tl c2549tr (by decide +kernel) c2549tl_closed c2549tr_closed
noncomputable def c2549 : VerifiedNonhalting4 := ⟨c2549M,
  GhostNGram.check_neverHalts c2549M c2549S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2549t_closed)⟩
noncomputable def c2550M : Machine 4 := unpackMachine4 19109445527
noncomputable def c2550tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310ff0ffcfff0cfc00003c0f0f3cfc
noncomputable def c2550tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0cfc3ff3fccfe30c8cf23fcbcfe
noncomputable def c2550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2550tl c2550tr
noncomputable def c2550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2550t⟩
theorem c2550tl_closed : every (GhostNGram.checkLocal c2550M c2550S 1) c2550tl.values = true := by
  decide +kernel
theorem c2550tr_closed : every (GhostNGram.checkLocal c2550M c2550S 1) c2550tr.values = true := by
  decide +kernel
theorem c2550t_closed : every (GhostNGram.checkLocal c2550M c2550S 1) c2550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2550tl c2550tr (by decide +kernel) c2550tl_closed c2550tr_closed
noncomputable def c2550 : VerifiedNonhalting4 := ⟨c2550M,
  GhostNGram.check_neverHalts c2550M c2550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2550t_closed)⟩
noncomputable def c2551M : Machine 4 := unpackMachine4 21669445527
noncomputable def c2551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffc3ff3fccfe33c8ff2f0cc3313ff003133f00000f03c3c0ff0c32
noncomputable def c2551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2551t⟩
theorem c2551t_closed : every (GhostNGram.checkLocal c2551M c2551S 1) c2551t.values = true := by
  decide +kernel
noncomputable def c2551 : VerifiedNonhalting4 := ⟨c2551M,
  GhostNGram.check_neverHalts c2551M c2551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2551t_closed)⟩
noncomputable def c2552M : Machine 4 := unpackMachine4 24229445527
noncomputable def c2552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310ff0ffcfff0cfc00003c0f0f3cfc
noncomputable def c2552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0cfc3ff3fccfe30c8cf23fc8ffe
noncomputable def c2552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2552tl c2552tr
noncomputable def c2552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2552t⟩
theorem c2552tl_closed : every (GhostNGram.checkLocal c2552M c2552S 1) c2552tl.values = true := by
  decide +kernel
theorem c2552tr_closed : every (GhostNGram.checkLocal c2552M c2552S 1) c2552tr.values = true := by
  decide +kernel
theorem c2552t_closed : every (GhostNGram.checkLocal c2552M c2552S 1) c2552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2552tl c2552tr (by decide +kernel) c2552tl_closed c2552tr_closed
noncomputable def c2552 : VerifiedNonhalting4 := ⟨c2552M,
  GhostNGram.check_neverHalts c2552M c2552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2552t_closed)⟩
noncomputable def c2553M : Machine 4 := unpackMachine4 25509445527
noncomputable def c2553tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc833130c8cf233f03fc00003c0f0f0031
noncomputable def c2553tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f33fbc330fcccff
noncomputable def c2553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2553tl c2553tr
noncomputable def c2553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2553t⟩
theorem c2553tl_closed : every (GhostNGram.checkLocal c2553M c2553S 1) c2553tl.values = true := by
  decide +kernel
theorem c2553tr_closed : every (GhostNGram.checkLocal c2553M c2553S 1) c2553tr.values = true := by
  decide +kernel
theorem c2553t_closed : every (GhostNGram.checkLocal c2553M c2553S 1) c2553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2553tl c2553tr (by decide +kernel) c2553tl_closed c2553tr_closed
noncomputable def c2553 : VerifiedNonhalting4 := ⟨c2553M,
  GhostNGram.check_neverHalts c2553M c2553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2553t_closed)⟩
noncomputable def c2554M : Machine 4 := unpackMachine4 1189493547
noncomputable def c2554tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3103c7cfc0cf3f3cfff3fc000f3f000003c00f303c3c
noncomputable def c2554tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3ffcfc3333f8ffefcccf3230f8fcd3c34ccd30c8f3e
noncomputable def c2554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2554tl c2554tr
noncomputable def c2554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2554t⟩
theorem c2554tl_closed : every (GhostNGram.checkLocal c2554M c2554S 1) c2554tl.values = true := by
  decide +kernel
theorem c2554tr_closed : every (GhostNGram.checkLocal c2554M c2554S 1) c2554tr.values = true := by
  decide +kernel
theorem c2554t_closed : every (GhostNGram.checkLocal c2554M c2554S 1) c2554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2554tl c2554tr (by decide +kernel) c2554tl_closed c2554tr_closed
noncomputable def c2554 : VerifiedNonhalting4 := ⟨c2554M,
  GhostNGram.check_neverHalts c2554M c2554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2554t_closed)⟩
noncomputable def c2555M : Machine 4 := unpackMachine4 1189501547
noncomputable def c2555tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340310c37cfc0003c3cfcf3ffc
noncomputable def c2555tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3ccffe30c8f3233fbc33
noncomputable def c2555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2555tl c2555tr
noncomputable def c2555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2555t⟩
theorem c2555tl_closed : every (GhostNGram.checkLocal c2555M c2555S 1) c2555tl.values = true := by
  decide +kernel
theorem c2555tr_closed : every (GhostNGram.checkLocal c2555M c2555S 1) c2555tr.values = true := by
  decide +kernel
theorem c2555t_closed : every (GhostNGram.checkLocal c2555M c2555S 1) c2555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2555tl c2555tr (by decide +kernel) c2555tl_closed c2555tr_closed
noncomputable def c2555 : VerifiedNonhalting4 := ⟨c2555M,
  GhostNGram.check_neverHalts c2555M c2555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2555t_closed)⟩
noncomputable def c2556M : Machine 4 := unpackMachine4 1189573547
noncomputable def c2556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffef0ccc3233f4ffd33fbffc00c7cfc0003c3c0ff03f1
noncomputable def c2556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2556t⟩
theorem c2556t_closed : every (GhostNGram.checkLocal c2556M c2556S 1) c2556t.values = true := by
  decide +kernel
noncomputable def c2556 : VerifiedNonhalting4 := ⟨c2556M,
  GhostNGram.check_neverHalts c2556M c2556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2556t_closed)⟩
noncomputable def c2557M : Machine 4 := unpackMachine4 8869445587
noncomputable def c2557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf32fff003130cbf3c0003c3c0cf3cfc
noncomputable def c2557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcff3cfff3333ff3333f8ffef0cc0f3
noncomputable def c2557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2557tl c2557tr
noncomputable def c2557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2557t⟩
theorem c2557tl_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557tl.values = true := by
  decide +kernel
theorem c2557tr_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557tr.values = true := by
  decide +kernel
theorem c2557t_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2557tl c2557tr (by decide +kernel) c2557tl_closed c2557tr_closed
noncomputable def c2557 : VerifiedNonhalting4 := ⟨c2557M,
  GhostNGram.check_neverHalts c2557M c2557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2557t_closed)⟩
noncomputable def c2558M : Machine 4 := unpackMachine4 21669445587
noncomputable def c2558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffccfef0cc3f300c4c320003c3c0ff03f2
noncomputable def c2558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2558t⟩
theorem c2558t_closed : every (GhostNGram.checkLocal c2558M c2558S 1) c2558t.values = true := by
  decide +kernel
noncomputable def c2558 : VerifiedNonhalting4 := ⟨c2558M,
  GhostNGram.check_neverHalts c2558M c2558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2558t_closed)⟩
noncomputable def c2559M : Machine 4 := unpackMachine4 1192693547
noncomputable def c2559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc33fccccfe30c8f323ff80cdf037f0d3cf00000c00c3c00c7ccd
noncomputable def c2559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2559t⟩
theorem c2559t_closed : every (GhostNGram.checkLocal c2559M c2559S 1) c2559t.values = true := by
  decide +kernel
noncomputable def c2559 : VerifiedNonhalting4 := ⟨c2559M,
  GhostNGram.check_neverHalts c2559M c2559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2559t_closed)⟩
noncomputable def c2560M : Machine 4 := unpackMachine4 1192773327
noncomputable def c2560tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3dfcf4fcc000030c3330031
noncomputable def c2560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3ccffe30c8f3233fbc33
noncomputable def c2560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2560tl c2560tr
noncomputable def c2560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2560t⟩
theorem c2560tl_closed : every (GhostNGram.checkLocal c2560M c2560S 1) c2560tl.values = true := by
  decide +kernel
theorem c2560tr_closed : every (GhostNGram.checkLocal c2560M c2560S 1) c2560tr.values = true := by
  decide +kernel
theorem c2560t_closed : every (GhostNGram.checkLocal c2560M c2560S 1) c2560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2560tl c2560tr (by decide +kernel) c2560tl_closed c2560tr_closed
noncomputable def c2560 : VerifiedNonhalting4 := ⟨c2560M,
  GhostNGram.check_neverHalts c2560M c2560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2560t_closed)⟩
noncomputable def c2561M : Machine 4 := unpackMachine4 1192773367
noncomputable def c2561tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f4cf1f3c40310000cccf333c31
noncomputable def c2561tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3f8f3ef0cbc3e0cfbf3e
noncomputable def c2561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2561tl c2561tr
noncomputable def c2561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2561t⟩
theorem c2561tl_closed : every (GhostNGram.checkLocal c2561M c2561S 1) c2561tl.values = true := by
  decide +kernel
theorem c2561tr_closed : every (GhostNGram.checkLocal c2561M c2561S 1) c2561tr.values = true := by
  decide +kernel
theorem c2561t_closed : every (GhostNGram.checkLocal c2561M c2561S 1) c2561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2561tl c2561tr (by decide +kernel) c2561tl_closed c2561tr_closed
noncomputable def c2561 : VerifiedNonhalting4 := ⟨c2561M,
  GhostNGram.check_neverHalts c2561M c2561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2561t_closed)⟩
noncomputable def c2562M : Machine 4 := unpackMachine4 1192773427
noncomputable def c2562t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc3330c8c3df0f4cfef3f00fc33f0c3c0003c00f0f0031
noncomputable def c2562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2562t⟩
theorem c2562t_closed : every (GhostNGram.checkLocal c2562M c2562S 1) c2562t.values = true := by
  decide +kernel
noncomputable def c2562 : VerifiedNonhalting4 := ⟨c2562M,
  GhostNGram.check_neverHalts c2562M c2562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2562t_closed)⟩
noncomputable def c2563M : Machine 4 := unpackMachine4 1192781207
noncomputable def c2563t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffef0ccc323ff7ffd33f8cfdf3f43f10000031f0f43fd
noncomputable def c2563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2563t⟩
theorem c2563t_closed : every (GhostNGram.checkLocal c2563M c2563S 1) c2563t.values = true := by
  decide +kernel
noncomputable def c2563 : VerifiedNonhalting4 := ⟨c2563M,
  GhostNGram.check_neverHalts c2563M c2563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2563t_closed)⟩
noncomputable def c2564M : Machine 4 := unpackMachine4 8879045327
noncomputable def c2564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccfef0cc031000000c3030c32
noncomputable def c2564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2564t⟩
theorem c2564t_closed : every (GhostNGram.checkLocal c2564M c2564S 1) c2564t.values = true := by
  decide +kernel
noncomputable def c2564 : VerifiedNonhalting4 := ⟨c2564M,
  GhostNGram.check_neverHalts c2564M c2564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2564t_closed)⟩
noncomputable def c2565M : Machine 4 := unpackMachine4 8879045387
noncomputable def c2565t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc33003cc320000c0c00c4cfe
noncomputable def c2565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2565t⟩
theorem c2565t_closed : every (GhostNGram.checkLocal c2565M c2565S 1) c2565t.values = true := by
  decide +kernel
noncomputable def c2565 : VerifiedNonhalting4 := ⟨c2565M,
  GhostNGram.check_neverHalts c2565M c2565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2565t_closed)⟩
noncomputable def c2566M : Machine 4 := unpackMachine4 8879045527
noncomputable def c2566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c833130c8f323cf00fc00003c030f0031
noncomputable def c2566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccffccfcf333f8ffef0cfff3
noncomputable def c2566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2566tl c2566tr
noncomputable def c2566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2566t⟩
theorem c2566tl_closed : every (GhostNGram.checkLocal c2566M c2566S 1) c2566tl.values = true := by
  decide +kernel
theorem c2566tr_closed : every (GhostNGram.checkLocal c2566M c2566S 1) c2566tr.values = true := by
  decide +kernel
theorem c2566t_closed : every (GhostNGram.checkLocal c2566M c2566S 1) c2566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2566tl c2566tr (by decide +kernel) c2566tl_closed c2566tr_closed
noncomputable def c2566 : VerifiedNonhalting4 := ⟨c2566M,
  GhostNGram.check_neverHalts c2566M c2566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2566t_closed)⟩
noncomputable def c2567M : Machine 4 := unpackMachine4 8879045587
noncomputable def c2567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33ff0f033fcf3f0cff33f03ccfe30c8f323cf00000c00c3c00c4ffe
noncomputable def c2567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2567t⟩
theorem c2567t_closed : every (GhostNGram.checkLocal c2567M c2567S 1) c2567t.values = true := by
  decide +kernel
noncomputable def c2567 : VerifiedNonhalting4 := ⟨c2567M,
  GhostNGram.check_neverHalts c2567M c2567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2567t_closed)⟩
noncomputable def c2568M : Machine 4 := unpackMachine4 21679045327
noncomputable def c2568tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f8c323cc8fcc000030c3330031
noncomputable def c2568tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffff3f0cff33f3cfc3f
noncomputable def c2568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2568tl c2568tr
noncomputable def c2568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2568t⟩
theorem c2568tl_closed : every (GhostNGram.checkLocal c2568M c2568S 1) c2568tl.values = true := by
  decide +kernel
theorem c2568tr_closed : every (GhostNGram.checkLocal c2568M c2568S 1) c2568tr.values = true := by
  decide +kernel
theorem c2568t_closed : every (GhostNGram.checkLocal c2568M c2568S 1) c2568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2568tl c2568tr (by decide +kernel) c2568tl_closed c2568tr_closed
noncomputable def c2568 : VerifiedNonhalting4 := ⟨c2568M,
  GhostNGram.check_neverHalts c2568M c2568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2568t_closed)⟩
noncomputable def c2569M : Machine 4 := unpackMachine4 21679045387
noncomputable def c2569tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc8c323cc8cf23f3003100000c03330331
noncomputable def c2569tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc33ffcffcfff3cfff33ffbc33fccfc3f
noncomputable def c2569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2569tl c2569tr
noncomputable def c2569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2569t⟩
theorem c2569tl_closed : every (GhostNGram.checkLocal c2569M c2569S 1) c2569tl.values = true := by
  decide +kernel
theorem c2569tr_closed : every (GhostNGram.checkLocal c2569M c2569S 1) c2569tr.values = true := by
  decide +kernel
theorem c2569t_closed : every (GhostNGram.checkLocal c2569M c2569S 1) c2569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2569tl c2569tr (by decide +kernel) c2569tl_closed c2569tr_closed
noncomputable def c2569 : VerifiedNonhalting4 := ⟨c2569M,
  GhostNGram.check_neverHalts c2569M c2569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2569t_closed)⟩
noncomputable def c2570M : Machine 4 := unpackMachine4 21679045527
noncomputable def c2570t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff33f8cf23fcbc330cc4ffc00c4cfc00003c00ff0c32
noncomputable def c2570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2570t⟩
theorem c2570t_closed : every (GhostNGram.checkLocal c2570M c2570S 1) c2570t.values = true := by
  decide +kernel
noncomputable def c2570 : VerifiedNonhalting4 := ⟨c2570M,
  GhostNGram.check_neverHalts c2570M c2570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2570t_closed)⟩
noncomputable def c2571M : Machine 4 := unpackMachine4 21679045587
noncomputable def c2571t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fc3fff0ccff233fbc3f30c80310cc4cfc00003c03ff0cf2
noncomputable def c2571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2571t⟩
theorem c2571t_closed : every (GhostNGram.checkLocal c2571M c2571S 1) c2571t.values = true := by
  decide +kernel
noncomputable def c2571 : VerifiedNonhalting4 := ⟨c2571M,
  GhostNGram.check_neverHalts c2571M c2571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2571t_closed)⟩
noncomputable def c2572M : Machine 4 := unpackMachine4 1205445227
noncomputable def c2572t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc3233f83cc000000c0330031
noncomputable def c2572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2572t⟩
theorem c2572t_closed : every (GhostNGram.checkLocal c2572M c2572S 1) c2572t.values = true := by
  decide +kernel
noncomputable def c2572 : VerifiedNonhalting4 := ⟨c2572M,
  GhostNGram.check_neverHalts c2572M c2572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2572t_closed)⟩
noncomputable def c2573M : Machine 4 := unpackMachine4 1205453247
noncomputable def c2573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc3233f8031000000c0f300cd
noncomputable def c2573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2573t⟩
theorem c2573t_closed : every (GhostNGram.checkLocal c2573M c2573S 1) c2573t.values = true := by
  decide +kernel
noncomputable def c2573 : VerifiedNonhalting4 := ⟨c2573M,
  GhostNGram.check_neverHalts c2573M c2573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2573t_closed)⟩
noncomputable def c2574M : Machine 4 := unpackMachine4 1205461247
noncomputable def c2574t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc3233f800d00003cc00c40cd
noncomputable def c2574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2574t⟩
theorem c2574t_closed : every (GhostNGram.checkLocal c2574M c2574S 1) c2574t.values = true := by
  decide +kernel
noncomputable def c2574 : VerifiedNonhalting4 := ⟨c2574M,
  GhostNGram.check_neverHalts c2574M c2574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2574t_closed)⟩
noncomputable def c2575M : Machine 4 := unpackMachine4 1205493247
noncomputable def c2575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0cccfe3ffbf3330c80cd0f343cc000030000c4f32
noncomputable def c2575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2575t⟩
theorem c2575t_closed : every (GhostNGram.checkLocal c2575M c2575S 1) c2575t.values = true := by
  decide +kernel
noncomputable def c2575 : VerifiedNonhalting4 := ⟨c2575M,
  GhostNGram.check_neverHalts c2575M c2575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2575t_closed)⟩
noncomputable def c2576M : Machine 4 := unpackMachine4 1205533247
noncomputable def c2576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc0fd30c8cfecf300310000c0c0f33031
noncomputable def c2576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2576t⟩
theorem c2576t_closed : every (GhostNGram.checkLocal c2576M c2576S 1) c2576t.values = true := by
  decide +kernel
noncomputable def c2576 : VerifiedNonhalting4 := ⟨c2576M,
  GhostNGram.check_neverHalts c2576M c2576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2576t_closed)⟩
noncomputable def c2577M : Machine 4 := unpackMachine4 1205541247
noncomputable def c2577t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cccfef3f8c3203f70fdf0cbc3100c70313f300000f333ccff30c3d
noncomputable def c2577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2577t⟩
theorem c2577t_closed : every (GhostNGram.checkLocal c2577M c2577S 1) c2577t.values = true := by
  decide +kernel
noncomputable def c2577 : VerifiedNonhalting4 := ⟨c2577M,
  GhostNGram.check_neverHalts c2577M c2577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2577t_closed)⟩
noncomputable def c2578M : Machine 4 := unpackMachine4 1205549247
noncomputable def c2578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccc3230f8cfe00c403d00000cc0f300fd
noncomputable def c2578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2578t⟩
theorem c2578t_closed : every (GhostNGram.checkLocal c2578M c2578S 1) c2578t.values = true := by
  decide +kernel
noncomputable def c2578 : VerifiedNonhalting4 := ⟨c2578M,
  GhostNGram.check_neverHalts c2578M c2578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2578t_closed)⟩
noncomputable def c2579M : Machine 4 := unpackMachine4 1205581247
noncomputable def c2579t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc3233f83f100003cc00c40fd
noncomputable def c2579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2579t⟩
theorem c2579t_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579t.values = true := by
  decide +kernel
noncomputable def c2579 : VerifiedNonhalting4 := ⟨c2579M,
  GhostNGram.check_neverHalts c2579M c2579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2579t_closed)⟩
noncomputable def c2580M : Machine 4 := unpackMachine4 2485445267
noncomputable def c2580tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3cc4ff3103cc40031c00c70f31c0f33c00c00f3303c00000003c0f0f03c3cc
noncomputable def c2580tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cffc33c30330c3fb30fe3c0cff3f2003f833f2c00c83032ccfcb00fe
noncomputable def c2580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261937) c2580tl c2580tr
noncomputable def c2580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c2580t⟩
theorem c2580tl_closed : every (GhostNGram.checkLocal c2580M c2580S 2) c2580tl.values = true := by
  decide +kernel
theorem c2580tr_closed : every (GhostNGram.checkLocal c2580M c2580S 2) c2580tr.values = true := by
  decide +kernel
theorem c2580t_closed : every (GhostNGram.checkLocal c2580M c2580S 2) c2580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261937) c2580tl c2580tr (by decide +kernel) c2580tl_closed c2580tr_closed
noncomputable def c2580 : VerifiedNonhalting4 := ⟨c2580M,
  GhostNGram.check_neverHalts c2580M c2580S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2580t_closed)⟩
noncomputable def c2581M : Machine 4 := unpackMachine4 6325445267
noncomputable def c2581tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0f2cc3c8f0f2f03cbff310c0c830f203cc7c3cc000c7c3c00000003c000f30ff31
noncomputable def c2581tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0cffc03cf0cfcc03cf033f003cf00f300cf30fec00cf00fefcfc800fe0c3fbc033
noncomputable def c2581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c2581tl c2581tr
noncomputable def c2581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c2581t⟩
theorem c2581tl_closed : every (GhostNGram.checkLocal c2581M c2581S 2) c2581tl.values = true := by
  decide +kernel
theorem c2581tr_closed : every (GhostNGram.checkLocal c2581M c2581S 2) c2581tr.values = true := by
  decide +kernel
theorem c2581t_closed : every (GhostNGram.checkLocal c2581M c2581S 2) c2581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c2581tl c2581tr (by decide +kernel) c2581tl_closed c2581tr_closed
noncomputable def c2581 : VerifiedNonhalting4 := ⟨c2581M,
  GhostNGram.check_neverHalts c2581M c2581S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2581t_closed)⟩
noncomputable def c2582M : Machine 4 := unpackMachine4 8885445267
noncomputable def c2582tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc33c00c0cc33330c30f03c3c00000003c0c0f00c00c
noncomputable def c2582tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3cc40f31c3cc4cf31f0f30003100f3303cc30f330031
noncomputable def c2582tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258828) c2582tll c2582tlr
noncomputable def c2582trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfcbc0f20cfcb33f2c00c83032cfcc4ff31ffcc4c0f2
noncomputable def c2582trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cf3c0cf300f3c33f30fe003fb00fe0c3f83033
noncomputable def c2582tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c2582trl c2582trr
noncomputable def c2582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16177) c2582tl c2582tr
noncomputable def c2582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2582t⟩
theorem c2582tll_closed : every (GhostNGram.checkLocal c2582M c2582S 2) c2582tll.values = true := by
  decide +kernel
theorem c2582tlr_closed : every (GhostNGram.checkLocal c2582M c2582S 2) c2582tlr.values = true := by
  decide +kernel
theorem c2582tl_closed : every (GhostNGram.checkLocal c2582M c2582S 2) c2582tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258828) c2582tll c2582tlr (by decide +kernel) c2582tll_closed c2582tlr_closed
theorem c2582trl_closed : every (GhostNGram.checkLocal c2582M c2582S 2) c2582trl.values = true := by
  decide +kernel
theorem c2582trr_closed : every (GhostNGram.checkLocal c2582M c2582S 2) c2582trr.values = true := by
  decide +kernel
theorem c2582tr_closed : every (GhostNGram.checkLocal c2582M c2582S 2) c2582tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c2582trl c2582trr (by decide +kernel) c2582trl_closed c2582trr_closed
theorem c2582t_closed : every (GhostNGram.checkLocal c2582M c2582S 2) c2582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16177) c2582tl c2582tr (by decide +kernel) c2582tl_closed c2582tr_closed
noncomputable def c2582 : VerifiedNonhalting4 := ⟨c2582M,
  GhostNGram.check_neverHalts c2582M c2582S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2582t_closed)⟩
noncomputable def c2583M : Machine 4 := unpackMachine4 11445445267
noncomputable def c2583tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e30f8cf230c8f323fc83cc00c43c000000c00330331
noncomputable def c2583tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0ff3cfff3fc3cffef0cccfe3cf80fe0ffbf33
noncomputable def c2583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2583tl c2583tr
noncomputable def c2583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2583t⟩
theorem c2583tl_closed : every (GhostNGram.checkLocal c2583M c2583S 1) c2583tl.values = true := by
  decide +kernel
theorem c2583tr_closed : every (GhostNGram.checkLocal c2583M c2583S 1) c2583tr.values = true := by
  decide +kernel
theorem c2583t_closed : every (GhostNGram.checkLocal c2583M c2583S 1) c2583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2583tl c2583tr (by decide +kernel) c2583tl_closed c2583tr_closed
noncomputable def c2583 : VerifiedNonhalting4 := ⟨c2583M,
  GhostNGram.check_neverHalts c2583M c2583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2583t_closed)⟩
noncomputable def c2584M : Machine 4 := unpackMachine4 12725445267
noncomputable def c2584tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfe0ff8ff203c8cf203f833130c83cc00003c000c4f32
noncomputable def c2584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcff03cf0ffc3fff3003ff3300cfc33f3ccc0f
noncomputable def c2584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2584tl c2584tr
noncomputable def c2584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2584t⟩
theorem c2584tl_closed : every (GhostNGram.checkLocal c2584M c2584S 1) c2584tl.values = true := by
  decide +kernel
theorem c2584tr_closed : every (GhostNGram.checkLocal c2584M c2584S 1) c2584tr.values = true := by
  decide +kernel
theorem c2584t_closed : every (GhostNGram.checkLocal c2584M c2584S 1) c2584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2584tl c2584tr (by decide +kernel) c2584tl_closed c2584tr_closed
noncomputable def c2584 : VerifiedNonhalting4 := ⟨c2584M,
  GhostNGram.check_neverHalts c2584M c2584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2584t_closed)⟩
noncomputable def c2585M : Machine 4 := unpackMachine4 24245445267
noncomputable def c2585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffc3ff3fcffe33f83fef0ccff230c8cf200c40000f003cc0cc40fe
noncomputable def c2585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2585t⟩
theorem c2585t_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585t.values = true := by
  decide +kernel
noncomputable def c2585 : VerifiedNonhalting4 := ⟨c2585M,
  GhostNGram.check_neverHalts c2585M c2585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2585t_closed)⟩
noncomputable def c2586M : Machine 4 := unpackMachine4 25525445267
noncomputable def c2586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f8cf20fc8ff200c433100003c00f30c32
noncomputable def c2586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f0ffbc330fcccff
noncomputable def c2586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2586tl c2586tr
noncomputable def c2586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2586t⟩
theorem c2586tl_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586tl.values = true := by
  decide +kernel
theorem c2586tr_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586tr.values = true := by
  decide +kernel
theorem c2586t_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2586tl c2586tr (by decide +kernel) c2586tl_closed c2586tr_closed
noncomputable def c2586 : VerifiedNonhalting4 := ⟨c2586M,
  GhostNGram.check_neverHalts c2586M c2586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2586t_closed)⟩
noncomputable def c2587M : Machine 4 := unpackMachine4 2485445287
noncomputable def c2587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc31f0c7fcc00c70310f333cc00030000030fcc
noncomputable def c2587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33fc33303c0cf33fbcfef0c80f2c3c8033
noncomputable def c2587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2587tl c2587tr
noncomputable def c2587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2587t⟩
theorem c2587tl_closed : every (GhostNGram.checkLocal c2587M c2587S 1) c2587tl.values = true := by
  decide +kernel
theorem c2587tr_closed : every (GhostNGram.checkLocal c2587M c2587S 1) c2587tr.values = true := by
  decide +kernel
theorem c2587t_closed : every (GhostNGram.checkLocal c2587M c2587S 1) c2587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2587tl c2587tr (by decide +kernel) c2587tl_closed c2587tr_closed
noncomputable def c2587 : VerifiedNonhalting4 := ⟨c2587M,
  GhostNGram.check_neverHalts c2587M c2587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2587t_closed)⟩
noncomputable def c2588M : Machine 4 := unpackMachine4 6325445287
noncomputable def c2588tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f233cb03130c80f23f33fcc00003cccf30031
noncomputable def c2588tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33cc0ff03c0cfc0cfc3333fbcfe00cc00f
noncomputable def c2588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2588tl c2588tr
noncomputable def c2588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2588t⟩
theorem c2588tl_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588tl.values = true := by
  decide +kernel
theorem c2588tr_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588tr.values = true := by
  decide +kernel
theorem c2588t_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2588tl c2588tr (by decide +kernel) c2588tl_closed c2588tr_closed
noncomputable def c2588 : VerifiedNonhalting4 := ⟨c2588M,
  GhostNGram.check_neverHalts c2588M c2588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2588t_closed)⟩
noncomputable def c2589M : Machine 4 := unpackMachine4 8885445287
noncomputable def c2589t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cff3cfc33fccfff333f8c323cc83cc000030000c4ffe
noncomputable def c2589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2589t⟩
theorem c2589t_closed : every (GhostNGram.checkLocal c2589M c2589S 1) c2589t.values = true := by
  decide +kernel
noncomputable def c2589 : VerifiedNonhalting4 := ⟨c2589M,
  GhostNGram.check_neverHalts c2589M c2589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2589t_closed)⟩
noncomputable def c2590M : Machine 4 := unpackMachine4 11445445287
noncomputable def c2590tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c833100c83cc00003c00330031
noncomputable def c2590tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff80fe33f8c3e3cc8cf23fc8f3e
noncomputable def c2590tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2590tll c2590tlr
noncomputable def c2590tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf0f3ff0ff03c30f033fff3f3ccff3fcccc33f0ccf3333cc00f
noncomputable def c2590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2590tl c2590tr
noncomputable def c2590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2590t⟩
theorem c2590tll_closed : every (GhostNGram.checkLocal c2590M c2590S 1) c2590tll.values = true := by
  decide +kernel
theorem c2590tlr_closed : every (GhostNGram.checkLocal c2590M c2590S 1) c2590tlr.values = true := by
  decide +kernel
theorem c2590tl_closed : every (GhostNGram.checkLocal c2590M c2590S 1) c2590tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2590tll c2590tlr (by decide +kernel) c2590tll_closed c2590tlr_closed
theorem c2590tr_closed : every (GhostNGram.checkLocal c2590M c2590S 1) c2590tr.values = true := by
  decide +kernel
theorem c2590t_closed : every (GhostNGram.checkLocal c2590M c2590S 1) c2590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2590tl c2590tr (by decide +kernel) c2590tl_closed c2590tr_closed
noncomputable def c2590 : VerifiedNonhalting4 := ⟨c2590M,
  GhostNGram.check_neverHalts c2590M c2590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2590t_closed)⟩
noncomputable def c2591M : Machine 4 := unpackMachine4 12725445287
noncomputable def c2591tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3303c8cfe3ff8c3200003cc00c4f32
noncomputable def c2591tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf303cf0f033fff30ccff33f3cc00f
noncomputable def c2591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2591tl c2591tr
noncomputable def c2591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2591t⟩
theorem c2591tl_closed : every (GhostNGram.checkLocal c2591M c2591S 1) c2591tl.values = true := by
  decide +kernel
theorem c2591tr_closed : every (GhostNGram.checkLocal c2591M c2591S 1) c2591tr.values = true := by
  decide +kernel
theorem c2591t_closed : every (GhostNGram.checkLocal c2591M c2591S 1) c2591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2591tl c2591tr (by decide +kernel) c2591tl_closed c2591tr_closed
noncomputable def c2591 : VerifiedNonhalting4 := ⟨c2591M,
  GhostNGram.check_neverHalts c2591M c2591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2591t_closed)⟩
noncomputable def c2592M : Machine 4 := unpackMachine4 17845445287
noncomputable def c2592t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccfef0cc03f00c4c3200000cc0f30c3e
noncomputable def c2592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2592t⟩
theorem c2592t_closed : every (GhostNGram.checkLocal c2592M c2592S 1) c2592t.values = true := by
  decide +kernel
noncomputable def c2592 : VerifiedNonhalting4 := ⟨c2592M,
  GhostNGram.check_neverHalts c2592M c2592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2592t_closed)⟩
noncomputable def c2593M : Machine 4 := unpackMachine4 19125445287
noncomputable def c2593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3330fcc3200003cc00c4cfe
noncomputable def c2593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2593t⟩
theorem c2593t_closed : every (GhostNGram.checkLocal c2593M c2593S 1) c2593t.values = true := by
  decide +kernel
noncomputable def c2593 : VerifiedNonhalting4 := ⟨c2593M,
  GhostNGram.check_neverHalts c2593M c2593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2593t_closed)⟩
noncomputable def c2594M : Machine 4 := unpackMachine4 22965445287
noncomputable def c2594t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccfef0cc3f100003cc00c4c32
noncomputable def c2594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2594t⟩
theorem c2594t_closed : every (GhostNGram.checkLocal c2594M c2594S 1) c2594t.values = true := by
  decide +kernel
noncomputable def c2594 : VerifiedNonhalting4 := ⟨c2594M,
  GhostNGram.check_neverHalts c2594M c2594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2594t_closed)⟩
noncomputable def c2595M : Machine 4 := unpackMachine4 24245445287
noncomputable def c2595tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f8cf20fc8ff200c433100003c00f30c32
noncomputable def c2595tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff3ffbc33f0fccff
noncomputable def c2595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2595tl c2595tr
noncomputable def c2595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2595t⟩
theorem c2595tl_closed : every (GhostNGram.checkLocal c2595M c2595S 1) c2595tl.values = true := by
  decide +kernel
theorem c2595tr_closed : every (GhostNGram.checkLocal c2595M c2595S 1) c2595tr.values = true := by
  decide +kernel
theorem c2595t_closed : every (GhostNGram.checkLocal c2595M c2595S 1) c2595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2595tl c2595tr (by decide +kernel) c2595tl_closed c2595tr_closed
noncomputable def c2595 : VerifiedNonhalting4 := ⟨c2595M,
  GhostNGram.check_neverHalts c2595M c2595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2595t_closed)⟩
noncomputable def c2596M : Machine 4 := unpackMachine4 25525445287
noncomputable def c2596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff0fcc0ff33fc3f233f803100003cc30cbc33
noncomputable def c2596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2596t⟩
theorem c2596t_closed : every (GhostNGram.checkLocal c2596M c2596S 1) c2596t.values = true := by
  decide +kernel
noncomputable def c2596 : VerifiedNonhalting4 := ⟨c2596M,
  GhostNGram.check_neverHalts c2596M c2596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2596t_closed)⟩
noncomputable def c2597M : Machine 4 := unpackMachine4 1205445327
noncomputable def c2597t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfff33ffbc33fcccc323cc83cc000030000c4cfe
noncomputable def c2597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2597t⟩
theorem c2597t_closed : every (GhostNGram.checkLocal c2597M c2597S 1) c2597t.values = true := by
  decide +kernel
noncomputable def c2597 : VerifiedNonhalting4 := ⟨c2597M,
  GhostNGram.check_neverHalts c2597M c2597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2597t_closed)⟩
noncomputable def c2598M : Machine 4 := unpackMachine4 6325445347
noncomputable def c2598tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0f2fc3c830f20c0cbc0f2cc3c80f313fcc7c3cc0000003cc000c7ff31
noncomputable def c2598tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cffc33cf00ff003f300ffc03cc033f00cf30fefcfc830fec00ccf033
noncomputable def c2598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c2598tl c2598tr
noncomputable def c2598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c2598t⟩
theorem c2598tl_closed : every (GhostNGram.checkLocal c2598M c2598S 2) c2598tl.values = true := by
  decide +kernel
theorem c2598tr_closed : every (GhostNGram.checkLocal c2598M c2598S 2) c2598tr.values = true := by
  decide +kernel
theorem c2598t_closed : every (GhostNGram.checkLocal c2598M c2598S 2) c2598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c2598tl c2598tr (by decide +kernel) c2598tl_closed c2598tr_closed
noncomputable def c2598 : VerifiedNonhalting4 := ⟨c2598M,
  GhostNGram.check_neverHalts c2598M c2598S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2598t_closed)⟩
noncomputable def c2599M : Machine 4 := unpackMachine4 11445445347
noncomputable def c2599tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8f3233c8ff200c433100000cc0f30c32
noncomputable def c2599tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccffccfcf333f8ffef0cfff3
noncomputable def c2599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2599tl c2599tr
noncomputable def c2599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2599t⟩
theorem c2599tl_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599tl.values = true := by
  decide +kernel
theorem c2599tr_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599tr.values = true := by
  decide +kernel
theorem c2599t_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2599tl c2599tr (by decide +kernel) c2599tl_closed c2599tr_closed
noncomputable def c2599 : VerifiedNonhalting4 := ⟨c2599M,
  GhostNGram.check_neverHalts c2599M c2599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2599t_closed)⟩
noncomputable def c2600M : Machine 4 := unpackMachine4 12725445347
noncomputable def c2600tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe3ff80f233c8ff20cc4c3200003cc00c4f32
noncomputable def c2600tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f3c3ff0fffcc00ff0cff33f3ccc0f
noncomputable def c2600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c2600tl c2600tr
noncomputable def c2600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2600t⟩
theorem c2600tl_closed : every (GhostNGram.checkLocal c2600M c2600S 1) c2600tl.values = true := by
  decide +kernel
theorem c2600tr_closed : every (GhostNGram.checkLocal c2600M c2600S 1) c2600tr.values = true := by
  decide +kernel
theorem c2600t_closed : every (GhostNGram.checkLocal c2600M c2600S 1) c2600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c2600tl c2600tr (by decide +kernel) c2600tl_closed c2600tr_closed
noncomputable def c2600 : VerifiedNonhalting4 := ⟨c2600M,
  GhostNGram.check_neverHalts c2600M c2600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2600t_closed)⟩
noncomputable def c2601M : Machine 4 := unpackMachine4 24245445347
noncomputable def c2601t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3333f8ffef0fcc3233c803100003cc0cc4ff2
noncomputable def c2601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2601t⟩
theorem c2601t_closed : every (GhostNGram.checkLocal c2601M c2601S 1) c2601t.values = true := by
  decide +kernel
noncomputable def c2601 : VerifiedNonhalting4 := ⟨c2601M,
  GhostNGram.check_neverHalts c2601M c2601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2601t_closed)⟩
noncomputable def c2602M : Machine 4 := unpackMachine4 25525445347
noncomputable def c2602tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc8cf20fc833100003cc00c4c32
noncomputable def c2602tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c2602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2602tl c2602tr
noncomputable def c2602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2602t⟩
theorem c2602tl_closed : every (GhostNGram.checkLocal c2602M c2602S 1) c2602tl.values = true := by
  decide +kernel
theorem c2602tr_closed : every (GhostNGram.checkLocal c2602M c2602S 1) c2602tr.values = true := by
  decide +kernel
theorem c2602t_closed : every (GhostNGram.checkLocal c2602M c2602S 1) c2602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2602tl c2602tr (by decide +kernel) c2602tl_closed c2602tr_closed
noncomputable def c2602 : VerifiedNonhalting4 := ⟨c2602M,
  GhostNGram.check_neverHalts c2602M c2602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2602t_closed)⟩
noncomputable def c2603M : Machine 4 := unpackMachine4 2485445367
noncomputable def c2603tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc330cccc03330c03330c00f03300000300003033c0
noncomputable def c2603tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc320cc4f31fcc403130c4fcc0f333ccff33c31
noncomputable def c2603tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2603tll c2603tlr
noncomputable def c2603trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f83fe3cfbf3e33f8ff2ffc8cf23ccbf32f3c833e
noncomputable def c2603trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fff3f03ff0f33cfcf3fffbc33fcccff3
noncomputable def c2603tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2603trl c2603trr
noncomputable def c2603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2603tl c2603tr
noncomputable def c2603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2603t⟩
theorem c2603tll_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603tll.values = true := by
  decide +kernel
theorem c2603tlr_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603tlr.values = true := by
  decide +kernel
theorem c2603tl_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2603tll c2603tlr (by decide +kernel) c2603tll_closed c2603tlr_closed
theorem c2603trl_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603trl.values = true := by
  decide +kernel
theorem c2603trr_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603trr.values = true := by
  decide +kernel
theorem c2603tr_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2603trl c2603trr (by decide +kernel) c2603trl_closed c2603trr_closed
theorem c2603t_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2603tl c2603tr (by decide +kernel) c2603tl_closed c2603tr_closed
noncomputable def c2603 : VerifiedNonhalting4 := ⟨c2603M,
  GhostNGram.check_neverHalts c2603M c2603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2603t_closed)⟩
noncomputable def c2604M : Machine 4 := unpackMachine4 6325445367
noncomputable def c2604tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x292b8009bd295ee0026f4800280098ae000b16c5628000262d89e95240026f480003622281000098b8e0800001317140000000040000045b110000000008a04002800058a
noncomputable def c2604tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5ca8002651c055a62d947bdee000289cab90131a37000e04c5aee5490000a27a4ae000289e57a00004830156000120e92a0000483bde8000120e57b8000a27
noncomputable def c2604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3262967225298) c2604tl c2604tr
noncomputable def c2604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x45b1026298b40048000), (unpackWindows 9 3 5 0x5ef795ef495d72a4a922ae402ac0028000), c2604t⟩
theorem c2604tl_closed : every (GhostNGram.checkLocal c2604M c2604S 2) c2604tl.values = true := by
  decide +kernel
theorem c2604tr_closed : every (GhostNGram.checkLocal c2604M c2604S 2) c2604tr.values = true := by
  decide +kernel
theorem c2604t_closed : every (GhostNGram.checkLocal c2604M c2604S 2) c2604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3262967225298) c2604tl c2604tr (by decide +kernel) c2604tl_closed c2604tr_closed
noncomputable def c2604 : VerifiedNonhalting4 := ⟨c2604M,
  GhostNGram.check_neverHalts c2604M c2604S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2604t_closed)⟩
noncomputable def c2605M : Machine 4 := unpackMachine4 8885445367
noncomputable def c2605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf23fc83320cc4c323cc8f0c0f303c000000c03030031
noncomputable def c2605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f3fcfff3fc3ff3333ccffe33f83fef0cfcf3
noncomputable def c2605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2605tl c2605tr
noncomputable def c2605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2605t⟩
theorem c2605tl_closed : every (GhostNGram.checkLocal c2605M c2605S 1) c2605tl.values = true := by
  decide +kernel
theorem c2605tr_closed : every (GhostNGram.checkLocal c2605M c2605S 1) c2605tr.values = true := by
  decide +kernel
theorem c2605t_closed : every (GhostNGram.checkLocal c2605M c2605S 1) c2605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2605tl c2605tr (by decide +kernel) c2605tl_closed c2605tr_closed
noncomputable def c2605 : VerifiedNonhalting4 := ⟨c2605M,
  GhostNGram.check_neverHalts c2605M c2605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2605t_closed)⟩
noncomputable def c2606M : Machine 4 := unpackMachine4 11445445367
noncomputable def c2606tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3e3cf8cf20cc8f323fc80310cc40cc00003c00f30c32
noncomputable def c2606tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcfffcfc0ffc3ccf3f3cfc330ff8ffefcccff3
noncomputable def c2606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2606tl c2606tr
noncomputable def c2606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2606t⟩
theorem c2606tl_closed : every (GhostNGram.checkLocal c2606M c2606S 1) c2606tl.values = true := by
  decide +kernel
theorem c2606tr_closed : every (GhostNGram.checkLocal c2606M c2606S 1) c2606tr.values = true := by
  decide +kernel
theorem c2606t_closed : every (GhostNGram.checkLocal c2606M c2606S 1) c2606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2606tl c2606tr (by decide +kernel) c2606tl_closed c2606tr_closed
noncomputable def c2606 : VerifiedNonhalting4 := ⟨c2606M,
  GhostNGram.check_neverHalts c2606M c2606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2606t_closed)⟩
noncomputable def c2607M : Machine 4 := unpackMachine4 12725445367
noncomputable def c2607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff8ffe3fc80f233c8cfe0cc833130c83cc00003c000c4f32
noncomputable def c2607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3cf0f303fc0ffc3cff3ffcccf3f0cff33f3cc00f
noncomputable def c2607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c2607tl c2607tr
noncomputable def c2607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2607t⟩
theorem c2607tl_closed : every (GhostNGram.checkLocal c2607M c2607S 1) c2607tl.values = true := by
  decide +kernel
theorem c2607tr_closed : every (GhostNGram.checkLocal c2607M c2607S 1) c2607tr.values = true := by
  decide +kernel
theorem c2607t_closed : every (GhostNGram.checkLocal c2607M c2607S 1) c2607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c2607tl c2607tr (by decide +kernel) c2607tl_closed c2607tr_closed
noncomputable def c2607 : VerifiedNonhalting4 := ⟨c2607M,
  GhostNGram.check_neverHalts c2607M c2607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2607t_closed)⟩
noncomputable def c2608M : Machine 4 := unpackMachine4 17845445367
noncomputable def c2608tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccf3303cc3f300cc00000c00f00ccc
noncomputable def c2608tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2fcc8cf2f3c83320cc4c32f0c8f32
noncomputable def c2608tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2608tll c2608tlr
noncomputable def c2608trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffef3f83fe3ffbf3ef0f833e3cf8cfe
noncomputable def c2608trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3fcff3fccccf3f3cfff3
noncomputable def c2608tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2608trl c2608trr
noncomputable def c2608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2608tl c2608tr
noncomputable def c2608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2608t⟩
theorem c2608tll_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608tll.values = true := by
  decide +kernel
theorem c2608tlr_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608tlr.values = true := by
  decide +kernel
theorem c2608tl_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2608tll c2608tlr (by decide +kernel) c2608tll_closed c2608tlr_closed
theorem c2608trl_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608trl.values = true := by
  decide +kernel
theorem c2608trr_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608trr.values = true := by
  decide +kernel
theorem c2608tr_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2608trl c2608trr (by decide +kernel) c2608trl_closed c2608trr_closed
theorem c2608t_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2608tl c2608tr (by decide +kernel) c2608tl_closed c2608tr_closed
noncomputable def c2608 : VerifiedNonhalting4 := ⟨c2608M,
  GhostNGram.check_neverHalts c2608M c2608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2608t_closed)⟩
noncomputable def c2609M : Machine 4 := unpackMachine4 19125445367
noncomputable def c2609tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f33ccc0f300cc00000c00f00ccc
noncomputable def c2609tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf8cf23fc833200c433130c8f32
noncomputable def c2609tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2609tll c2609tlr
noncomputable def c2609tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3ffff3f3ccff3f0fff33fffbc330ffbf3e33fbcfe3ff8cf3
noncomputable def c2609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2609tl c2609tr
noncomputable def c2609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2609t⟩
theorem c2609tll_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609tll.values = true := by
  decide +kernel
theorem c2609tlr_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609tlr.values = true := by
  decide +kernel
theorem c2609tl_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2609tll c2609tlr (by decide +kernel) c2609tll_closed c2609tlr_closed
theorem c2609tr_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609tr.values = true := by
  decide +kernel
theorem c2609t_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2609tl c2609tr (by decide +kernel) c2609tl_closed c2609tr_closed
noncomputable def c2609 : VerifiedNonhalting4 := ⟨c2609M,
  GhostNGram.check_neverHalts c2609M c2609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2609t_closed)⟩
noncomputable def c2610M : Machine 4 := unpackMachine4 21685445367
noncomputable def c2610tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf23fc83320cc4c323cc83cc3f303c000000c03330031
noncomputable def c2610tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3f3fcfff3fcfff3333ccffe33f83fef0cfcf3
noncomputable def c2610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2610tl c2610tr
noncomputable def c2610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2610t⟩
theorem c2610tl_closed : every (GhostNGram.checkLocal c2610M c2610S 1) c2610tl.values = true := by
  decide +kernel
theorem c2610tr_closed : every (GhostNGram.checkLocal c2610M c2610S 1) c2610tr.values = true := by
  decide +kernel
theorem c2610t_closed : every (GhostNGram.checkLocal c2610M c2610S 1) c2610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2610tl c2610tr (by decide +kernel) c2610tl_closed c2610tr_closed
noncomputable def c2610 : VerifiedNonhalting4 := ⟨c2610M,
  GhostNGram.check_neverHalts c2610M c2610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2610t_closed)⟩
noncomputable def c2611M : Machine 4 := unpackMachine4 24245445367
noncomputable def c2611tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff230c833233c803100003c00f30331
noncomputable def c2611tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fccf30ff8ffef0ccff3
noncomputable def c2611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2611tl c2611tr
noncomputable def c2611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2611t⟩
theorem c2611tl_closed : every (GhostNGram.checkLocal c2611M c2611S 1) c2611tl.values = true := by
  decide +kernel
theorem c2611tr_closed : every (GhostNGram.checkLocal c2611M c2611S 1) c2611tr.values = true := by
  decide +kernel
theorem c2611t_closed : every (GhostNGram.checkLocal c2611M c2611S 1) c2611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2611tl c2611tr (by decide +kernel) c2611tl_closed c2611tr_closed
noncomputable def c2611 : VerifiedNonhalting4 := ⟨c2611M,
  GhostNGram.check_neverHalts c2611M c2611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2611t_closed)⟩
noncomputable def c2612M : Machine 4 := unpackMachine4 25525445367
noncomputable def c2612tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff233f833233c83f200c433100003c00f30c32
noncomputable def c2612tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff3fcfc3ff0cccf30fcccff
noncomputable def c2612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2612tl c2612tr
noncomputable def c2612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2612t⟩
theorem c2612tl_closed : every (GhostNGram.checkLocal c2612M c2612S 1) c2612tl.values = true := by
  decide +kernel
theorem c2612tr_closed : every (GhostNGram.checkLocal c2612M c2612S 1) c2612tr.values = true := by
  decide +kernel
theorem c2612t_closed : every (GhostNGram.checkLocal c2612M c2612S 1) c2612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2612tl c2612tr (by decide +kernel) c2612tl_closed c2612tr_closed
noncomputable def c2612 : VerifiedNonhalting4 := ⟨c2612M,
  GhostNGram.check_neverHalts c2612M c2612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2612t_closed)⟩
noncomputable def c2613M : Machine 4 := unpackMachine4 2485445387
noncomputable def c2613tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf333ccc03330cc3330c00f03300000300003033c0
noncomputable def c2613tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fccbf3130cbc32f0c4331ff3003130c4f31
noncomputable def c2613tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c2613tll c2613tlr
noncomputable def c2613trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cfcfe3ffbffeffc80fe33cbcf23fc8cfe
noncomputable def c2613trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3c30f3c3ff0fffccc0f3ccff33f3cfc0f
noncomputable def c2613tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c2613trl c2613trr
noncomputable def c2613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2613tl c2613tr
noncomputable def c2613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2613t⟩
theorem c2613tll_closed : every (GhostNGram.checkLocal c2613M c2613S 1) c2613tll.values = true := by
  decide +kernel
theorem c2613tlr_closed : every (GhostNGram.checkLocal c2613M c2613S 1) c2613tlr.values = true := by
  decide +kernel
theorem c2613tl_closed : every (GhostNGram.checkLocal c2613M c2613S 1) c2613tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c2613tll c2613tlr (by decide +kernel) c2613tll_closed c2613tlr_closed
theorem c2613trl_closed : every (GhostNGram.checkLocal c2613M c2613S 1) c2613trl.values = true := by
  decide +kernel
theorem c2613trr_closed : every (GhostNGram.checkLocal c2613M c2613S 1) c2613trr.values = true := by
  decide +kernel
theorem c2613tr_closed : every (GhostNGram.checkLocal c2613M c2613S 1) c2613tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c2613trl c2613trr (by decide +kernel) c2613trl_closed c2613trr_closed
theorem c2613t_closed : every (GhostNGram.checkLocal c2613M c2613S 1) c2613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2613tl c2613tr (by decide +kernel) c2613tl_closed c2613tr_closed
noncomputable def c2613 : VerifiedNonhalting4 := ⟨c2613M,
  GhostNGram.check_neverHalts c2613M c2613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2613t_closed)⟩
noncomputable def c2614M : Machine 4 := unpackMachine4 6325445387
noncomputable def c2614tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe98b6f480558000483a4ae0026f4a57b8009bd2bdee0026f48002800058a000a00262b8000000228100000000400000013171400011724e0af490009bd2
noncomputable def c2614tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7a01316bb3de8002651ef7b8000a27000e98ba89c07b8131a37bd24000289e92b8000a2795e8000120ef7a0000483000098b920e57b8000a27
noncomputable def c2614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2828772836483) c2614tl c2614tr
noncomputable def c2614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26298b80048000), (unpackWindows 9 3 5 0x5ef795ef495c07b9ef4bd24001c0028000), c2614t⟩
theorem c2614tl_closed : every (GhostNGram.checkLocal c2614M c2614S 2) c2614tl.values = true := by
  decide +kernel
theorem c2614tr_closed : every (GhostNGram.checkLocal c2614M c2614S 2) c2614tr.values = true := by
  decide +kernel
theorem c2614t_closed : every (GhostNGram.checkLocal c2614M c2614S 2) c2614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2828772836483) c2614tl c2614tr (by decide +kernel) c2614tl_closed c2614tr_closed
noncomputable def c2614 : VerifiedNonhalting4 := ⟨c2614M,
  GhostNGram.check_neverHalts c2614M c2614S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2614t_closed)⟩
noncomputable def c2615M : Machine 4 := unpackMachine4 8885445387
noncomputable def c2615tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f8f3203c8031000000c0f30c32
noncomputable def c2615tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3fff3303ff3300cfc330ccfcf3
noncomputable def c2615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2615tl c2615tr
noncomputable def c2615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2615t⟩
theorem c2615tl_closed : every (GhostNGram.checkLocal c2615M c2615S 1) c2615tl.values = true := by
  decide +kernel
theorem c2615tr_closed : every (GhostNGram.checkLocal c2615M c2615S 1) c2615tr.values = true := by
  decide +kernel
theorem c2615t_closed : every (GhostNGram.checkLocal c2615M c2615S 1) c2615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2615tl c2615tr (by decide +kernel) c2615tl_closed c2615tr_closed
noncomputable def c2615 : VerifiedNonhalting4 := ⟨c2615M,
  GhostNGram.check_neverHalts c2615M c2615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2615t_closed)⟩
noncomputable def c2616M : Machine 4 := unpackMachine4 11445445387
noncomputable def c2616tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e30f8cf23cc80f23fc80310cc40cc00000c00f30c32
noncomputable def c2616tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3cf0f303fc0ffc3ff33f3cfc3333f8ffe0ccfff3
noncomputable def c2616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2616tl c2616tr
noncomputable def c2616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2616t⟩
theorem c2616tl_closed : every (GhostNGram.checkLocal c2616M c2616S 1) c2616tl.values = true := by
  decide +kernel
theorem c2616tr_closed : every (GhostNGram.checkLocal c2616M c2616S 1) c2616tr.values = true := by
  decide +kernel
theorem c2616t_closed : every (GhostNGram.checkLocal c2616M c2616S 1) c2616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2616tl c2616tr (by decide +kernel) c2616tl_closed c2616tr_closed
noncomputable def c2616 : VerifiedNonhalting4 := ⟨c2616M,
  GhostNGram.check_neverHalts c2616M c2616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2616t_closed)⟩
noncomputable def c2617M : Machine 4 := unpackMachine4 12725445387
noncomputable def c2617tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff80f233f8c3200003cc00c4f32
noncomputable def c2617tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c00f303fcf3f0cc333fccfff3
noncomputable def c2617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c2617tl c2617tr
noncomputable def c2617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2617t⟩
theorem c2617tl_closed : every (GhostNGram.checkLocal c2617M c2617S 1) c2617tl.values = true := by
  decide +kernel
theorem c2617tr_closed : every (GhostNGram.checkLocal c2617M c2617S 1) c2617tr.values = true := by
  decide +kernel
theorem c2617t_closed : every (GhostNGram.checkLocal c2617M c2617S 1) c2617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c2617tl c2617tr (by decide +kernel) c2617tl_closed c2617tr_closed
noncomputable def c2617 : VerifiedNonhalting4 := ⟨c2617M,
  GhostNGram.check_neverHalts c2617M c2617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2617t_closed)⟩
noncomputable def c2618M : Machine 4 := unpackMachine4 16565445387
noncomputable def c2618t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccc3f3f0c3fbf0fe3c0ccf3f10c0c8f3cc0000003cc000c40cf2
noncomputable def c2618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0xf0c0), c2618t⟩
theorem c2618t_closed : every (GhostNGram.checkLocal c2618M c2618S 2) c2618t.values = true := by
  decide +kernel
noncomputable def c2618 : VerifiedNonhalting4 := ⟨c2618M,
  GhostNGram.check_neverHalts c2618M c2618S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2618t_closed)⟩
noncomputable def c2619M : Machine 4 := unpackMachine4 17845445387
noncomputable def c2619tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cbfcc00c43cc0000cccf330fcc
noncomputable def c2619tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f8ff2ffc8cf23ccbf3203cbcf2
noncomputable def c2619tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2619tll c2619tlr
noncomputable def c2619tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3fc33f30ffc3f3cffcf30ccff33fff8cfef3f8ffef0cfff3
noncomputable def c2619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2619tl c2619tr
noncomputable def c2619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2619t⟩
theorem c2619tll_closed : every (GhostNGram.checkLocal c2619M c2619S 1) c2619tll.values = true := by
  decide +kernel
theorem c2619tlr_closed : every (GhostNGram.checkLocal c2619M c2619S 1) c2619tlr.values = true := by
  decide +kernel
theorem c2619tl_closed : every (GhostNGram.checkLocal c2619M c2619S 1) c2619tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2619tll c2619tlr (by decide +kernel) c2619tll_closed c2619tlr_closed
theorem c2619tr_closed : every (GhostNGram.checkLocal c2619M c2619S 1) c2619tr.values = true := by
  decide +kernel
theorem c2619t_closed : every (GhostNGram.checkLocal c2619M c2619S 1) c2619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2619tl c2619tr (by decide +kernel) c2619tl_closed c2619tr_closed
noncomputable def c2619 : VerifiedNonhalting4 := ⟨c2619M,
  GhostNGram.check_neverHalts c2619M c2619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2619t_closed)⟩
noncomputable def c2620M : Machine 4 := unpackMachine4 19125445387
noncomputable def c2620t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3fffccc3ffccfc330ccfcf333f8f3203c803100003cc30c8ffe
noncomputable def c2620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2620t⟩
theorem c2620t_closed : every (GhostNGram.checkLocal c2620M c2620S 1) c2620t.values = true := by
  decide +kernel
noncomputable def c2620 : VerifiedNonhalting4 := ⟨c2620M,
  GhostNGram.check_neverHalts c2620M c2620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2620t_closed)⟩
noncomputable def c2621M : Machine 4 := unpackMachine4 21685445387
noncomputable def c2621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cffff330fff33f0cc333f3cccfe3cc80f200c400003303cc30c8ffe
noncomputable def c2621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2621t⟩
theorem c2621t_closed : every (GhostNGram.checkLocal c2621M c2621S 1) c2621t.values = true := by
  decide +kernel
noncomputable def c2621 : VerifiedNonhalting4 := ⟨c2621M,
  GhostNGram.check_neverHalts c2621M c2621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2621t_closed)⟩
noncomputable def c2622M : Machine 4 := unpackMachine4 24245445387
noncomputable def c2622tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f8cfe03c8cf23fc833130c83cc00003c000c4f32
noncomputable def c2622tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffc3f3cfff3ff3cfff3f0cc333fcccc3f
noncomputable def c2622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2622tl c2622tr
noncomputable def c2622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2622t⟩
theorem c2622tl_closed : every (GhostNGram.checkLocal c2622M c2622S 1) c2622tl.values = true := by
  decide +kernel
theorem c2622tr_closed : every (GhostNGram.checkLocal c2622M c2622S 1) c2622tr.values = true := by
  decide +kernel
theorem c2622t_closed : every (GhostNGram.checkLocal c2622M c2622S 1) c2622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2622tl c2622tr (by decide +kernel) c2622tl_closed c2622tr_closed
noncomputable def c2622 : VerifiedNonhalting4 := ⟨c2622M,
  GhostNGram.check_neverHalts c2622M c2622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2622t_closed)⟩
noncomputable def c2623M : Machine 4 := unpackMachine4 25525445387
noncomputable def c2623tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3f233f8ffe30c8f3200003cc00c40f2
noncomputable def c2623tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0ff33fc3ffffccc3ffccfcf30fccf3f
noncomputable def c2623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c2623tl c2623tr
noncomputable def c2623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2623t⟩
theorem c2623tl_closed : every (GhostNGram.checkLocal c2623M c2623S 1) c2623tl.values = true := by
  decide +kernel
theorem c2623tr_closed : every (GhostNGram.checkLocal c2623M c2623S 1) c2623tr.values = true := by
  decide +kernel
theorem c2623t_closed : every (GhostNGram.checkLocal c2623M c2623S 1) c2623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c2623tl c2623tr (by decide +kernel) c2623tl_closed c2623tr_closed
noncomputable def c2623 : VerifiedNonhalting4 := ⟨c2623M,
  GhostNGram.check_neverHalts c2623M c2623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2623t_closed)⟩
noncomputable def c2624M : Machine 4 := unpackMachine4 1205453427
noncomputable def c2624tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c0003000f000cfc
noncomputable def c2624tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f0c8cfef3fbc0d30c7c313034c32
noncomputable def c2624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2624tl c2624tr
noncomputable def c2624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2624t⟩
theorem c2624tl_closed : every (GhostNGram.checkLocal c2624M c2624S 1) c2624tl.values = true := by
  decide +kernel
theorem c2624tr_closed : every (GhostNGram.checkLocal c2624M c2624S 1) c2624tr.values = true := by
  decide +kernel
theorem c2624t_closed : every (GhostNGram.checkLocal c2624M c2624S 1) c2624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2624tl c2624tr (by decide +kernel) c2624tl_closed c2624tr_closed
noncomputable def c2624 : VerifiedNonhalting4 := ⟨c2624M,
  GhostNGram.check_neverHalts c2624M c2624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2624t_closed)⟩
noncomputable def c2625M : Machine 4 := unpackMachine4 1205461427
noncomputable def c2625tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff03fccff0cfc0003c00f0f3cfc
noncomputable def c2625tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3fbc0d00c70313034c32
noncomputable def c2625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2625tl c2625tr
noncomputable def c2625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2625t⟩
theorem c2625tl_closed : every (GhostNGram.checkLocal c2625M c2625S 1) c2625tl.values = true := by
  decide +kernel
theorem c2625tr_closed : every (GhostNGram.checkLocal c2625M c2625S 1) c2625tr.values = true := by
  decide +kernel
theorem c2625t_closed : every (GhostNGram.checkLocal c2625M c2625S 1) c2625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2625tl c2625tr (by decide +kernel) c2625tl_closed c2625tr_closed
noncomputable def c2625 : VerifiedNonhalting4 := ⟨c2625M,
  GhostNGram.check_neverHalts c2625M c2625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2625t_closed)⟩
noncomputable def c2626M : Machine 4 := unpackMachine4 1205493427
noncomputable def c2626tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f0cfcf3f003c0000c00f000c3c
noncomputable def c2626tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3330c8cfef3f8c0dfff00310037c0d
noncomputable def c2626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2626tl c2626tr
noncomputable def c2626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2626t⟩
theorem c2626tl_closed : every (GhostNGram.checkLocal c2626M c2626S 1) c2626tl.values = true := by
  decide +kernel
theorem c2626tr_closed : every (GhostNGram.checkLocal c2626M c2626S 1) c2626tr.values = true := by
  decide +kernel
theorem c2626t_closed : every (GhostNGram.checkLocal c2626M c2626S 1) c2626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2626tl c2626tr (by decide +kernel) c2626tl_closed c2626tr_closed
noncomputable def c2626 : VerifiedNonhalting4 := ⟨c2626M,
  GhostNGram.check_neverHalts c2626M c2626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2626t_closed)⟩
noncomputable def c2627M : Machine 4 := unpackMachine4 1205501427
noncomputable def c2627t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cccfef3fbc0d0034c0d30cbffc0ff0ffc33f0000f003c3cf3f0031
noncomputable def c2627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2627t⟩
theorem c2627t_closed : every (GhostNGram.checkLocal c2627M c2627S 1) c2627t.values = true := by
  decide +kernel
noncomputable def c2627 : VerifiedNonhalting4 := ⟨c2627M,
  GhostNGram.check_neverHalts c2627M c2627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2627t_closed)⟩
noncomputable def c2628M : Machine 4 := unpackMachine4 1205533427
noncomputable def c2628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3333fbcfef0f403130f4c323ff3cfc0ff3c3c0003c0033f3ffc
noncomputable def c2628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2628t⟩
theorem c2628t_closed : every (GhostNGram.checkLocal c2628M c2628S 1) c2628t.values = true := by
  decide +kernel
noncomputable def c2628 : VerifiedNonhalting4 := ⟨c2628M,
  GhostNGram.check_neverHalts c2628M c2628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2628t_closed)⟩
noncomputable def c2629M : Machine 4 := unpackMachine4 1205541427
noncomputable def c2629tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc0003c00f0f3cfc
noncomputable def c2629tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3f8c32f0c4c3df0f7c32
noncomputable def c2629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2629tl c2629tr
noncomputable def c2629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2629t⟩
theorem c2629tl_closed : every (GhostNGram.checkLocal c2629M c2629S 1) c2629tl.values = true := by
  decide +kernel
theorem c2629tr_closed : every (GhostNGram.checkLocal c2629M c2629S 1) c2629tr.values = true := by
  decide +kernel
theorem c2629t_closed : every (GhostNGram.checkLocal c2629M c2629S 1) c2629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2629tl c2629tr (by decide +kernel) c2629tl_closed c2629tr_closed
noncomputable def c2629 : VerifiedNonhalting4 := ⟨c2629M,
  GhostNGram.check_neverHalts c2629M c2629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2629t_closed)⟩
noncomputable def c2630M : Machine 4 := unpackMachine4 1205549427
noncomputable def c2630t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cccfef3f8c3230f7c3df0cbffc0ff0ffc33f0000f003c3cf3f0031
noncomputable def c2630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2630t⟩
theorem c2630t_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630t.values = true := by
  decide +kernel
noncomputable def c2630 : VerifiedNonhalting4 := ⟨c2630M,
  GhostNGram.check_neverHalts c2630M c2630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2630t_closed)⟩
noncomputable def c2631M : Machine 4 := unpackMachine4 1205557427
noncomputable def c2631t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3333fbcfef0f403130f4c323ff3cfc0ff3c3c0003c0033f3ffc
noncomputable def c2631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2631t⟩
theorem c2631t_closed : every (GhostNGram.checkLocal c2631M c2631S 1) c2631t.values = true := by
  decide +kernel
noncomputable def c2631 : VerifiedNonhalting4 := ⟨c2631M,
  GhostNGram.check_neverHalts c2631M c2631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2631t_closed)⟩
noncomputable def c2632M : Machine 4 := unpackMachine4 1205573427
noncomputable def c2632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0cfcf3f3c3c0003c0030f00fc
noncomputable def c2632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3fbc3dfff003130f4c32
noncomputable def c2632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2632tl c2632tr
noncomputable def c2632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2632t⟩
theorem c2632tl_closed : every (GhostNGram.checkLocal c2632M c2632S 1) c2632tl.values = true := by
  decide +kernel
theorem c2632tr_closed : every (GhostNGram.checkLocal c2632M c2632S 1) c2632tr.values = true := by
  decide +kernel
theorem c2632t_closed : every (GhostNGram.checkLocal c2632M c2632S 1) c2632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2632tl c2632tr (by decide +kernel) c2632tl_closed c2632tr_closed
noncomputable def c2632 : VerifiedNonhalting4 := ⟨c2632M,
  GhostNGram.check_neverHalts c2632M c2632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2632t_closed)⟩
noncomputable def c2633M : Machine 4 := unpackMachine4 1205581427
noncomputable def c2633tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f130f4ffcfff003133f3cfc0003c00f0f03fc
noncomputable def c2633tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffef0ccc3233fbcfe0ff4ffd03f4cfdf3f7ffd
noncomputable def c2633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2633tl c2633tr
noncomputable def c2633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2633t⟩
theorem c2633tl_closed : every (GhostNGram.checkLocal c2633M c2633S 1) c2633tl.values = true := by
  decide +kernel
theorem c2633tr_closed : every (GhostNGram.checkLocal c2633M c2633S 1) c2633tr.values = true := by
  decide +kernel
theorem c2633t_closed : every (GhostNGram.checkLocal c2633M c2633S 1) c2633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2633tl c2633tr (by decide +kernel) c2633tl_closed c2633tr_closed
noncomputable def c2633 : VerifiedNonhalting4 := ⟨c2633M,
  GhostNGram.check_neverHalts c2633M c2633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2633t_closed)⟩
noncomputable def c2634M : Machine 4 := unpackMachine4 1205589427
noncomputable def c2634t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0ccf03d0c0c830fe0c3f003fc00003f0003c0f00031
noncomputable def c2634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c2634t⟩
theorem c2634t_closed : every (GhostNGram.checkLocal c2634M c2634S 2) c2634t.values = true := by
  decide +kernel
noncomputable def c2634 : VerifiedNonhalting4 := ⟨c2634M,
  GhostNGram.check_neverHalts c2634M c2634S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2634t_closed)⟩
noncomputable def c2635M : Machine 4 := unpackMachine4 1205453447
noncomputable def c2635t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cccfef3f8c323337ccdf0cb031fff0031cff0000c0f03fc3ff0c31
noncomputable def c2635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2635t⟩
theorem c2635t_closed : every (GhostNGram.checkLocal c2635M c2635S 1) c2635t.values = true := by
  decide +kernel
noncomputable def c2635 : VerifiedNonhalting4 := ⟨c2635M,
  GhostNGram.check_neverHalts c2635M c2635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2635t_closed)⟩
noncomputable def c2636M : Machine 4 := unpackMachine4 1205461447
noncomputable def c2636t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccccd30c8cfe00c703100003fccff300d
noncomputable def c2636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2636t⟩
theorem c2636t_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636t.values = true := by
  decide +kernel
noncomputable def c2636 : VerifiedNonhalting4 := ⟨c2636M,
  GhostNGram.check_neverHalts c2636M c2636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2636t_closed)⟩
noncomputable def c2637M : Machine 4 := unpackMachine4 1205493447
noncomputable def c2637tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff0031f3f03fc3ff0f3cfcf3c3c0000c3c0cf0cfc
noncomputable def c2637tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef0cfc32f0f8cfe3337ccd33c7cf1f034c32
noncomputable def c2637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c2637tl c2637tr
noncomputable def c2637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2637t⟩
theorem c2637tl_closed : every (GhostNGram.checkLocal c2637M c2637S 1) c2637tl.values = true := by
  decide +kernel
theorem c2637tr_closed : every (GhostNGram.checkLocal c2637M c2637S 1) c2637tr.values = true := by
  decide +kernel
theorem c2637t_closed : every (GhostNGram.checkLocal c2637M c2637S 1) c2637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c2637tl c2637tr (by decide +kernel) c2637tl_closed c2637tr_closed
noncomputable def c2637 : VerifiedNonhalting4 := ⟨c2637M,
  GhostNGram.check_neverHalts c2637M c2637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2637t_closed)⟩
noncomputable def c2638M : Machine 4 := unpackMachine4 1205501447
noncomputable def c2638t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0cccfe3ffbf3330c8ccd3f3403100003fc0c34f32
noncomputable def c2638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2638t⟩
theorem c2638t_closed : every (GhostNGram.checkLocal c2638M c2638S 1) c2638t.values = true := by
  decide +kernel
noncomputable def c2638 : VerifiedNonhalting4 := ⟨c2638M,
  GhostNGram.check_neverHalts c2638M c2638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2638t_closed)⟩
noncomputable def c2639M : Machine 4 := unpackMachine4 1205533447
noncomputable def c2639t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc33f0cbcfd30c8cfef0c7ffc00c43fc0003c3c3ff0cfd
noncomputable def c2639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2639t⟩
theorem c2639t_closed : every (GhostNGram.checkLocal c2639M c2639S 1) c2639t.values = true := by
  decide +kernel
noncomputable def c2639 : VerifiedNonhalting4 := ⟨c2639M,
  GhostNGram.check_neverHalts c2639M c2639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2639t_closed)⟩
noncomputable def c2640M : Machine 4 := unpackMachine4 1205541447
noncomputable def c2640t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc33f0cbcfd30c8cfef0f4031f0c4ffc00003fcfff0cfd
noncomputable def c2640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2640t⟩
theorem c2640t_closed : every (GhostNGram.checkLocal c2640M c2640S 1) c2640t.values = true := by
  decide +kernel
noncomputable def c2640 : VerifiedNonhalting4 := ⟨c2640M,
  GhostNGram.check_neverHalts c2640M c2640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2640t_closed)⟩
noncomputable def c2641M : Machine 4 := unpackMachine4 1205549447
noncomputable def c2641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cccfef3fbc32f3f4c32f0fbc3dfff00310ff000033f3cfc3ff0cfd
noncomputable def c2641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2641t⟩
theorem c2641t_closed : every (GhostNGram.checkLocal c2641M c2641S 1) c2641t.values = true := by
  decide +kernel
noncomputable def c2641 : VerifiedNonhalting4 := ⟨c2641M,
  GhostNGram.check_neverHalts c2641M c2641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2641t_closed)⟩
noncomputable def c2642M : Machine 4 := unpackMachine4 1205573447
noncomputable def c2642t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3330c8cfe00c40000ff0cfd
noncomputable def c2642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2642t⟩
theorem c2642t_closed : every (GhostNGram.checkLocal c2642M c2642S 1) c2642t.values = true := by
  decide +kernel
noncomputable def c2642 : VerifiedNonhalting4 := ⟨c2642M,
  GhostNGram.check_neverHalts c2642M c2642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2642t_closed)⟩
noncomputable def c2643M : Machine 4 := unpackMachine4 1205581447
noncomputable def c2643t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffef0ccffd30c8cfe0fc4cfd00003fc00c43fd
noncomputable def c2643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2643t⟩
theorem c2643t_closed : every (GhostNGram.checkLocal c2643M c2643S 1) c2643t.values = true := by
  decide +kernel
noncomputable def c2643 : VerifiedNonhalting4 := ⟨c2643M,
  GhostNGram.check_neverHalts c2643M c2643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2643t_closed)⟩
noncomputable def c2644M : Machine 4 := unpackMachine4 1205445467
noncomputable def c2644t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x33fbc3300c40000ff0c32
noncomputable def c2644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2644t⟩
theorem c2644t_closed : every (GhostNGram.checkLocal c2644M c2644S 1) c2644t.values = true := by
  decide +kernel
noncomputable def c2644 : VerifiedNonhalting4 := ⟨c2644M,
  GhostNGram.check_neverHalts c2644M c2644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2644t_closed)⟩
noncomputable def c2645M : Machine 4 := unpackMachine4 6325445487
noncomputable def c2645tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f233cb03130c80f23ff3ffc00003fccff0031
noncomputable def c2645tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc0ff03cccfc0cfc3333fbcfe00cf00f
noncomputable def c2645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2645tl c2645tr
noncomputable def c2645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2645t⟩
theorem c2645tl_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645tl.values = true := by
  decide +kernel
theorem c2645tr_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645tr.values = true := by
  decide +kernel
theorem c2645t_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2645tl c2645tr (by decide +kernel) c2645tl_closed c2645tr_closed
noncomputable def c2645 : VerifiedNonhalting4 := ⟨c2645M,
  GhostNGram.check_neverHalts c2645M c2645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2645t_closed)⟩
noncomputable def c2646M : Machine 4 := unpackMachine4 8885445487
noncomputable def c2646tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc8cfe0cc4c3233c8f3c0ff0c3c00003c00cf0031
noncomputable def c2646tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fc0f333fccff3ccff33ffbc3333cfff3
noncomputable def c2646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2646tl c2646tr
noncomputable def c2646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2646t⟩
theorem c2646tl_closed : every (GhostNGram.checkLocal c2646M c2646S 1) c2646tl.values = true := by
  decide +kernel
theorem c2646tr_closed : every (GhostNGram.checkLocal c2646M c2646S 1) c2646tr.values = true := by
  decide +kernel
theorem c2646t_closed : every (GhostNGram.checkLocal c2646M c2646S 1) c2646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2646tl c2646tr (by decide +kernel) c2646tl_closed c2646tr_closed
noncomputable def c2646 : VerifiedNonhalting4 := ⟨c2646M,
  GhostNGram.check_neverHalts c2646M c2646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2646t_closed)⟩
noncomputable def c2647M : Machine 4 := unpackMachine4 11445445487
noncomputable def c2647tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf8f3e00f8cf23fc8c3e30c80310cc40fc00000c00ff0f32
noncomputable def c2647tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccf3c3ff0ff33fff3303ff333ffbc33f3cfc0f
noncomputable def c2647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2647tl c2647tr
noncomputable def c2647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2647t⟩
theorem c2647tl_closed : every (GhostNGram.checkLocal c2647M c2647S 1) c2647tl.values = true := by
  decide +kernel
theorem c2647tr_closed : every (GhostNGram.checkLocal c2647M c2647S 1) c2647tr.values = true := by
  decide +kernel
theorem c2647t_closed : every (GhostNGram.checkLocal c2647M c2647S 1) c2647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2647tl c2647tr (by decide +kernel) c2647tl_closed c2647tr_closed
noncomputable def c2647 : VerifiedNonhalting4 := ⟨c2647M,
  GhostNGram.check_neverHalts c2647M c2647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2647t_closed)⟩
noncomputable def c2648M : Machine 4 := unpackMachine4 12725445487
noncomputable def c2648tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3303c8cfe3ff8c3200003fc00c4f32
noncomputable def c2648tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0c3cf0f333c00ffccfcf3ffccc0f
noncomputable def c2648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2648tl c2648tr
noncomputable def c2648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2648t⟩
theorem c2648tl_closed : every (GhostNGram.checkLocal c2648M c2648S 1) c2648tl.values = true := by
  decide +kernel
theorem c2648tr_closed : every (GhostNGram.checkLocal c2648M c2648S 1) c2648tr.values = true := by
  decide +kernel
theorem c2648t_closed : every (GhostNGram.checkLocal c2648M c2648S 1) c2648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2648tl c2648tr (by decide +kernel) c2648tl_closed c2648tr_closed
noncomputable def c2648 : VerifiedNonhalting4 := ⟨c2648M,
  GhostNGram.check_neverHalts c2648M c2648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2648t_closed)⟩
noncomputable def c2649M : Machine 4 := unpackMachine4 15285445487
noncomputable def c2649t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff33fbcfef0cfffc00c43fc0003c3c3ff0c32
noncomputable def c2649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2649t⟩
theorem c2649t_closed : every (GhostNGram.checkLocal c2649M c2649S 1) c2649t.values = true := by
  decide +kernel
noncomputable def c2649 : VerifiedNonhalting4 := ⟨c2649M,
  GhostNGram.check_neverHalts c2649M c2649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2649t_closed)⟩
noncomputable def c2650M : Machine 4 := unpackMachine4 17845445487
noncomputable def c2650t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffcfef0f8cfef0ccc32fff00310ff000033f3cfc3ff3c32
noncomputable def c2650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2650t⟩
theorem c2650t_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650t.values = true := by
  decide +kernel
noncomputable def c2650 : VerifiedNonhalting4 := ⟨c2650M,
  GhostNGram.check_neverHalts c2650M c2650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2650t_closed)⟩
noncomputable def c2651M : Machine 4 := unpackMachine4 19125445487
noncomputable def c2651t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff3fbc33f0fc03130c8ffc00003fcfff0cfe
noncomputable def c2651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2651t⟩
theorem c2651t_closed : every (GhostNGram.checkLocal c2651M c2651S 1) c2651t.values = true := by
  decide +kernel
noncomputable def c2651 : VerifiedNonhalting4 := ⟨c2651M,
  GhostNGram.check_neverHalts c2651M c2651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2651t_closed)⟩
noncomputable def c2652M : Machine 4 := unpackMachine4 21685445487
noncomputable def c2652t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff33fbc3300c40000ff0c32
noncomputable def c2652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2652t⟩
theorem c2652t_closed : every (GhostNGram.checkLocal c2652M c2652S 1) c2652t.values = true := by
  decide +kernel
noncomputable def c2652 : VerifiedNonhalting4 := ⟨c2652M,
  GhostNGram.check_neverHalts c2652M c2652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2652t_closed)⟩
noncomputable def c2653M : Machine 4 := unpackMachine4 24245445487
noncomputable def c2653tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc8c3233c803100003c00ff0331
noncomputable def c2653tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f0ff8ffef0cccff
noncomputable def c2653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2653tl c2653tr
noncomputable def c2653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2653t⟩
theorem c2653tl_closed : every (GhostNGram.checkLocal c2653M c2653S 1) c2653tl.values = true := by
  decide +kernel
theorem c2653tr_closed : every (GhostNGram.checkLocal c2653M c2653S 1) c2653tr.values = true := by
  decide +kernel
theorem c2653t_closed : every (GhostNGram.checkLocal c2653M c2653S 1) c2653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2653tl c2653tr (by decide +kernel) c2653tl_closed c2653tr_closed
noncomputable def c2653 : VerifiedNonhalting4 := ⟨c2653M,
  GhostNGram.check_neverHalts c2653M c2653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2653t_closed)⟩
noncomputable def c2654M : Machine 4 := unpackMachine4 25525445487
noncomputable def c2654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3fffc330fcccff30c83f200003fc00c4cfe
noncomputable def c2654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2654t⟩
theorem c2654t_closed : every (GhostNGram.checkLocal c2654M c2654S 1) c2654t.values = true := by
  decide +kernel
noncomputable def c2654 : VerifiedNonhalting4 := ⟨c2654M,
  GhostNGram.check_neverHalts c2654M c2654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2654t_closed)⟩
noncomputable def c2655M : Machine 4 := unpackMachine4 6325445527
noncomputable def c2655tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x150a8007aca856a001eb280029ded48a000a001de992a80007aca00000008a040003da2281000000004000001ded100000003bda50002800048a
noncomputable def c2655tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a54001e0fe15a800091fad6a000247c05480ef537ad640000e0d2a8000091f01520000e0d509000038385640000e0d50a800091f
noncomputable def c2655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2979230939850) c2655tl c2655tr
noncomputable def c2655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1de77b40038000), (unpackWindows 8 3 5 0xad6b0ad550aa5502a5402a40028000), c2655t⟩
theorem c2655tl_closed : every (GhostNGram.checkLocal c2655M c2655S 2) c2655tl.values = true := by
  decide +kernel
theorem c2655tr_closed : every (GhostNGram.checkLocal c2655M c2655S 2) c2655tr.values = true := by
  decide +kernel
theorem c2655t_closed : every (GhostNGram.checkLocal c2655M c2655S 2) c2655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2979230939850) c2655tl c2655tr (by decide +kernel) c2655tl_closed c2655tr_closed
noncomputable def c2655 : VerifiedNonhalting4 := ⟨c2655M,
  GhostNGram.check_neverHalts c2655M c2655S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2655t_closed)⟩
noncomputable def c2656M : Machine 4 := unpackMachine4 8885445527
noncomputable def c2656tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3233c80310cc4c323cf00fc00003c030f03fc
noncomputable def c2656tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccffccfcf333f8ffef0cfff3
noncomputable def c2656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2656tl c2656tr
noncomputable def c2656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2656t⟩
theorem c2656tl_closed : every (GhostNGram.checkLocal c2656M c2656S 1) c2656tl.values = true := by
  decide +kernel
theorem c2656tr_closed : every (GhostNGram.checkLocal c2656M c2656S 1) c2656tr.values = true := by
  decide +kernel
theorem c2656t_closed : every (GhostNGram.checkLocal c2656M c2656S 1) c2656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2656tl c2656tr (by decide +kernel) c2656tl_closed c2656tr_closed
noncomputable def c2656 : VerifiedNonhalting4 := ⟨c2656M,
  GhostNGram.check_neverHalts c2656M c2656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2656t_closed)⟩
noncomputable def c2657M : Machine 4 := unpackMachine4 11445445527
noncomputable def c2657tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff230f8c323cc8cf20ff003100003c003f0331
noncomputable def c2657tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccffccfcf333f8ffef0cfff3
noncomputable def c2657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2657tl c2657tr
noncomputable def c2657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2657t⟩
theorem c2657tl_closed : every (GhostNGram.checkLocal c2657M c2657S 1) c2657tl.values = true := by
  decide +kernel
theorem c2657tr_closed : every (GhostNGram.checkLocal c2657M c2657S 1) c2657tr.values = true := by
  decide +kernel
theorem c2657t_closed : every (GhostNGram.checkLocal c2657M c2657S 1) c2657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2657tl c2657tr (by decide +kernel) c2657tl_closed c2657tr_closed
noncomputable def c2657 : VerifiedNonhalting4 := ⟨c2657M,
  GhostNGram.check_neverHalts c2657M c2657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2657t_closed)⟩
noncomputable def c2658M : Machine 4 := unpackMachine4 12725445527
noncomputable def c2658tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f8ffe03c8cf23fc833130c83fc00003c000c4f32
noncomputable def c2658tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f3c3ff0fffcc00ff0cff33f3ccc0f
noncomputable def c2658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c2658tl c2658tr
noncomputable def c2658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2658t⟩
theorem c2658tl_closed : every (GhostNGram.checkLocal c2658M c2658S 1) c2658tl.values = true := by
  decide +kernel
theorem c2658tr_closed : every (GhostNGram.checkLocal c2658M c2658S 1) c2658tr.values = true := by
  decide +kernel
theorem c2658t_closed : every (GhostNGram.checkLocal c2658M c2658S 1) c2658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c2658tl c2658tr (by decide +kernel) c2658tl_closed c2658tr_closed
noncomputable def c2658 : VerifiedNonhalting4 := ⟨c2658M,
  GhostNGram.check_neverHalts c2658M c2658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2658t_closed)⟩
noncomputable def c2659M : Machine 4 := unpackMachine4 15285445527
noncomputable def c2659tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffc0fff033fc3cff3f3fc3c3f3f0fc000000fc0fc0f003fc
noncomputable def c2659tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3ff3fffc30fe3c0ccf0ff0c0c833f2ffff0003103cc43ff2
noncomputable def c2659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65532) c2659tl c2659tr
noncomputable def c2659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2659t⟩
theorem c2659tl_closed : every (GhostNGram.checkLocal c2659M c2659S 2) c2659tl.values = true := by
  decide +kernel
theorem c2659tr_closed : every (GhostNGram.checkLocal c2659M c2659S 2) c2659tr.values = true := by
  decide +kernel
theorem c2659t_closed : every (GhostNGram.checkLocal c2659M c2659S 2) c2659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65532) c2659tl c2659tr (by decide +kernel) c2659tl_closed c2659tr_closed
noncomputable def c2659 : VerifiedNonhalting4 := ⟨c2659M,
  GhostNGram.check_neverHalts c2659M c2659S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2659t_closed)⟩
noncomputable def c2660M : Machine 4 := unpackMachine4 17845445527
noncomputable def c2660tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cbffc00c4331f3f03fc00003c033f0ffc
noncomputable def c2660tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc33f0ffcff33fbcfe33c8ff2f0fbffe
noncomputable def c2660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2660tl c2660tr
noncomputable def c2660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2660t⟩
theorem c2660tl_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660tl.values = true := by
  decide +kernel
theorem c2660tr_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660tr.values = true := by
  decide +kernel
theorem c2660t_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2660tl c2660tr (by decide +kernel) c2660tl_closed c2660tr_closed
noncomputable def c2660 : VerifiedNonhalting4 := ⟨c2660M,
  GhostNGram.check_neverHalts c2660M c2660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2660t_closed)⟩
noncomputable def c2661M : Machine 4 := unpackMachine4 19125445527
noncomputable def c2661t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffc3ff3ffcfe3fc8cfef0ccc3200c43313ff00000f003fcfff0cf2
noncomputable def c2661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2661t⟩
theorem c2661t_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661t.values = true := by
  decide +kernel
noncomputable def c2661 : VerifiedNonhalting4 := ⟨c2661M,
  GhostNGram.check_neverHalts c2661M c2661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2661t_closed)⟩
noncomputable def c2662M : Machine 4 := unpackMachine4 21685445527
noncomputable def c2662t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff33f8cf23fcbc330cc4ffc00c4cfc00003c00ff0c32
noncomputable def c2662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2662t⟩
theorem c2662t_closed : every (GhostNGram.checkLocal c2662M c2662S 1) c2662t.values = true := by
  decide +kernel
noncomputable def c2662 : VerifiedNonhalting4 := ⟨c2662M,
  GhostNGram.check_neverHalts c2662M c2662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2662t_closed)⟩
noncomputable def c2663M : Machine 4 := unpackMachine4 24245445527
noncomputable def c2663t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0cccfe3ffbc3f33c833130c83fc00003c000c4ff2
noncomputable def c2663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2663t⟩
theorem c2663t_closed : every (GhostNGram.checkLocal c2663M c2663S 1) c2663t.values = true := by
  decide +kernel
noncomputable def c2663 : VerifiedNonhalting4 := ⟨c2663M,
  GhostNGram.check_neverHalts c2663M c2663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2663t_closed)⟩
noncomputable def c2664M : Machine 4 := unpackMachine4 25525445527
noncomputable def c2664tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff230c8cf20fc803100003c00ff0331
noncomputable def c2664tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c2664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2664tl c2664tr
noncomputable def c2664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2664t⟩
theorem c2664tl_closed : every (GhostNGram.checkLocal c2664M c2664S 1) c2664tl.values = true := by
  decide +kernel
theorem c2664tr_closed : every (GhostNGram.checkLocal c2664M c2664S 1) c2664tr.values = true := by
  decide +kernel
theorem c2664t_closed : every (GhostNGram.checkLocal c2664M c2664S 1) c2664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2664tl c2664tr (by decide +kernel) c2664tl_closed c2664tr_closed
noncomputable def c2664 : VerifiedNonhalting4 := ⟨c2664M,
  GhostNGram.check_neverHalts c2664M c2664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2664t_closed)⟩
noncomputable def c2665M : Machine 4 := unpackMachine4 1205445547
noncomputable def c2665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfe3ff83f100003fc00c4c32
noncomputable def c2665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2665t⟩
theorem c2665t_closed : every (GhostNGram.checkLocal c2665M c2665S 1) c2665t.values = true := by
  decide +kernel
noncomputable def c2665 : VerifiedNonhalting4 := ⟨c2665M,
  GhostNGram.check_neverHalts c2665M c2665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2665t_closed)⟩
noncomputable def c2666M : Machine 4 := unpackMachine4 2485445567
noncomputable def c2666tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c320cc4c3230c7ffc00c7c31cff30fc0ff03c00003000c0f0ffc
noncomputable def c2666tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcff03fffef0ccccf0ff8cfef3f8ff2f3c83f2ffc8ffe
noncomputable def c2666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2666tl c2666tr
noncomputable def c2666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2666t⟩
theorem c2666tl_closed : every (GhostNGram.checkLocal c2666M c2666S 1) c2666tl.values = true := by
  decide +kernel
theorem c2666tr_closed : every (GhostNGram.checkLocal c2666M c2666S 1) c2666tr.values = true := by
  decide +kernel
theorem c2666t_closed : every (GhostNGram.checkLocal c2666M c2666S 1) c2666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2666tl c2666tr (by decide +kernel) c2666tl_closed c2666tr_closed
noncomputable def c2666 : VerifiedNonhalting4 := ⟨c2666M,
  GhostNGram.check_neverHalts c2666M c2666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2666t_closed)⟩
noncomputable def c2667M : Machine 4 := unpackMachine4 6325445567
noncomputable def c2667tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf2000c700310c0c8c3fc0000003fcc0ff3c3fc
noncomputable def c2667tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff2c3fc8cff2f3fcbf0f20c3cb30f23c3c80ff2
noncomputable def c2667tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c2667tll c2667tlr
noncomputable def c2667trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000f300cfc0333c0cf30fe3ffcbfff20c3f80033
noncomputable def c2667trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3f33cf3cf3fc0cf3c03ff00f3033c33cf
noncomputable def c2667tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12303) c2667trl c2667trr
noncomputable def c2667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212978) c2667tl c2667tr
noncomputable def c2667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2667t⟩
theorem c2667tll_closed : every (GhostNGram.checkLocal c2667M c2667S 2) c2667tll.values = true := by
  decide +kernel
theorem c2667tlr_closed : every (GhostNGram.checkLocal c2667M c2667S 2) c2667tlr.values = true := by
  decide +kernel
theorem c2667tl_closed : every (GhostNGram.checkLocal c2667M c2667S 2) c2667tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c2667tll c2667tlr (by decide +kernel) c2667tll_closed c2667tlr_closed
theorem c2667trl_closed : every (GhostNGram.checkLocal c2667M c2667S 2) c2667trl.values = true := by
  decide +kernel
theorem c2667trr_closed : every (GhostNGram.checkLocal c2667M c2667S 2) c2667trr.values = true := by
  decide +kernel
theorem c2667tr_closed : every (GhostNGram.checkLocal c2667M c2667S 2) c2667tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12303) c2667trl c2667trr (by decide +kernel) c2667trl_closed c2667trr_closed
theorem c2667t_closed : every (GhostNGram.checkLocal c2667M c2667S 2) c2667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212978) c2667tl c2667tr (by decide +kernel) c2667tl_closed c2667tr_closed
noncomputable def c2667 : VerifiedNonhalting4 := ⟨c2667M,
  GhostNGram.check_neverHalts c2667M c2667S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2667t_closed)⟩
noncomputable def c2668M : Machine 4 := unpackMachine4 8885445567
noncomputable def c2668tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f230c8f3203c83fc000003c0cf0031
noncomputable def c2668tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333fcf33ffbc33fccfff3
noncomputable def c2668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2668tl c2668tr
noncomputable def c2668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2668t⟩
theorem c2668tl_closed : every (GhostNGram.checkLocal c2668M c2668S 1) c2668tl.values = true := by
  decide +kernel
theorem c2668tr_closed : every (GhostNGram.checkLocal c2668M c2668S 1) c2668tr.values = true := by
  decide +kernel
theorem c2668t_closed : every (GhostNGram.checkLocal c2668M c2668S 1) c2668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2668tl c2668tr (by decide +kernel) c2668tl_closed c2668tr_closed
noncomputable def c2668 : VerifiedNonhalting4 := ⟨c2668M,
  GhostNGram.check_neverHalts c2668M c2668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2668t_closed)⟩
noncomputable def c2669M : Machine 4 := unpackMachine4 11445445567
noncomputable def c2669tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3e0cf83f23cc8cf23fc80310cc40fc00000c00ff0c32
noncomputable def c2669tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcffc3cccff33fcf3ffcfc3333f8ffefccfc0f
noncomputable def c2669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2669tl c2669tr
noncomputable def c2669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2669t⟩
theorem c2669tl_closed : every (GhostNGram.checkLocal c2669M c2669S 1) c2669tl.values = true := by
  decide +kernel
theorem c2669tr_closed : every (GhostNGram.checkLocal c2669M c2669S 1) c2669tr.values = true := by
  decide +kernel
theorem c2669t_closed : every (GhostNGram.checkLocal c2669M c2669S 1) c2669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2669tl c2669tr (by decide +kernel) c2669tl_closed c2669tr_closed
noncomputable def c2669 : VerifiedNonhalting4 := ⟨c2669M,
  GhostNGram.check_neverHalts c2669M c2669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2669t_closed)⟩
noncomputable def c2670M : Machine 4 := unpackMachine4 12725445567
noncomputable def c2670tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3f233f8ffe30c8f3200003fc00c40f2
noncomputable def c2670tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0c3cf0f333c00ffccfcf3ffccc0f
noncomputable def c2670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2670tl c2670tr
noncomputable def c2670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2670t⟩
theorem c2670tl_closed : every (GhostNGram.checkLocal c2670M c2670S 1) c2670tl.values = true := by
  decide +kernel
theorem c2670tr_closed : every (GhostNGram.checkLocal c2670M c2670S 1) c2670tr.values = true := by
  decide +kernel
theorem c2670t_closed : every (GhostNGram.checkLocal c2670M c2670S 1) c2670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2670tl c2670tr (by decide +kernel) c2670tl_closed c2670tr_closed
noncomputable def c2670 : VerifiedNonhalting4 := ⟨c2670M,
  GhostNGram.check_neverHalts c2670M c2670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2670t_closed)⟩
noncomputable def c2671M : Machine 4 := unpackMachine4 15285445567
noncomputable def c2671t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcffe0fc8cfef0cfffc00c7cfc0003c3c0ff0c32
noncomputable def c2671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2671t⟩
theorem c2671t_closed : every (GhostNGram.checkLocal c2671M c2671S 1) c2671t.values = true := by
  decide +kernel
noncomputable def c2671 : VerifiedNonhalting4 := ⟨c2671M,
  GhostNGram.check_neverHalts c2671M c2671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2671t_closed)⟩
noncomputable def c2672M : Machine 4 := unpackMachine4 17845445567
noncomputable def c2672tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf20fc8c3200c4331f0c83fc3ff0cfc00003c0f3f3ffc
noncomputable def c2672tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fcffefffbcfef0f8cfe0ffbc33
noncomputable def c2672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2672tl c2672tr
noncomputable def c2672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2672t⟩
theorem c2672tl_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672tl.values = true := by
  decide +kernel
theorem c2672tr_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672tr.values = true := by
  decide +kernel
theorem c2672t_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2672tl c2672tr (by decide +kernel) c2672tl_closed c2672tr_closed
noncomputable def c2672 : VerifiedNonhalting4 := ⟨c2672M,
  GhostNGram.check_neverHalts c2672M c2672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2672t_closed)⟩
noncomputable def c2673M : Machine 4 := unpackMachine4 19125445567
noncomputable def c2673tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f23fc833130c8cf23ff3ffc00003c00ff0031
noncomputable def c2673tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffffffbc33f3f83fe3ffbc3f
noncomputable def c2673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2673tl c2673tr
noncomputable def c2673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2673t⟩
theorem c2673tl_closed : every (GhostNGram.checkLocal c2673M c2673S 1) c2673tl.values = true := by
  decide +kernel
theorem c2673tr_closed : every (GhostNGram.checkLocal c2673M c2673S 1) c2673tr.values = true := by
  decide +kernel
theorem c2673t_closed : every (GhostNGram.checkLocal c2673M c2673S 1) c2673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2673tl c2673tr (by decide +kernel) c2673tl_closed c2673tr_closed
noncomputable def c2673 : VerifiedNonhalting4 := ⟨c2673M,
  GhostNGram.check_neverHalts c2673M c2673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2673t_closed)⟩
noncomputable def c2674M : Machine 4 := unpackMachine4 21685445567
noncomputable def c2674t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff33fbc3333fcc3200003fc00c43f2
noncomputable def c2674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2674t⟩
theorem c2674t_closed : every (GhostNGram.checkLocal c2674M c2674S 1) c2674t.values = true := by
  decide +kernel
noncomputable def c2674 : VerifiedNonhalting4 := ⟨c2674M,
  GhostNGram.check_neverHalts c2674M c2674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2674t_closed)⟩
noncomputable def c2675M : Machine 4 := unpackMachine4 24245445567
noncomputable def c2675tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff230c8cf20fc803100003c00ff0331
noncomputable def c2675tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f0ff8ffef0cccff
noncomputable def c2675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2675tl c2675tr
noncomputable def c2675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2675t⟩
theorem c2675tl_closed : every (GhostNGram.checkLocal c2675M c2675S 1) c2675tl.values = true := by
  decide +kernel
theorem c2675tr_closed : every (GhostNGram.checkLocal c2675M c2675S 1) c2675tr.values = true := by
  decide +kernel
theorem c2675t_closed : every (GhostNGram.checkLocal c2675M c2675S 1) c2675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2675tl c2675tr (by decide +kernel) c2675tl_closed c2675tr_closed
noncomputable def c2675 : VerifiedNonhalting4 := ⟨c2675M,
  GhostNGram.check_neverHalts c2675M c2675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2675t_closed)⟩
noncomputable def c2676M : Machine 4 := unpackMachine4 25525445567
noncomputable def c2676t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3fffc330fcccff30c83f200003fc00c4cfe
noncomputable def c2676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2676t⟩
theorem c2676t_closed : every (GhostNGram.checkLocal c2676M c2676S 1) c2676t.values = true := by
  decide +kernel
noncomputable def c2676 : VerifiedNonhalting4 := ⟨c2676M,
  GhostNGram.check_neverHalts c2676M c2676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2676t_closed)⟩
noncomputable def c2677M : Machine 4 := unpackMachine4 2485445587
noncomputable def c2677tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffcc3f03fccff303c00030000f000fc
noncomputable def c2677tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcbc3233c833100c4c31f0c4c32
noncomputable def c2677tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2677tll c2677tlr
noncomputable def c2677trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333ccffe33fbcfe0ffbffe
noncomputable def c2677trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccf3fcfff3f03fccf
noncomputable def c2677tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c2677trl c2677trr
noncomputable def c2677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2677tl c2677tr
noncomputable def c2677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2677t⟩
theorem c2677tll_closed : every (GhostNGram.checkLocal c2677M c2677S 1) c2677tll.values = true := by
  decide +kernel
theorem c2677tlr_closed : every (GhostNGram.checkLocal c2677M c2677S 1) c2677tlr.values = true := by
  decide +kernel
theorem c2677tl_closed : every (GhostNGram.checkLocal c2677M c2677S 1) c2677tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2677tll c2677tlr (by decide +kernel) c2677tll_closed c2677tlr_closed
theorem c2677trl_closed : every (GhostNGram.checkLocal c2677M c2677S 1) c2677trl.values = true := by
  decide +kernel
theorem c2677trr_closed : every (GhostNGram.checkLocal c2677M c2677S 1) c2677trr.values = true := by
  decide +kernel
theorem c2677tr_closed : every (GhostNGram.checkLocal c2677M c2677S 1) c2677tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c2677trl c2677trr (by decide +kernel) c2677trl_closed c2677trr_closed
theorem c2677t_closed : every (GhostNGram.checkLocal c2677M c2677S 1) c2677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2677tl c2677tr (by decide +kernel) c2677tl_closed c2677tr_closed
noncomputable def c2677 : VerifiedNonhalting4 := ⟨c2677M,
  GhostNGram.check_neverHalts c2677M c2677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2677t_closed)⟩
noncomputable def c2678M : Machine 4 := unpackMachine4 6325445587
noncomputable def c2678tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2f7b8009bd20156000120e8c90009bd264ae0026f4a57b8009bd2000117a4e08002800058a00000000400000013179400000008a0400280098ae
noncomputable def c2678tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3d18002651ef7b8000a27000e98be89c07a013163fa324000289d92b8000a2795e8000120ef7a0000483000098bd20e57b8000a27
noncomputable def c2678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1729261208707) c2678tl c2678tr
noncomputable def c2678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26298bc0048000), (unpackWindows 9 3 5 0x5ef795eec95c07a51923d18001c0028000), c2678t⟩
theorem c2678tl_closed : every (GhostNGram.checkLocal c2678M c2678S 2) c2678tl.values = true := by
  decide +kernel
theorem c2678tr_closed : every (GhostNGram.checkLocal c2678M c2678S 2) c2678tr.values = true := by
  decide +kernel
theorem c2678t_closed : every (GhostNGram.checkLocal c2678M c2678S 2) c2678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1729261208707) c2678tl c2678tr (by decide +kernel) c2678tl_closed c2678tr_closed
noncomputable def c2678 : VerifiedNonhalting4 := ⟨c2678M,
  GhostNGram.check_neverHalts c2678M c2678S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2678t_closed)⟩
noncomputable def c2679M : Machine 4 := unpackMachine4 8885445587
noncomputable def c2679tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f8f320fc8031000033c0ff0c32
noncomputable def c2679tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3fff3333fcf3f0cff3303cc3f3
noncomputable def c2679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2679tl c2679tr
noncomputable def c2679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2679t⟩
theorem c2679tl_closed : every (GhostNGram.checkLocal c2679M c2679S 1) c2679tl.values = true := by
  decide +kernel
theorem c2679tr_closed : every (GhostNGram.checkLocal c2679M c2679S 1) c2679tr.values = true := by
  decide +kernel
theorem c2679t_closed : every (GhostNGram.checkLocal c2679M c2679S 1) c2679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2679tl c2679tr (by decide +kernel) c2679tl_closed c2679tr_closed
noncomputable def c2679 : VerifiedNonhalting4 := ⟨c2679M,
  GhostNGram.check_neverHalts c2679M c2679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2679t_closed)⟩
noncomputable def c2680M : Machine 4 := unpackMachine4 11445445587
noncomputable def c2680tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3e0cf83f23cc8cf23fc80310cc40fc00000c00ff0c32
noncomputable def c2680tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccff03ff0ff33fcf30fcfc3333f8ffefccfff3
noncomputable def c2680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2680tl c2680tr
noncomputable def c2680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2680t⟩
theorem c2680tl_closed : every (GhostNGram.checkLocal c2680M c2680S 1) c2680tl.values = true := by
  decide +kernel
theorem c2680tr_closed : every (GhostNGram.checkLocal c2680M c2680S 1) c2680tr.values = true := by
  decide +kernel
theorem c2680t_closed : every (GhostNGram.checkLocal c2680M c2680S 1) c2680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2680tl c2680tr (by decide +kernel) c2680tl_closed c2680tr_closed
noncomputable def c2680 : VerifiedNonhalting4 := ⟨c2680M,
  GhostNGram.check_neverHalts c2680M c2680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2680t_closed)⟩
noncomputable def c2681M : Machine 4 := unpackMachine4 12725445587
noncomputable def c2681tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3f233f8ffe30c8f3200003fc00c40f2
noncomputable def c2681tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c30f3c3cccfffcc00ffccfcf30fccc0f
noncomputable def c2681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2681tl c2681tr
noncomputable def c2681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2681t⟩
theorem c2681tl_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681tl.values = true := by
  decide +kernel
theorem c2681tr_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681tr.values = true := by
  decide +kernel
theorem c2681t_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2681tl c2681tr (by decide +kernel) c2681tl_closed c2681tr_closed
noncomputable def c2681 : VerifiedNonhalting4 := ⟨c2681M,
  GhostNGram.check_neverHalts c2681M c2681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2681t_closed)⟩
noncomputable def c2682M : Machine 4 := unpackMachine4 15285445587
noncomputable def c2682t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffc330fc8cfe0fcfffc00c7cfc0003c3c0ff0c32
noncomputable def c2682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2682t⟩
theorem c2682t_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682t.values = true := by
  decide +kernel
noncomputable def c2682 : VerifiedNonhalting4 := ⟨c2682M,
  GhostNGram.check_neverHalts c2682M c2682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2682t_closed)⟩
noncomputable def c2683M : Machine 4 := unpackMachine4 17845445587
noncomputable def c2683tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f8c320fc8ffc0000cfc0ff0031
noncomputable def c2683tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0fffc33f3f8ffefff83f3
noncomputable def c2683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2683tl c2683tr
noncomputable def c2683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2683t⟩
theorem c2683tl_closed : every (GhostNGram.checkLocal c2683M c2683S 1) c2683tl.values = true := by
  decide +kernel
theorem c2683tr_closed : every (GhostNGram.checkLocal c2683M c2683S 1) c2683tr.values = true := by
  decide +kernel
theorem c2683t_closed : every (GhostNGram.checkLocal c2683M c2683S 1) c2683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2683tl c2683tr (by decide +kernel) c2683tl_closed c2683tr_closed
noncomputable def c2683 : VerifiedNonhalting4 := ⟨c2683M,
  GhostNGram.check_neverHalts c2683M c2683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2683t_closed)⟩
noncomputable def c2684M : Machine 4 := unpackMachine4 19125445587
noncomputable def c2684tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f8c320fcbffc00003fc3ff0031
noncomputable def c2684tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c2684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2684tl c2684tr
noncomputable def c2684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2684t⟩
theorem c2684tl_closed : every (GhostNGram.checkLocal c2684M c2684S 1) c2684tl.values = true := by
  decide +kernel
theorem c2684tr_closed : every (GhostNGram.checkLocal c2684M c2684S 1) c2684tr.values = true := by
  decide +kernel
theorem c2684t_closed : every (GhostNGram.checkLocal c2684M c2684S 1) c2684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2684tl c2684tr (by decide +kernel) c2684tl_closed c2684tr_closed
noncomputable def c2684 : VerifiedNonhalting4 := ⟨c2684M,
  GhostNGram.check_neverHalts c2684M c2684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2684t_closed)⟩
noncomputable def c2685M : Machine 4 := unpackMachine4 21685445587
noncomputable def c2685t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffc330fcccff30c83f200003fc00c4cfe
noncomputable def c2685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2685t⟩
theorem c2685t_closed : every (GhostNGram.checkLocal c2685M c2685S 1) c2685t.values = true := by
  decide +kernel
noncomputable def c2685 : VerifiedNonhalting4 := ⟨c2685M,
  GhostNGram.check_neverHalts c2685M c2685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2685t_closed)⟩
noncomputable def c2686M : Machine 4 := unpackMachine4 24245445587
noncomputable def c2686tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff230c8cf20fc803100003c00ff0331
noncomputable def c2686tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffc3f30ff8ffef0cfc3f
noncomputable def c2686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2686tl c2686tr
noncomputable def c2686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2686t⟩
theorem c2686tl_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686tl.values = true := by
  decide +kernel
theorem c2686tr_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686tr.values = true := by
  decide +kernel
theorem c2686t_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2686tl c2686tr (by decide +kernel) c2686tl_closed c2686tr_closed
noncomputable def c2686 : VerifiedNonhalting4 := ⟨c2686M,
  GhostNGram.check_neverHalts c2686M c2686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2686t_closed)⟩
noncomputable def c2687M : Machine 4 := unpackMachine4 25525445587
noncomputable def c2687t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3fffc330fcccff30c83f200003fc00c4cfe
noncomputable def c2687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2687t⟩
theorem c2687t_closed : every (GhostNGram.checkLocal c2687M c2687S 1) c2687t.values = true := by
  decide +kernel
noncomputable def c2687 : VerifiedNonhalting4 := ⟨c2687M,
  GhostNGram.check_neverHalts c2687M c2687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2687t_closed)⟩
noncomputable def c2688M : Machine 4 := unpackMachine4 1208653227
noncomputable def c2688t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc3233f8031000000c03303cd
noncomputable def c2688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2688t⟩
theorem c2688t_closed : every (GhostNGram.checkLocal c2688M c2688S 1) c2688t.values = true := by
  decide +kernel
noncomputable def c2688 : VerifiedNonhalting4 := ⟨c2688M,
  GhostNGram.check_neverHalts c2688M c2688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2688t_closed)⟩
noncomputable def c2689M : Machine 4 := unpackMachine4 1208653247
noncomputable def c2689t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc3233f800d00000cc00c43cd
noncomputable def c2689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2689t⟩
theorem c2689t_closed : every (GhostNGram.checkLocal c2689M c2689S 1) c2689t.values = true := by
  decide +kernel
noncomputable def c2689 : VerifiedNonhalting4 := ⟨c2689M,
  GhostNGram.check_neverHalts c2689M c2689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2689t_closed)⟩
noncomputable def c2690M : Machine 4 := unpackMachine4 1208653267
noncomputable def c2690t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cccfe30ccc3e30c803e03f83cd0fc40cd00c400000300cc03c4032
noncomputable def c2690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2690t⟩
theorem c2690t_closed : every (GhostNGram.checkLocal c2690M c2690S 1) c2690t.values = true := by
  decide +kernel
noncomputable def c2690 : VerifiedNonhalting4 := ⟨c2690M,
  GhostNGram.check_neverHalts c2690M c2690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2690t_closed)⟩
noncomputable def c2691M : Machine 4 := unpackMachine4 1208653327
noncomputable def c2691t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0cccfe3ffbf3330c80310f340cc00003000f30f32
noncomputable def c2691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2691t⟩
theorem c2691t_closed : every (GhostNGram.checkLocal c2691M c2691S 1) c2691t.values = true := by
  decide +kernel
noncomputable def c2691 : VerifiedNonhalting4 := ⟨c2691M,
  GhostNGram.check_neverHalts c2691M c2691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2691t_closed)⟩
noncomputable def c2692M : Machine 4 := unpackMachine4 1208653427
noncomputable def c2692tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c4031c0c4c3130f00fc0003000f0030fc
noncomputable def c2692tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfc3233fbcfe3f37fcdf0343cdcf34c32
noncomputable def c2692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2692tl c2692tr
noncomputable def c2692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2692t⟩
theorem c2692tl_closed : every (GhostNGram.checkLocal c2692M c2692S 1) c2692tl.values = true := by
  decide +kernel
theorem c2692tr_closed : every (GhostNGram.checkLocal c2692M c2692S 1) c2692tr.values = true := by
  decide +kernel
theorem c2692t_closed : every (GhostNGram.checkLocal c2692M c2692S 1) c2692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2692tl c2692tr (by decide +kernel) c2692tl_closed c2692tr_closed
noncomputable def c2692 : VerifiedNonhalting4 := ⟨c2692M,
  GhostNGram.check_neverHalts c2692M c2692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2692t_closed)⟩
noncomputable def c2693M : Machine 4 := unpackMachine4 1208653447
noncomputable def c2693tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dc0c4c31f0c70fc000300003f0031
noncomputable def c2693tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3f8c32cf34fcdff37c32
noncomputable def c2693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2693tl c2693tr
noncomputable def c2693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2693t⟩
theorem c2693tl_closed : every (GhostNGram.checkLocal c2693M c2693S 1) c2693tl.values = true := by
  decide +kernel
theorem c2693tr_closed : every (GhostNGram.checkLocal c2693M c2693S 1) c2693tr.values = true := by
  decide +kernel
theorem c2693t_closed : every (GhostNGram.checkLocal c2693M c2693S 1) c2693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2693tl c2693tr (by decide +kernel) c2693tl_closed c2693tr_closed
noncomputable def c2693 : VerifiedNonhalting4 := ⟨c2693M,
  GhostNGram.check_neverHalts c2693M c2693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2693t_closed)⟩
noncomputable def c2694M : Machine 4 := unpackMachine4 1208653467
noncomputable def c2694t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccc3230f8cfe00c40cd000003c03f03cd
noncomputable def c2694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2694t⟩
theorem c2694t_closed : every (GhostNGram.checkLocal c2694M c2694S 1) c2694t.values = true := by
  decide +kernel
noncomputable def c2694 : VerifiedNonhalting4 := ⟨c2694M,
  GhostNGram.check_neverHalts c2694M c2694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2694t_closed)⟩
noncomputable def c2695M : Machine 4 := unpackMachine4 1208661207
noncomputable def c2695t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc3233f80cd000003100343cd
noncomputable def c2695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2695t⟩
theorem c2695t_closed : every (GhostNGram.checkLocal c2695M c2695S 1) c2695t.values = true := by
  decide +kernel
noncomputable def c2695 : VerifiedNonhalting4 := ⟨c2695M,
  GhostNGram.check_neverHalts c2695M c2695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2695t_closed)⟩
noncomputable def c2696M : Machine 4 := unpackMachine4 8888677207
noncomputable def c2696t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cff3cfc33fccfff333f8c323cc803100003000f34ffe
noncomputable def c2696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2696t⟩
theorem c2696t_closed : every (GhostNGram.checkLocal c2696M c2696S 1) c2696t.values = true := by
  decide +kernel
noncomputable def c2696 : VerifiedNonhalting4 := ⟨c2696M,
  GhostNGram.check_neverHalts c2696M c2696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2696t_closed)⟩
noncomputable def c2697M : Machine 4 := unpackMachine4 1208693207
noncomputable def c2697t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfff33ffbc33fcccc323cc803100003000f34cfe
noncomputable def c2697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2697t⟩
theorem c2697t_closed : every (GhostNGram.checkLocal c2697M c2697S 1) c2697t.values = true := by
  decide +kernel
noncomputable def c2697 : VerifiedNonhalting4 := ⟨c2697M,
  GhostNGram.check_neverHalts c2697M c2697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2697t_closed)⟩
noncomputable def c2698M : Machine 4 := unpackMachine4 15288717207
noncomputable def c2698tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cd30c8c0d00c400d3c37f00f303c000000c003c03fc0
noncomputable def c2698tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3ff3cfff300ffc330cccffe03c8cfe00cff33
noncomputable def c2698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2698tl c2698tr
noncomputable def c2698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2698t⟩
theorem c2698tl_closed : every (GhostNGram.checkLocal c2698M c2698S 1) c2698tl.values = true := by
  decide +kernel
theorem c2698tr_closed : every (GhostNGram.checkLocal c2698M c2698S 1) c2698tr.values = true := by
  decide +kernel
theorem c2698t_closed : every (GhostNGram.checkLocal c2698M c2698S 1) c2698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2698tl c2698tr (by decide +kernel) c2698tl_closed c2698tr_closed
noncomputable def c2698 : VerifiedNonhalting4 := ⟨c2698M,
  GhostNGram.check_neverHalts c2698M c2698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2698t_closed)⟩
noncomputable def c2699M : Machine 4 := unpackMachine4 1208733227
noncomputable def c2699t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cf3fd30c8cfe00c7031000300c33303fd
noncomputable def c2699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2699t⟩
theorem c2699t_closed : every (GhostNGram.checkLocal c2699M c2699S 1) c2699t.values = true := by
  decide +kernel
noncomputable def c2699 : VerifiedNonhalting4 := ⟨c2699M,
  GhostNGram.check_neverHalts c2699M c2699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2699t_closed)⟩
noncomputable def c2700M : Machine 4 := unpackMachine4 1208733247
noncomputable def c2700t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fbc330ff73fd30cb03100f4ccc0000c0000c703d
noncomputable def c2700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2700t⟩
theorem c2700t_closed : every (GhostNGram.checkLocal c2700M c2700S 1) c2700t.values = true := by
  decide +kernel
noncomputable def c2700 : VerifiedNonhalting4 := ⟨c2700M,
  GhostNGram.check_neverHalts c2700M c2700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2700t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part061
