import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c2385M : Machine 4 := unpackMachine4 1097413397
noncomputable def c2385tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff00ffc033f03f3c003f0ccfc0f0f00f3c030f0000c0c0f0cc3c33cf0
noncomputable def c2385tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00f4c03dccfc40ff133fc40cf130fc4c03103f30cfcc003c433f1
noncomputable def c2385tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c2385tll c2385tlr
noncomputable def c2385trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330320c0380ffd0cff733fd33ff4ccfd00ff4c0fd33cf7cf3d033f4c3fd
noncomputable def c2385trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfccf3f330ff3b3fce03cccfcce0cf38f0ce3033b30cecf33b33ce
noncomputable def c2385tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c2385trl c2385trr
noncomputable def c2385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c2385tl c2385tr
noncomputable def c2385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 5 3 2 0xfcc3300), c2385t⟩
theorem c2385tll_closed : every (GhostNGram.checkLocal c2385M c2385S 2) c2385tll.values = true := by
  decide +kernel
theorem c2385tlr_closed : every (GhostNGram.checkLocal c2385M c2385S 2) c2385tlr.values = true := by
  decide +kernel
theorem c2385tl_closed : every (GhostNGram.checkLocal c2385M c2385S 2) c2385tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c2385tll c2385tlr (by decide +kernel) c2385tll_closed c2385tlr_closed
theorem c2385trl_closed : every (GhostNGram.checkLocal c2385M c2385S 2) c2385trl.values = true := by
  decide +kernel
theorem c2385trr_closed : every (GhostNGram.checkLocal c2385M c2385S 2) c2385trr.values = true := by
  decide +kernel
theorem c2385tr_closed : every (GhostNGram.checkLocal c2385M c2385S 2) c2385tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c2385trl c2385trr (by decide +kernel) c2385trl_closed c2385trr_closed
theorem c2385t_closed : every (GhostNGram.checkLocal c2385M c2385S 2) c2385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c2385tl c2385tr (by decide +kernel) c2385tl_closed c2385tr_closed
noncomputable def c2385 : VerifiedNonhalting4 := ⟨c2385M,
  GhostNGram.check_neverHalts c2385M c2385S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2385t_closed)⟩
noncomputable def c2386M : Machine 4 := unpackMachine4 1161413397
noncomputable def c2386tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00f400f10cfc7003d3f3c00fcc000c0c0f03c3c0c031
noncomputable def c2386tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cccc0ce3c338fcce00fc80ff20cff73032033c8300e
noncomputable def c2386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249661) c2386tl c2386tr
noncomputable def c2386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0x3c3300), c2386t⟩
theorem c2386tl_closed : every (GhostNGram.checkLocal c2386M c2386S 2) c2386tl.values = true := by
  decide +kernel
theorem c2386tr_closed : every (GhostNGram.checkLocal c2386M c2386S 2) c2386tr.values = true := by
  decide +kernel
theorem c2386t_closed : every (GhostNGram.checkLocal c2386M c2386S 2) c2386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249661) c2386tl c2386tr (by decide +kernel) c2386tl_closed c2386tr_closed
noncomputable def c2386 : VerifiedNonhalting4 := ⟨c2386M,
  GhostNGram.check_neverHalts c2386M c2386S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2386t_closed)⟩
noncomputable def c2387M : Machine 4 := unpackMachine4 1225413397
noncomputable def c2387tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00f400f10cfc7003d3f3c00fcc000c0c0f03c3c0c031
noncomputable def c2387tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc0f33033cc03f330338f0ce0cff730320c038fcce
noncomputable def c2387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249661) c2387tl c2387tr
noncomputable def c2387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0x3c3300), c2387t⟩
theorem c2387tl_closed : every (GhostNGram.checkLocal c2387M c2387S 2) c2387tl.values = true := by
  decide +kernel
theorem c2387tr_closed : every (GhostNGram.checkLocal c2387M c2387S 2) c2387tr.values = true := by
  decide +kernel
theorem c2387t_closed : every (GhostNGram.checkLocal c2387M c2387S 2) c2387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249661) c2387tl c2387tr (by decide +kernel) c2387tl_closed c2387tr_closed
noncomputable def c2387 : VerifiedNonhalting4 := ⟨c2387M,
  GhostNGram.check_neverHalts c2387M c2387S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2387t_closed)⟩
noncomputable def c2388M : Machine 4 := unpackMachine4 1289413497
noncomputable def c2388tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ff0c0fcf03f00ffcf03c0f0f0000c0c030303c3f0f0
noncomputable def c2388tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc400f10c3c730f1ffff0c0310fff33ffc3fff3c031
noncomputable def c2388tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249852) c2388tll c2388tlr
noncomputable def c2388trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc038f3fdfcff73032f00f433fd3cfc7f3f1c00f733fd
noncomputable def c2388trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3cf0cf3f33cf3cf3ff0ce3033bc0ce3c33b300f
noncomputable def c2388tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c2388trl c2388trr
noncomputable def c2388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c2388tl c2388tr
noncomputable def c2388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2388t⟩
theorem c2388tll_closed : every (GhostNGram.checkLocal c2388M c2388S 2) c2388tll.values = true := by
  decide +kernel
theorem c2388tlr_closed : every (GhostNGram.checkLocal c2388M c2388S 2) c2388tlr.values = true := by
  decide +kernel
theorem c2388tl_closed : every (GhostNGram.checkLocal c2388M c2388S 2) c2388tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249852) c2388tll c2388tlr (by decide +kernel) c2388tll_closed c2388tlr_closed
theorem c2388trl_closed : every (GhostNGram.checkLocal c2388M c2388S 2) c2388trl.values = true := by
  decide +kernel
theorem c2388trr_closed : every (GhostNGram.checkLocal c2388M c2388S 2) c2388trr.values = true := by
  decide +kernel
theorem c2388tr_closed : every (GhostNGram.checkLocal c2388M c2388S 2) c2388tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c2388trl c2388trr (by decide +kernel) c2388trl_closed c2388trr_closed
theorem c2388t_closed : every (GhostNGram.checkLocal c2388M c2388S 2) c2388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c2388tl c2388tr (by decide +kernel) c2388tl_closed c2388tr_closed
noncomputable def c2388 : VerifiedNonhalting4 := ⟨c2388M,
  GhostNGram.check_neverHalts c2388M c2388S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2388t_closed)⟩
noncomputable def c2389M : Machine 4 := unpackMachine4 73413597
noncomputable def c2389t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f0cc0ce3c33b3032f00f433fd0c03833f1300c400f100ff00030303c0f0f003ff3003d
noncomputable def c2389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c2389t⟩
theorem c2389t_closed : every (GhostNGram.checkLocal c2389M c2389S 2) c2389t.values = true := by
  decide +kernel
noncomputable def c2389 : VerifiedNonhalting4 := ⟨c2389M,
  GhostNGram.check_neverHalts c2389M c2389S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2389t_closed)⟩
noncomputable def c2390M : Machine 4 := unpackMachine4 137413597
noncomputable def c2390tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3003df00f433f1300c400f103fc40ff00ffc0f0f0000c0c0f00cfc00ffc
noncomputable def c2390tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff380fc330338f0ce0cf38cffdcc0c833fd00ff4c3fd03ff4300e
noncomputable def c2390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2390tl c2390tr
noncomputable def c2390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c2390t⟩
theorem c2390tl_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390tl.values = true := by
  decide +kernel
theorem c2390tr_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390tr.values = true := by
  decide +kernel
theorem c2390t_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2390tl c2390tr (by decide +kernel) c2390tl_closed c2390tr_closed
noncomputable def c2390 : VerifiedNonhalting4 := ⟨c2390M,
  GhostNGram.check_neverHalts c2390M c2390S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2390t_closed)⟩
noncomputable def c2391M : Machine 4 := unpackMachine4 201413597
noncomputable def c2391tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfdc00f7c03d0cfc4c031003c40ff10ffc033f003fc0f0f0000c0c0f000fc00ffc
noncomputable def c2391tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff380fc30cf38f0ce00f380fce0c038cffdcc0c833fd00ff4c3fd03ff4c0ce
noncomputable def c2391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2391tl c2391tr
noncomputable def c2391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c2391t⟩
theorem c2391tl_closed : every (GhostNGram.checkLocal c2391M c2391S 2) c2391tl.values = true := by
  decide +kernel
theorem c2391tr_closed : every (GhostNGram.checkLocal c2391M c2391S 2) c2391tr.values = true := by
  decide +kernel
theorem c2391t_closed : every (GhostNGram.checkLocal c2391M c2391S 2) c2391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2391tl c2391tr (by decide +kernel) c2391tl_closed c2391tr_closed
noncomputable def c2391 : VerifiedNonhalting4 := ⟨c2391M,
  GhostNGram.check_neverHalts c2391M c2391S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2391t_closed)⟩
noncomputable def c2392M : Machine 4 := unpackMachine4 393413597
noncomputable def c2392tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c330f03c3c0c0f0000c0033003cc030f0
noncomputable def c2392tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cf33ff000cf00ff03f3c033f0ccfc03ff0
noncomputable def c2392tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212208) c2392tlll c2392tllr
noncomputable def c2392tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf00f7003d300f40ff10cfc733f133fc4ccf1303c40cf1300c4cf3c03ff0cffc003c4c3f1
noncomputable def c2392tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3900) c2392tll c2392tlr
noncomputable def c2392trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccc3b300e0cc3b303203ff4cffd0c03833fd00ff4c3fd303f7c33d33cf7cf3d333f733fd
noncomputable def c2392trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff0c0fc30ff0c3cc3cff380cc3cf30f33ce3f33833ce3c33b3f0e3033b30cecf3383fce
noncomputable def c2392tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c2392trl c2392trr
noncomputable def c2392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c2392tl c2392tr
noncomputable def c2392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 5 3 2 0xfcc3300), c2392t⟩
theorem c2392tlll_closed : every (GhostNGram.checkLocal c2392M c2392S 2) c2392tlll.values = true := by
  decide +kernel
theorem c2392tllr_closed : every (GhostNGram.checkLocal c2392M c2392S 2) c2392tllr.values = true := by
  decide +kernel
theorem c2392tll_closed : every (GhostNGram.checkLocal c2392M c2392S 2) c2392tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212208) c2392tlll c2392tllr (by decide +kernel) c2392tlll_closed c2392tllr_closed
theorem c2392tlr_closed : every (GhostNGram.checkLocal c2392M c2392S 2) c2392tlr.values = true := by
  decide +kernel
theorem c2392tl_closed : every (GhostNGram.checkLocal c2392M c2392S 2) c2392tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3900) c2392tll c2392tlr (by decide +kernel) c2392tll_closed c2392tlr_closed
theorem c2392trl_closed : every (GhostNGram.checkLocal c2392M c2392S 2) c2392trl.values = true := by
  decide +kernel
theorem c2392trr_closed : every (GhostNGram.checkLocal c2392M c2392S 2) c2392trr.values = true := by
  decide +kernel
theorem c2392tr_closed : every (GhostNGram.checkLocal c2392M c2392S 2) c2392tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c2392trl c2392trr (by decide +kernel) c2392trl_closed c2392trr_closed
theorem c2392t_closed : every (GhostNGram.checkLocal c2392M c2392S 2) c2392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c2392tl c2392tr (by decide +kernel) c2392tl_closed c2392tr_closed
noncomputable def c2392 : VerifiedNonhalting4 := ⟨c2392M,
  GhostNGram.check_neverHalts c2392M c2392S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2392t_closed)⟩
noncomputable def c2393M : Machine 4 := unpackMachine4 457413597
noncomputable def c2393tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0fdc00f7c03d0cfc40f31003c40ff103ff00ff00ffc0f0f0000c0c0f00cfc0c031
noncomputable def c2393tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff380fc30cf38c0ce3c3380fce0ffcb30320cfc80ffd30ff433fd33ff4300e
noncomputable def c2393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2393tl c2393tr
noncomputable def c2393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c2393t⟩
theorem c2393tl_closed : every (GhostNGram.checkLocal c2393M c2393S 2) c2393tl.values = true := by
  decide +kernel
theorem c2393tr_closed : every (GhostNGram.checkLocal c2393M c2393S 2) c2393tr.values = true := by
  decide +kernel
theorem c2393t_closed : every (GhostNGram.checkLocal c2393M c2393S 2) c2393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2393tl c2393tr (by decide +kernel) c2393tl_closed c2393tr_closed
noncomputable def c2393 : VerifiedNonhalting4 := ⟨c2393M,
  GhostNGram.check_neverHalts c2393M c2393S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2393t_closed)⟩
noncomputable def c2394M : Machine 4 := unpackMachine4 521413597
noncomputable def c2394tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c03df3cf400f10cfc7003d3f3c00ffc000c0c0f03c3c0c031
noncomputable def c2394tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0cc0ce3c338fcce00fc80ff2cc0c80f32033c8300e
noncomputable def c2394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c2394tl c2394tr
noncomputable def c2394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0x3c3300), c2394t⟩
theorem c2394tl_closed : every (GhostNGram.checkLocal c2394M c2394S 2) c2394tl.values = true := by
  decide +kernel
theorem c2394tr_closed : every (GhostNGram.checkLocal c2394M c2394S 2) c2394tr.values = true := by
  decide +kernel
theorem c2394t_closed : every (GhostNGram.checkLocal c2394M c2394S 2) c2394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c2394tl c2394tr (by decide +kernel) c2394tl_closed c2394tr_closed
noncomputable def c2394 : VerifiedNonhalting4 := ⟨c2394M,
  GhostNGram.check_neverHalts c2394M c2394S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2394t_closed)⟩
noncomputable def c2395M : Machine 4 := unpackMachine4 585413597
noncomputable def c2395tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc031330c4cff03ffc00ffc333c0fcf0000c0c0f03c3c0f3f0
noncomputable def c2395tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0fdf33f7cc3dc3cf7cf3dc00f7c03d003c433f10ffc70c3d
noncomputable def c2395tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c2395tll c2395tlr
noncomputable def c2395trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff20c03b3c32cfccb33f2f3ff43ffdf0ff433fdc3ff73032
noncomputable def c2395trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0303f0cffce0000c0c033f338f3ce30338f0ce33338cfce
noncomputable def c2395tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c2395trl c2395trr
noncomputable def c2395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197629) c2395tl c2395tr
noncomputable def c2395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 4 3 2 0x3c3300), c2395t⟩
theorem c2395tll_closed : every (GhostNGram.checkLocal c2395M c2395S 2) c2395tll.values = true := by
  decide +kernel
theorem c2395tlr_closed : every (GhostNGram.checkLocal c2395M c2395S 2) c2395tlr.values = true := by
  decide +kernel
theorem c2395tl_closed : every (GhostNGram.checkLocal c2395M c2395S 2) c2395tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c2395tll c2395tlr (by decide +kernel) c2395tll_closed c2395tlr_closed
theorem c2395trl_closed : every (GhostNGram.checkLocal c2395M c2395S 2) c2395trl.values = true := by
  decide +kernel
theorem c2395trr_closed : every (GhostNGram.checkLocal c2395M c2395S 2) c2395trr.values = true := by
  decide +kernel
theorem c2395tr_closed : every (GhostNGram.checkLocal c2395M c2395S 2) c2395tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c2395trl c2395trr (by decide +kernel) c2395trl_closed c2395trr_closed
theorem c2395t_closed : every (GhostNGram.checkLocal c2395M c2395S 2) c2395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197629) c2395tl c2395tr (by decide +kernel) c2395tl_closed c2395tr_closed
noncomputable def c2395 : VerifiedNonhalting4 := ⟨c2395M,
  GhostNGram.check_neverHalts c2395M c2395S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2395t_closed)⟩
noncomputable def c2396M : Machine 4 := unpackMachine4 777413597
noncomputable def c2396t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fccc0ce3c33b30320cff43ffd0c03b003d003c433f103ff00030303c0f0f0300c7c03d
noncomputable def c2396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c2396t⟩
theorem c2396t_closed : every (GhostNGram.checkLocal c2396M c2396S 2) c2396t.values = true := by
  decide +kernel
noncomputable def c2396 : VerifiedNonhalting4 := ⟨c2396M,
  GhostNGram.check_neverHalts c2396M c2396S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2396t_closed)⟩
noncomputable def c2397M : Machine 4 := unpackMachine4 841413597
noncomputable def c2397tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc7003d300c400f10cfc40ff00ffc0f0f0000c0c0f00cfc00ffc
noncomputable def c2397tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff380ff330338f0ce0cf38cffdcc0c833fd303f4c3fd03ff4300e
noncomputable def c2397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c2397tl c2397tr
noncomputable def c2397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c2397t⟩
theorem c2397tl_closed : every (GhostNGram.checkLocal c2397M c2397S 2) c2397tl.values = true := by
  decide +kernel
theorem c2397tr_closed : every (GhostNGram.checkLocal c2397M c2397S 2) c2397tr.values = true := by
  decide +kernel
theorem c2397t_closed : every (GhostNGram.checkLocal c2397M c2397S 2) c2397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c2397tl c2397tr (by decide +kernel) c2397tl_closed c2397tr_closed
noncomputable def c2397 : VerifiedNonhalting4 := ⟨c2397M,
  GhostNGram.check_neverHalts c2397M c2397S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2397t_closed)⟩
noncomputable def c2398M : Machine 4 := unpackMachine4 1033413597
noncomputable def c2398tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc7003d300c400f10cfc40ff00ffc0f0f0000c0c0f00cfc00ffc
noncomputable def c2398tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff380ff330338f0ce0cf38cffdcc0c833fd303f4c3fd03ff4300e
noncomputable def c2398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c2398tl c2398tr
noncomputable def c2398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c2398t⟩
theorem c2398tl_closed : every (GhostNGram.checkLocal c2398M c2398S 2) c2398tl.values = true := by
  decide +kernel
theorem c2398tr_closed : every (GhostNGram.checkLocal c2398M c2398S 2) c2398tr.values = true := by
  decide +kernel
theorem c2398t_closed : every (GhostNGram.checkLocal c2398M c2398S 2) c2398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c2398tl c2398tr (by decide +kernel) c2398tl_closed c2398tr_closed
noncomputable def c2398 : VerifiedNonhalting4 := ⟨c2398M,
  GhostNGram.check_neverHalts c2398M c2398S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2398t_closed)⟩
noncomputable def c2399M : Machine 4 := unpackMachine4 1097413597
noncomputable def c2399tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc7003d300c400f10cfc40ff00ffc0f0f0000c0c0f00cfc00ffc
noncomputable def c2399tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff380ff330338f0ce0cf38cffdcc0c833fd303f4c3fd03ff4300e
noncomputable def c2399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c2399tl c2399tr
noncomputable def c2399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c2399t⟩
theorem c2399tl_closed : every (GhostNGram.checkLocal c2399M c2399S 2) c2399tl.values = true := by
  decide +kernel
theorem c2399tr_closed : every (GhostNGram.checkLocal c2399M c2399S 2) c2399tr.values = true := by
  decide +kernel
theorem c2399t_closed : every (GhostNGram.checkLocal c2399M c2399S 2) c2399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c2399tl c2399tr (by decide +kernel) c2399tl_closed c2399tr_closed
noncomputable def c2399 : VerifiedNonhalting4 := ⟨c2399M,
  GhostNGram.check_neverHalts c2399M c2399S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2399t_closed)⟩
noncomputable def c2400M : Machine 4 := unpackMachine4 1161413597
noncomputable def c2400t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fccc0ce3c3380ff20cff730320c03b003d003c433f103ff00030303c0f0f0300c7c03d
noncomputable def c2400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c2400t⟩
theorem c2400t_closed : every (GhostNGram.checkLocal c2400M c2400S 2) c2400t.values = true := by
  decide +kernel
noncomputable def c2400 : VerifiedNonhalting4 := ⟨c2400M,
  GhostNGram.check_neverHalts c2400M c2400S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2400t_closed)⟩
noncomputable def c2401M : Machine 4 := unpackMachine4 1225413597
noncomputable def c2401t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff330338f0cecc0cbc03d0cff4300e0cfc4c031003c4f0f0000c0c0f003ff3003d
noncomputable def c2401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c2401t⟩
theorem c2401t_closed : every (GhostNGram.checkLocal c2401M c2401S 2) c2401t.values = true := by
  decide +kernel
noncomputable def c2401 : VerifiedNonhalting4 := ⟨c2401M,
  GhostNGram.check_neverHalts c2401M c2401S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2401t_closed)⟩
noncomputable def c2402M : Machine 4 := unpackMachine4 73437337
noncomputable def c2402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc30f0ce030fc0e30c8c0e033bcf1c3c4cf1c0c4030c0c000c03c403d
noncomputable def c2402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2402t⟩
theorem c2402t_closed : every (GhostNGram.checkLocal c2402M c2402S 1) c2402t.values = true := by
  decide +kernel
noncomputable def c2402 : VerifiedNonhalting4 := ⟨c2402M,
  GhostNGram.check_neverHalts c2402M c2402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2402t_closed)⟩
noncomputable def c2403M : Machine 4 := unpackMachine4 7945437217
noncomputable def c2403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0c3c30c0ce303bc0ec33803d33c7cf103c4030c0c3031c3c4c32
noncomputable def c2403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2403t⟩
theorem c2403t_closed : every (GhostNGram.checkLocal c2403M c2403S 1) c2403t.values = true := by
  decide +kernel
noncomputable def c2403 : VerifiedNonhalting4 := ⟨c2403M,
  GhostNGram.check_neverHalts c2403M c2403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2403t_closed)⟩
noncomputable def c2404M : Machine 4 := unpackMachine4 20745437217
noncomputable def c2404tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c43ff0300c433f0000c0c0f03c3c00ff0
noncomputable def c2404tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ff433fd03ff4c0fd03fc7003df00f4c3fd
noncomputable def c2404tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c2404tll c2404tlr
noncomputable def c2404trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0cc0c33c30c33ce0c038c0ce3c3383fce
noncomputable def c2404trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffcc3ff03ffcc0ff0ff0f003ff00fc03ff
noncomputable def c2404tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4035) c2404trl c2404trr
noncomputable def c2404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2404tl c2404tr
noncomputable def c2404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c2404t⟩
theorem c2404tll_closed : every (GhostNGram.checkLocal c2404M c2404S 2) c2404tll.values = true := by
  decide +kernel
theorem c2404tlr_closed : every (GhostNGram.checkLocal c2404M c2404S 2) c2404tlr.values = true := by
  decide +kernel
theorem c2404tl_closed : every (GhostNGram.checkLocal c2404M c2404S 2) c2404tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c2404tll c2404tlr (by decide +kernel) c2404tll_closed c2404tlr_closed
theorem c2404trl_closed : every (GhostNGram.checkLocal c2404M c2404S 2) c2404trl.values = true := by
  decide +kernel
theorem c2404trr_closed : every (GhostNGram.checkLocal c2404M c2404S 2) c2404trr.values = true := by
  decide +kernel
theorem c2404tr_closed : every (GhostNGram.checkLocal c2404M c2404S 2) c2404tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4035) c2404trl c2404trr (by decide +kernel) c2404trl_closed c2404trr_closed
theorem c2404t_closed : every (GhostNGram.checkLocal c2404M c2404S 2) c2404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2404tl c2404tr (by decide +kernel) c2404tl_closed c2404tr_closed
noncomputable def c2404 : VerifiedNonhalting4 := ⟨c2404M,
  GhostNGram.check_neverHalts c2404M c2404S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2404t_closed)⟩
noncomputable def c2405M : Machine 4 := unpackMachine4 393437237
noncomputable def c2405tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc30c03c3303f0c33c003f000c3000f0c03c33330000c0333003cc00cf0
noncomputable def c2405tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300f4c33d03fc4cff1c00f4ccf100fc4c0f1300c400f1033c4c3f1
noncomputable def c2405tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53004) c2405tll c2405tlr
noncomputable def c2405trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3033830ceccc383f0ecfc38300ecc038ccfd303f40cfdcc0c8330e
noncomputable def c2405trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0f33c30f30f3cc300f0cc0c30c30c33ce0f33b3cceccf3b30c3
noncomputable def c2405tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c2405trl c2405trr
noncomputable def c2405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c2405tl c2405tr
noncomputable def c2405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2405t⟩
theorem c2405tll_closed : every (GhostNGram.checkLocal c2405M c2405S 2) c2405tll.values = true := by
  decide +kernel
theorem c2405tlr_closed : every (GhostNGram.checkLocal c2405M c2405S 2) c2405tlr.values = true := by
  decide +kernel
theorem c2405tl_closed : every (GhostNGram.checkLocal c2405M c2405S 2) c2405tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53004) c2405tll c2405tlr (by decide +kernel) c2405tll_closed c2405tlr_closed
theorem c2405trl_closed : every (GhostNGram.checkLocal c2405M c2405S 2) c2405trl.values = true := by
  decide +kernel
theorem c2405trr_closed : every (GhostNGram.checkLocal c2405M c2405S 2) c2405trr.values = true := by
  decide +kernel
theorem c2405tr_closed : every (GhostNGram.checkLocal c2405M c2405S 2) c2405tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c2405trl c2405trr (by decide +kernel) c2405trl_closed c2405trr_closed
theorem c2405t_closed : every (GhostNGram.checkLocal c2405M c2405S 2) c2405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c2405tl c2405tr (by decide +kernel) c2405tl_closed c2405tr_closed
noncomputable def c2405 : VerifiedNonhalting4 := ⟨c2405M,
  GhostNGram.check_neverHalts c2405M c2405S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2405t_closed)⟩
noncomputable def c2406M : Machine 4 := unpackMachine4 393437257
noncomputable def c2406tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x739ced663a774000ac000002812b1ced663a774739cebe97a7740158ed663a774639ced663a774000acbe97a7742b1cebe97a77400005002facb0000000000018000000d66281807769d002facd0639cebe97a774
noncomputable def c2406tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x739ce05f4bee92b1cebeb31ee973bb4002fa5e50158e05f4bee9639ce05f4bee9a769200000b9d000acbeb31ea10000005f59895000000000328100000cc5032810159200000b9d2b3b4002fa5e5
noncomputable def c2406tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 4173419721523841) c2406tll c2406tlr
noncomputable def c2406trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x2b1dd002faa2e739dd002faa2e000ac00007916000050000060e00005d662860eed3b40000791673bb405f598f5015850000038273bb400017ee9739cebeb31ee963bb400017ee963bb405f598f5a768500000382
noncomputable def c2406trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x639ddbeb31d53739ddbeb31d53639dd05f4bd53739dd05f4bd532b1ddbeb31d53000ac00017d4bed3b400017d4b7769d00000a5e639dd05f59a46739dd05f59a4600000beb314030159d05f4bd53
noncomputable def c2406tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 23764154030662) c2406trl c2406trr
noncomputable def c2406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1752409985720041) c2406tl c2406tr
noncomputable def c2406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 4 5 0x2fa05f5900017beb3105f4bd662800000), (unpackWindows 15 4 5 0x7769d739dd639dd2b1dd0159ded3b473bb463bb4739ce639ce2b1ce0158e000ac0000500000), c2406t⟩
theorem c2406tll_closed : every (GhostNGram.checkLocal c2406M c2406S 3) c2406tll.values = true := by
  decide +kernel
theorem c2406tlr_closed : every (GhostNGram.checkLocal c2406M c2406S 3) c2406tlr.values = true := by
  decide +kernel
theorem c2406tl_closed : every (GhostNGram.checkLocal c2406M c2406S 3) c2406tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 4173419721523841) c2406tll c2406tlr (by decide +kernel) c2406tll_closed c2406tlr_closed
theorem c2406trl_closed : every (GhostNGram.checkLocal c2406M c2406S 3) c2406trl.values = true := by
  decide +kernel
theorem c2406trr_closed : every (GhostNGram.checkLocal c2406M c2406S 3) c2406trr.values = true := by
  decide +kernel
theorem c2406tr_closed : every (GhostNGram.checkLocal c2406M c2406S 3) c2406tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 23764154030662) c2406trl c2406trr (by decide +kernel) c2406trl_closed c2406trr_closed
theorem c2406t_closed : every (GhostNGram.checkLocal c2406M c2406S 3) c2406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1752409985720041) c2406tl c2406tr (by decide +kernel) c2406tl_closed c2406tr_closed
noncomputable def c2406 : VerifiedNonhalting4 := ⟨c2406M,
  GhostNGram.check_neverHalts c2406M c2406S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2406t_closed)⟩
noncomputable def c2407M : Machine 4 := unpackMachine4 393437277
noncomputable def c2407tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c333f3000c300f30000c03330cccc03f30
noncomputable def c2407tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc4ccf130fc4c0f133c30c031003c40cf1
noncomputable def c2407tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3852) c2407tlll c2407tllr
noncomputable def c2407tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c800f2c03c8cffd03ff70ffdcc0cb03fd333f403fd303f4c03d30cf4cf3d033f4c3fd
noncomputable def c2407tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196669) c2407tll c2407tlr
noncomputable def c2407trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc33b3f0e3033b330ecc038330e0fc3b3ff233fc83ff203fc803f2c0fc8c3f2c3fc8300e
noncomputable def c2407trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff0ccfc30ff0f33c300f0c33c303f0c3cc30c30f30c3cff3b33ce03f38cfce3030f3cc3
noncomputable def c2407tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212174) c2407trl c2407trr
noncomputable def c2407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199922) c2407tl c2407tr
noncomputable def c2407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2407t⟩
theorem c2407tlll_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407tlll.values = true := by
  decide +kernel
theorem c2407tllr_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407tllr.values = true := by
  decide +kernel
theorem c2407tll_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3852) c2407tlll c2407tllr (by decide +kernel) c2407tlll_closed c2407tllr_closed
theorem c2407tlr_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407tlr.values = true := by
  decide +kernel
theorem c2407tl_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196669) c2407tll c2407tlr (by decide +kernel) c2407tll_closed c2407tlr_closed
theorem c2407trl_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407trl.values = true := by
  decide +kernel
theorem c2407trr_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407trr.values = true := by
  decide +kernel
theorem c2407tr_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212174) c2407trl c2407trr (by decide +kernel) c2407trl_closed c2407trr_closed
theorem c2407t_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199922) c2407tl c2407tr (by decide +kernel) c2407tl_closed c2407tr_closed
noncomputable def c2407 : VerifiedNonhalting4 := ⟨c2407M,
  GhostNGram.check_neverHalts c2407M c2407S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2407t_closed)⟩
noncomputable def c2408M : Machine 4 := unpackMachine4 393437297
noncomputable def c2408tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x575d31e6d388f4015d74c65e2e23d01d75d31978b88f4000574c79b4e23d00000531978b88f400000000000000c00000001e6d32030000000500065e6cc0015d31978b88f40
noncomputable def c2408tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x75d74c79b4de4210015d31e6d37908415d74c79b4de4210575d31978b790843215a100065e6d60000531978b7908400574c65e2de4211d75d31978b79084
noncomputable def c2408tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2122834927009959744) c2408tlll c2408tllr
noncomputable def c2408tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x575e2e23dd315a15940000006474000531979b4e12100000578b88f74c4000000065e6d315856856000000140400000000000c5010000006d32031404014c5000000191d
noncomputable def c2408tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x74c85600065e2db5d75d75b4e23dd3114c85600065e2db4015d75b4e23dd3115d75d78b88f74c5d75d75e2e23dd3100015d6d388f74c4575d75b4e23dd31
noncomputable def c2408tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 6147774011923761) c2408tlrl c2408tlrr
noncomputable def c2408tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 91259465106689) c2408tll c2408tlr
noncomputable def c2408trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x14000000c0e75d74c65e6d38624014c140000007025a15850000001c09d75d30065e2e18974c85601979b4e14015d30065e2e18915d74c01978b8624575d31979b4e189
noncomputable def c2408trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x75d75d65e2e230f8015d75978b88c3e15d75d65e2e230f9d74c8400197962e00014c000007505a15a15800001d41615d32100065e58b8000575978b88c3e
noncomputable def c2408trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1505070550030) c2408trll c2408trlr
noncomputable def c2408trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x14c84065e2de5b00000065e6d3200c000530000065e53856856000019794dd74c84065e6d64e15d75d79b4e230f9d75d75e6d388c3e00532101979b5938c85684000001666
noncomputable def c2408trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x75d31065e6d389edd74c40065e2e27b15d31065e6d389ec014c40065e2e27b75d32101978b796c574c85979b4de5b75d32165e6d3796c574c40065e2e27b
noncomputable def c2408trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 393159246400904795) c2408trrl c2408trrr
noncomputable def c2408tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 6147775070243902) c2408trl c2408trr
noncomputable def c2408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2103767615435858297) c2408tl c2408tr
noncomputable def c2408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 4 6 0x79b4e265e2e200065e01979b00001965e6d301978b79b4c8000000), (unpackWindows 16 4 6 0x3215a175d32115d32100532175d75d15d75d00575d00015d85685674c85675d74c15d74c00574c00014c000005000000), c2408t⟩
theorem c2408tlll_closed : every (GhostNGram.checkLocal c2408M c2408S 3) c2408tlll.values = true := by
  decide +kernel
theorem c2408tllr_closed : every (GhostNGram.checkLocal c2408M c2408S 3) c2408tllr.values = true := by
  decide +kernel
theorem c2408tll_closed : every (GhostNGram.checkLocal c2408M c2408S 3) c2408tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2122834927009959744) c2408tlll c2408tllr (by decide +kernel) c2408tlll_closed c2408tllr_closed
theorem c2408tlrl_closed : every (GhostNGram.checkLocal c2408M c2408S 3) c2408tlrl.values = true := by
  decide +kernel
theorem c2408tlrr_closed : every (GhostNGram.checkLocal c2408M c2408S 3) c2408tlrr.values = true := by
  decide +kernel
theorem c2408tlr_closed : every (GhostNGram.checkLocal c2408M c2408S 3) c2408tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 6147774011923761) c2408tlrl c2408tlrr (by decide +kernel) c2408tlrl_closed c2408tlrr_closed
theorem c2408tl_closed : every (GhostNGram.checkLocal c2408M c2408S 3) c2408tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 91259465106689) c2408tll c2408tlr (by decide +kernel) c2408tll_closed c2408tlr_closed
theorem c2408trll_closed : every (GhostNGram.checkLocal c2408M c2408S 3) c2408trll.values = true := by
  decide +kernel
theorem c2408trlr_closed : every (GhostNGram.checkLocal c2408M c2408S 3) c2408trlr.values = true := by
  decide +kernel
theorem c2408trl_closed : every (GhostNGram.checkLocal c2408M c2408S 3) c2408trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1505070550030) c2408trll c2408trlr (by decide +kernel) c2408trll_closed c2408trlr_closed
theorem c2408trrl_closed : every (GhostNGram.checkLocal c2408M c2408S 3) c2408trrl.values = true := by
  decide +kernel
theorem c2408trrr_closed : every (GhostNGram.checkLocal c2408M c2408S 3) c2408trrr.values = true := by
  decide +kernel
theorem c2408trr_closed : every (GhostNGram.checkLocal c2408M c2408S 3) c2408trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 393159246400904795) c2408trrl c2408trrr (by decide +kernel) c2408trrl_closed c2408trrr_closed
theorem c2408tr_closed : every (GhostNGram.checkLocal c2408M c2408S 3) c2408tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 6147775070243902) c2408trl c2408trr (by decide +kernel) c2408trl_closed c2408trr_closed
theorem c2408t_closed : every (GhostNGram.checkLocal c2408M c2408S 3) c2408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2103767615435858297) c2408tl c2408tr (by decide +kernel) c2408tl_closed c2408tr_closed
noncomputable def c2408 : VerifiedNonhalting4 := ⟨c2408M,
  GhostNGram.check_neverHalts c2408M c2408S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2408t_closed)⟩
noncomputable def c2409M : Machine 4 := unpackMachine4 393437337
noncomputable def c2409tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f30cccc00f300fcc33c30000c00c300f0c03330
noncomputable def c2409tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f130cc4cf31003c4c03130c300f0c33c30cc31
noncomputable def c2409tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 780) c2409tlll c2409tllr
noncomputable def c2409tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33dc30f4cc3dc0cf7003d333c4c3f133fc4c03d
noncomputable def c2409tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3fdc33f4ccfdc0ff4c0fd33cf400fdc03f40cfd
noncomputable def c2409tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200509) c2409tlrl c2409tlrr
noncomputable def c2409tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c2409tll c2409tlr
noncomputable def c2409trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff2cc3cb3cf2ccfcb333233ff73032cf0cb3f32
noncomputable def c2409trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330ce0fc3b3f0e30338330ecc0383c0ecf03b330e
noncomputable def c2409trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2409trll c2409trlr
noncomputable def c2409trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccc33030c30c3cc30ccfcecf338c3ceccf3b3fce
noncomputable def c2409trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff0ccfc30ff0c33c3cf30c03c330f0f33c3
noncomputable def c2409trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15555) c2409trrl c2409trrr
noncomputable def c2409tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52430) c2409trl c2409trr
noncomputable def c2409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200701) c2409tl c2409tr
noncomputable def c2409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2409t⟩
theorem c2409tlll_closed : every (GhostNGram.checkLocal c2409M c2409S 2) c2409tlll.values = true := by
  decide +kernel
theorem c2409tllr_closed : every (GhostNGram.checkLocal c2409M c2409S 2) c2409tllr.values = true := by
  decide +kernel
theorem c2409tll_closed : every (GhostNGram.checkLocal c2409M c2409S 2) c2409tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 780) c2409tlll c2409tllr (by decide +kernel) c2409tlll_closed c2409tllr_closed
theorem c2409tlrl_closed : every (GhostNGram.checkLocal c2409M c2409S 2) c2409tlrl.values = true := by
  decide +kernel
theorem c2409tlrr_closed : every (GhostNGram.checkLocal c2409M c2409S 2) c2409tlrr.values = true := by
  decide +kernel
theorem c2409tlr_closed : every (GhostNGram.checkLocal c2409M c2409S 2) c2409tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200509) c2409tlrl c2409tlrr (by decide +kernel) c2409tlrl_closed c2409tlrr_closed
theorem c2409tl_closed : every (GhostNGram.checkLocal c2409M c2409S 2) c2409tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c2409tll c2409tlr (by decide +kernel) c2409tll_closed c2409tlr_closed
theorem c2409trll_closed : every (GhostNGram.checkLocal c2409M c2409S 2) c2409trll.values = true := by
  decide +kernel
theorem c2409trlr_closed : every (GhostNGram.checkLocal c2409M c2409S 2) c2409trlr.values = true := by
  decide +kernel
theorem c2409trl_closed : every (GhostNGram.checkLocal c2409M c2409S 2) c2409trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2409trll c2409trlr (by decide +kernel) c2409trll_closed c2409trlr_closed
theorem c2409trrl_closed : every (GhostNGram.checkLocal c2409M c2409S 2) c2409trrl.values = true := by
  decide +kernel
theorem c2409trrr_closed : every (GhostNGram.checkLocal c2409M c2409S 2) c2409trrr.values = true := by
  decide +kernel
theorem c2409trr_closed : every (GhostNGram.checkLocal c2409M c2409S 2) c2409trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15555) c2409trrl c2409trrr (by decide +kernel) c2409trrl_closed c2409trrr_closed
theorem c2409tr_closed : every (GhostNGram.checkLocal c2409M c2409S 2) c2409tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52430) c2409trl c2409trr (by decide +kernel) c2409trl_closed c2409trr_closed
theorem c2409t_closed : every (GhostNGram.checkLocal c2409M c2409S 2) c2409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200701) c2409tl c2409tr (by decide +kernel) c2409tl_closed c2409tr_closed
noncomputable def c2409 : VerifiedNonhalting4 := ⟨c2409M,
  GhostNGram.check_neverHalts c2409M c2409S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2409t_closed)⟩
noncomputable def c2410M : Machine 4 := unpackMachine4 393437357
noncomputable def c2410tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c43c3103c30cf0c300c40f3000c303330000c00330cccc0c30c
noncomputable def c2410tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33cf40cfd00cf4c33d03cf4c3f1c00f40cf1003c4c0f1333c4c03d
noncomputable def c2410tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212017) c2410tll c2410tlr
noncomputable def c2410trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc38c0ce0cc3b330e0fc38ff320c038f332cc0c833320fccb300e
noncomputable def c2410trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0f33c30f30f3cc300f0c30c3cc30f3cce033383cce3030c0cc3
noncomputable def c2410tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c2410trl c2410trr
noncomputable def c2410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c2410tl c2410tr
noncomputable def c2410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2410t⟩
theorem c2410tll_closed : every (GhostNGram.checkLocal c2410M c2410S 2) c2410tll.values = true := by
  decide +kernel
theorem c2410tlr_closed : every (GhostNGram.checkLocal c2410M c2410S 2) c2410tlr.values = true := by
  decide +kernel
theorem c2410tl_closed : every (GhostNGram.checkLocal c2410M c2410S 2) c2410tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212017) c2410tll c2410tlr (by decide +kernel) c2410tll_closed c2410tlr_closed
theorem c2410trl_closed : every (GhostNGram.checkLocal c2410M c2410S 2) c2410trl.values = true := by
  decide +kernel
theorem c2410trr_closed : every (GhostNGram.checkLocal c2410M c2410S 2) c2410trr.values = true := by
  decide +kernel
theorem c2410tr_closed : every (GhostNGram.checkLocal c2410M c2410S 2) c2410tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c2410trl c2410trr (by decide +kernel) c2410trl_closed c2410trr_closed
theorem c2410t_closed : every (GhostNGram.checkLocal c2410M c2410S 2) c2410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c2410tl c2410tr (by decide +kernel) c2410tl_closed c2410tr_closed
noncomputable def c2410 : VerifiedNonhalting4 := ⟨c2410M,
  GhostNGram.check_neverHalts c2410M c2410S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2410t_closed)⟩
noncomputable def c2411M : Machine 4 := unpackMachine4 393437377
noncomputable def c2411tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c333f3000c30c30ccccc00f30000c003300ccc03f30
noncomputable def c2411tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc40cf1333c4c3f133cc400f1300c4cc3130cc4c0f1
noncomputable def c2411tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53004) c2411tlll c2411tllr
noncomputable def c2411tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03f4c33dc3cf4cf3dc30f4cc3dc00f4c03d030f7033d
noncomputable def c2411tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc32c3ff4cffdcc0cb03fd033f70cfd333f4c3fd
noncomputable def c2411tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2411tlrl c2411tlrr
noncomputable def c2411tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c2411tll c2411tlr
noncomputable def c2411trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffc803f2ccfc80ff2003cb30f2cf0cb3332cfccb3cf2
noncomputable def c2411trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ce0fc3b3f0e00338330ecc0383c0ecf03b330e
noncomputable def c2411trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2411trll c2411trlr
noncomputable def c2411trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc30c00c33030c30c3ccf38cfce3333b3cce30f3b3fce
noncomputable def c2411trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fc3ccf0ccfc30ff0cc3c30f30f3cc300f0c33c3
noncomputable def c2411trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52419) c2411trrl c2411trrr
noncomputable def c2411tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c2411trl c2411trr
noncomputable def c2411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c2411tl c2411tr
noncomputable def c2411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2411t⟩
theorem c2411tlll_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411tlll.values = true := by
  decide +kernel
theorem c2411tllr_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411tllr.values = true := by
  decide +kernel
theorem c2411tll_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53004) c2411tlll c2411tllr (by decide +kernel) c2411tlll_closed c2411tllr_closed
theorem c2411tlrl_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411tlrl.values = true := by
  decide +kernel
theorem c2411tlrr_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411tlrr.values = true := by
  decide +kernel
theorem c2411tlr_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2411tlrl c2411tlrr (by decide +kernel) c2411tlrl_closed c2411tlrr_closed
theorem c2411tl_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c2411tll c2411tlr (by decide +kernel) c2411tll_closed c2411tlr_closed
theorem c2411trll_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411trll.values = true := by
  decide +kernel
theorem c2411trlr_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411trlr.values = true := by
  decide +kernel
theorem c2411trl_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2411trll c2411trlr (by decide +kernel) c2411trll_closed c2411trlr_closed
theorem c2411trrl_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411trrl.values = true := by
  decide +kernel
theorem c2411trrr_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411trrr.values = true := by
  decide +kernel
theorem c2411trr_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52419) c2411trrl c2411trrr (by decide +kernel) c2411trrl_closed c2411trrr_closed
theorem c2411tr_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c2411trl c2411trr (by decide +kernel) c2411trl_closed c2411trr_closed
theorem c2411t_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c2411tl c2411tr (by decide +kernel) c2411tl_closed c2411tr_closed
noncomputable def c2411 : VerifiedNonhalting4 := ⟨c2411M,
  GhostNGram.check_neverHalts c2411M c2411S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2411t_closed)⟩
noncomputable def c2412M : Machine 4 := unpackMachine4 393437397
noncomputable def c2412tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c30000c30030030c03cc03f30000c03330cccc33f30
noncomputable def c2412tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf1003c4c0f1033c4c33133c30c031330c4cf31
noncomputable def c2412tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3852) c2412tlll c2412tllr
noncomputable def c2412tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03f4c33dc3cf4cf3dc30f4cc3d33fc7003d300f7033d
noncomputable def c2412tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c32c3ff4cffdcc0cb03fd033f70cfd333f4c3fd
noncomputable def c2412tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2412tlrl c2412tlrr
noncomputable def c2412tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c2412tll c2412tlr
noncomputable def c2412trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3b300e0f03b3c0eccfcb3ff2cfccb30f2cf3c8300e
noncomputable def c2412trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcecf338c3ceccf3b30ce0fc3b3f0e30338ccce
noncomputable def c2412trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209678) c2412trll c2412trlr
noncomputable def c2412trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330c3cf00cc0c30c30c0c030000c3003cc00c3c03
noncomputable def c2412trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fc3ccf0ccfc30ff0cc3c30f30f3cc300f0c33c3
noncomputable def c2412trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52419) c2412trrl c2412trrr
noncomputable def c2412tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212942) c2412trl c2412trr
noncomputable def c2412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c2412tl c2412tr
noncomputable def c2412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2412t⟩
theorem c2412tlll_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412tlll.values = true := by
  decide +kernel
theorem c2412tllr_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412tllr.values = true := by
  decide +kernel
theorem c2412tll_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3852) c2412tlll c2412tllr (by decide +kernel) c2412tlll_closed c2412tllr_closed
theorem c2412tlrl_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412tlrl.values = true := by
  decide +kernel
theorem c2412tlrr_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412tlrr.values = true := by
  decide +kernel
theorem c2412tlr_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2412tlrl c2412tlrr (by decide +kernel) c2412tlrl_closed c2412tlrr_closed
theorem c2412tl_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c2412tll c2412tlr (by decide +kernel) c2412tll_closed c2412tlr_closed
theorem c2412trll_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412trll.values = true := by
  decide +kernel
theorem c2412trlr_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412trlr.values = true := by
  decide +kernel
theorem c2412trl_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209678) c2412trll c2412trlr (by decide +kernel) c2412trll_closed c2412trlr_closed
theorem c2412trrl_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412trrl.values = true := by
  decide +kernel
theorem c2412trrr_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412trrr.values = true := by
  decide +kernel
theorem c2412trr_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52419) c2412trrl c2412trrr (by decide +kernel) c2412trrl_closed c2412trrr_closed
theorem c2412tr_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212942) c2412trl c2412trr (by decide +kernel) c2412trl_closed c2412trr_closed
theorem c2412t_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c2412tl c2412tr (by decide +kernel) c2412tl_closed c2412tr_closed
noncomputable def c2412 : VerifiedNonhalting4 := ⟨c2412M,
  GhostNGram.check_neverHalts c2412M c2412S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2412t_closed)⟩
noncomputable def c2413M : Machine 4 := unpackMachine4 393437437
noncomputable def c2413tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf0c33c0ffc033f0ccfc33ff00f3c030f0cc3c33330000c0333003cc33cf0
noncomputable def c2413tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf3d303f4c03d33fc7003d30cf40cf1333c400f133cf0c031303c4c3f1
noncomputable def c2413tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3900) c2413tll c2413tlr
noncomputable def c2413trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3033b30ce0fc38330eccc3b3f0e0c038cffdcc0c8c3fd333f403fd03ff7300e
noncomputable def c2413trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fc3cff0f33c300f0c33c303f0f30c30f30cc0c3ccf3b3fce0c30f3cc3
noncomputable def c2413tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212174) c2413trl c2413trr
noncomputable def c2413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c2413tl c2413tr
noncomputable def c2413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2413t⟩
theorem c2413tll_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413tll.values = true := by
  decide +kernel
theorem c2413tlr_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413tlr.values = true := by
  decide +kernel
theorem c2413tl_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3900) c2413tll c2413tlr (by decide +kernel) c2413tll_closed c2413tlr_closed
theorem c2413trl_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413trl.values = true := by
  decide +kernel
theorem c2413trr_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413trr.values = true := by
  decide +kernel
theorem c2413tr_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212174) c2413trl c2413trr (by decide +kernel) c2413trl_closed c2413trr_closed
theorem c2413t_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c2413tl c2413tr (by decide +kernel) c2413tl_closed c2413tr_closed
noncomputable def c2413 : VerifiedNonhalting4 := ⟨c2413M,
  GhostNGram.check_neverHalts c2413M c2413S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2413t_closed)⟩
noncomputable def c2414M : Machine 4 := unpackMachine4 393437457
noncomputable def c2414tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x7bdefd663a7f4000ac000002812b1efd663a7f47bdefbe97a7f40158fd663a7f463defd663a7f4000acbe97a7f42b1efbe97a7f400005002facb0000000000018000000d66281807f69d002facd063defbe97a7f4
noncomputable def c2414tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x7bdef05f4bee92b1efbeb31ee97bfb4002fa5e50158f05f4bee963def05f4bee9a769200000b9d000acbeb31ea10000005f59895000000000328100000cc5032810159200000b9d2b3b4002fa5e5
noncomputable def c2414tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 4173419721523841) c2414tll c2414tlr
noncomputable def c2414trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x2b1fd002faa2e7bdfd002faa2e000ac00007916000050000060e00005d662860eed3b4000079167bfb405f598f501585000003827bfb400017ee97bdefbeb31ee963fb400017ee963fb405f598f5a768500000382
noncomputable def c2414trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x63dfdbeb31d537bdfdbeb31d5363dfd05f4bd537bdfd05f4bd532b1fdbeb31d53000ac00017d4bed3b400017d4b7f69d00000a5e63dfd05f59a467bdfd05f59a4600000beb314030159d05f4bd53
noncomputable def c2414tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 23764154030662) c2414trl c2414trr
noncomputable def c2414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1756949766151913) c2414tl c2414tr
noncomputable def c2414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 4 5 0x2fa05f5900017beb3105f4bd662800000), (unpackWindows 15 4 5 0x7f69d7bdfd63dfd2b1fd0159ded3b47bfb463fb47bdef63def2b1ef0158f000ac0000500000), c2414t⟩
theorem c2414tll_closed : every (GhostNGram.checkLocal c2414M c2414S 3) c2414tll.values = true := by
  decide +kernel
theorem c2414tlr_closed : every (GhostNGram.checkLocal c2414M c2414S 3) c2414tlr.values = true := by
  decide +kernel
theorem c2414tl_closed : every (GhostNGram.checkLocal c2414M c2414S 3) c2414tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 4173419721523841) c2414tll c2414tlr (by decide +kernel) c2414tll_closed c2414tlr_closed
theorem c2414trl_closed : every (GhostNGram.checkLocal c2414M c2414S 3) c2414trl.values = true := by
  decide +kernel
theorem c2414trr_closed : every (GhostNGram.checkLocal c2414M c2414S 3) c2414trr.values = true := by
  decide +kernel
theorem c2414tr_closed : every (GhostNGram.checkLocal c2414M c2414S 3) c2414tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 23764154030662) c2414trl c2414trr (by decide +kernel) c2414trl_closed c2414trr_closed
theorem c2414t_closed : every (GhostNGram.checkLocal c2414M c2414S 3) c2414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1756949766151913) c2414tl c2414tr (by decide +kernel) c2414tl_closed c2414tr_closed
noncomputable def c2414 : VerifiedNonhalting4 := ⟨c2414M,
  GhostNGram.check_neverHalts c2414M c2414S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2414t_closed)⟩
noncomputable def c2415M : Machine 4 := unpackMachine4 393437477
noncomputable def c2415tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cf33f3000cf00f30000c03330cccc03f30
noncomputable def c2415tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc4ccf130fc4c0f133cf0c031003c40cf1
noncomputable def c2415tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3900) c2415tlll c2415tllr
noncomputable def c2415tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33f4c0fd033f400fd300f4c33d33cf700fd
noncomputable def c2415tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c8cffdcc0c80ffd00ff703fd30ff70ffd
noncomputable def c2415tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c2415tlrl c2415tlrr
noncomputable def c2415tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196669) c2415tll c2415tlr
noncomputable def c2415trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc03b3ff20c03b33f20f3cb3cf20cfc83ff2
noncomputable def c2415trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f3b3cce00f38c0ceccc383f0ecfc3b30ce
noncomputable def c2415trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c2415trll c2415trlr
noncomputable def c2415trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff0ccfc30ff0f33c330f0c33c303f0f3cc3cc30c3cc33030c0fce33f3b3fce0c30c03c3
noncomputable def c2415tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c2415trl c2415trr
noncomputable def c2415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c2415tl c2415tr
noncomputable def c2415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2415t⟩
theorem c2415tlll_closed : every (GhostNGram.checkLocal c2415M c2415S 2) c2415tlll.values = true := by
  decide +kernel
theorem c2415tllr_closed : every (GhostNGram.checkLocal c2415M c2415S 2) c2415tllr.values = true := by
  decide +kernel
theorem c2415tll_closed : every (GhostNGram.checkLocal c2415M c2415S 2) c2415tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3900) c2415tlll c2415tllr (by decide +kernel) c2415tlll_closed c2415tllr_closed
theorem c2415tlrl_closed : every (GhostNGram.checkLocal c2415M c2415S 2) c2415tlrl.values = true := by
  decide +kernel
theorem c2415tlrr_closed : every (GhostNGram.checkLocal c2415M c2415S 2) c2415tlrr.values = true := by
  decide +kernel
theorem c2415tlr_closed : every (GhostNGram.checkLocal c2415M c2415S 2) c2415tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c2415tlrl c2415tlrr (by decide +kernel) c2415tlrl_closed c2415tlrr_closed
theorem c2415tl_closed : every (GhostNGram.checkLocal c2415M c2415S 2) c2415tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196669) c2415tll c2415tlr (by decide +kernel) c2415tll_closed c2415tlr_closed
theorem c2415trll_closed : every (GhostNGram.checkLocal c2415M c2415S 2) c2415trll.values = true := by
  decide +kernel
theorem c2415trlr_closed : every (GhostNGram.checkLocal c2415M c2415S 2) c2415trlr.values = true := by
  decide +kernel
theorem c2415trl_closed : every (GhostNGram.checkLocal c2415M c2415S 2) c2415trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c2415trll c2415trlr (by decide +kernel) c2415trll_closed c2415trlr_closed
theorem c2415trr_closed : every (GhostNGram.checkLocal c2415M c2415S 2) c2415trr.values = true := by
  decide +kernel
theorem c2415tr_closed : every (GhostNGram.checkLocal c2415M c2415S 2) c2415tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c2415trl c2415trr (by decide +kernel) c2415trl_closed c2415trr_closed
theorem c2415t_closed : every (GhostNGram.checkLocal c2415M c2415S 2) c2415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c2415tl c2415tr (by decide +kernel) c2415tl_closed c2415tr_closed
noncomputable def c2415 : VerifiedNonhalting4 := ⟨c2415M,
  GhostNGram.check_neverHalts c2415M c2415S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2415t_closed)⟩
noncomputable def c2416M : Machine 4 := unpackMachine4 393437497
noncomputable def c2416tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03130cf00f3c33cf00f30000c03330cccc0033c
noncomputable def c2416tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfd300f4c33d33cf4c3f1303c40cf1333c7003d
noncomputable def c2416tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2416tll c2416tlr
noncomputable def c2416trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330ce0fc3b3f0e30338330ecc0c8300ecc03b330e
noncomputable def c2416trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf0c03c30cf0c3cc33030c30c3cc30f3cc3
noncomputable def c2416tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212174) c2416trl c2416trr
noncomputable def c2416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c2416tl c2416tr
noncomputable def c2416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2416t⟩
theorem c2416tll_closed : every (GhostNGram.checkLocal c2416M c2416S 2) c2416tll.values = true := by
  decide +kernel
theorem c2416tlr_closed : every (GhostNGram.checkLocal c2416M c2416S 2) c2416tlr.values = true := by
  decide +kernel
theorem c2416tl_closed : every (GhostNGram.checkLocal c2416M c2416S 2) c2416tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2416tll c2416tlr (by decide +kernel) c2416tll_closed c2416tlr_closed
theorem c2416trl_closed : every (GhostNGram.checkLocal c2416M c2416S 2) c2416trl.values = true := by
  decide +kernel
theorem c2416trr_closed : every (GhostNGram.checkLocal c2416M c2416S 2) c2416trr.values = true := by
  decide +kernel
theorem c2416tr_closed : every (GhostNGram.checkLocal c2416M c2416S 2) c2416tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212174) c2416trl c2416trr (by decide +kernel) c2416trl_closed c2416trr_closed
theorem c2416t_closed : every (GhostNGram.checkLocal c2416M c2416S 2) c2416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c2416tl c2416tr (by decide +kernel) c2416tl_closed c2416tr_closed
noncomputable def c2416 : VerifiedNonhalting4 := ⟨c2416M,
  GhostNGram.check_neverHalts c2416M c2416S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2416t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168
