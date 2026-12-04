import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c2523M : Machine 4 := unpackMachine4 7689581217
noncomputable def c2523tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c733103c70f13cc3f3000c0330ccc3031
noncomputable def c2523tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdccf40fdc3f7ff10fc73f13fc703d
noncomputable def c2523tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2523tll c2523tlr
noncomputable def c2523trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf038cf23fc8c0efff4c320ff73fd3ff4f32
noncomputable def c2523trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3cfcefc38ccef33bfce
noncomputable def c2523tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c2523trl c2523trr
noncomputable def c2523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2523tl c2523tr
noncomputable def c2523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2523t⟩
theorem c2523tll_closed : every (GhostNGram.checkLocal c2523M c2523S 1) c2523tll.values = true := by
  decide +kernel
theorem c2523tlr_closed : every (GhostNGram.checkLocal c2523M c2523S 1) c2523tlr.values = true := by
  decide +kernel
theorem c2523tl_closed : every (GhostNGram.checkLocal c2523M c2523S 1) c2523tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2523tll c2523tlr (by decide +kernel) c2523tll_closed c2523tlr_closed
theorem c2523trl_closed : every (GhostNGram.checkLocal c2523M c2523S 1) c2523trl.values = true := by
  decide +kernel
theorem c2523trr_closed : every (GhostNGram.checkLocal c2523M c2523S 1) c2523trr.values = true := by
  decide +kernel
theorem c2523tr_closed : every (GhostNGram.checkLocal c2523M c2523S 1) c2523tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c2523trl c2523trr (by decide +kernel) c2523trl_closed c2523trr_closed
theorem c2523t_closed : every (GhostNGram.checkLocal c2523M c2523S 1) c2523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2523tl c2523tr (by decide +kernel) c2523tl_closed c2523tr_closed
noncomputable def c2523 : VerifiedNonhalting4 := ⟨c2523M,
  GhostNGram.check_neverHalts c2523M c2523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2523t_closed)⟩
noncomputable def c2524M : Machine 4 := unpackMachine4 7817589217
noncomputable def c2524t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc33033c0ff2cc0c803f20c0380cfd00ff4c031000c03330003c40ffd
noncomputable def c2524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c2524t⟩
theorem c2524t_closed : every (GhostNGram.checkLocal c2524M c2524S 2) c2524t.values = true := by
  decide +kernel
noncomputable def c2524 : VerifiedNonhalting4 := ⟨c2524M,
  GhostNGram.check_neverHalts c2524M c2524S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2524t_closed)⟩
noncomputable def c2525M : Machine 4 := unpackMachine4 7881589217
noncomputable def c2525t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f0cc0cf00fc8300e00f3800fd033f4c031000c03330003c73032
noncomputable def c2525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0x3300), c2525t⟩
theorem c2525t_closed : every (GhostNGram.checkLocal c2525M c2525S 2) c2525t.values = true := by
  decide +kernel
noncomputable def c2525 : VerifiedNonhalting4 := ⟨c2525M,
  GhostNGram.check_neverHalts c2525M c2525S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2525t_closed)⟩
noncomputable def c2526M : Machine 4 := unpackMachine4 7945589217
noncomputable def c2526tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf1333c4c031003c4c0f103cc03f30000c03330cccc33f30
noncomputable def c2526tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330320c3c8ccfd30ff4cffd33cf4c0fd33fc4c03d30cf40cfd
noncomputable def c2526tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c2526tll c2526tlr
noncomputable def c2526trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330eccc3b3ff20c03b300e0cfcb33f20f3cb3cf200fc83ff2
noncomputable def c2526trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcf33f3cc0cf00f3cc3cfccf3b3fcecfc3b30cecf3380fc3
noncomputable def c2526tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c2526trl c2526trr
noncomputable def c2526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c2526tl c2526tr
noncomputable def c2526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2526t⟩
theorem c2526tll_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526tll.values = true := by
  decide +kernel
theorem c2526tlr_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526tlr.values = true := by
  decide +kernel
theorem c2526tl_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c2526tll c2526tlr (by decide +kernel) c2526tll_closed c2526tlr_closed
theorem c2526trl_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526trl.values = true := by
  decide +kernel
theorem c2526trr_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526trr.values = true := by
  decide +kernel
theorem c2526tr_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c2526trl c2526trr (by decide +kernel) c2526trl_closed c2526trr_closed
theorem c2526t_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c2526tl c2526tr (by decide +kernel) c2526tl_closed c2526tr_closed
noncomputable def c2526 : VerifiedNonhalting4 := ⟨c2526M,
  GhostNGram.check_neverHalts c2526M c2526S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2526t_closed)⟩
noncomputable def c2527M : Machine 4 := unpackMachine4 8073589217
noncomputable def c2527tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf1333c4c031003c4c0f103cc03f30000c03330cccc33f30
noncomputable def c2527tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330320c3c8ccfd30ff4cffd33cf4c0fd33fc4c03d30cf40cfd
noncomputable def c2527tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c2527tll c2527tlr
noncomputable def c2527trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330eccc3b3ff20c03b300e0cfcb33f20f3cb3cf200fc83ff2
noncomputable def c2527trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcf33f3cc0cf00f3cc3cfccf3b3fcecfc3b30cecf3380fc3
noncomputable def c2527tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c2527trl c2527trr
noncomputable def c2527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c2527tl c2527tr
noncomputable def c2527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2527t⟩
theorem c2527tll_closed : every (GhostNGram.checkLocal c2527M c2527S 2) c2527tll.values = true := by
  decide +kernel
theorem c2527tlr_closed : every (GhostNGram.checkLocal c2527M c2527S 2) c2527tlr.values = true := by
  decide +kernel
theorem c2527tl_closed : every (GhostNGram.checkLocal c2527M c2527S 2) c2527tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c2527tll c2527tlr (by decide +kernel) c2527tll_closed c2527tlr_closed
theorem c2527trl_closed : every (GhostNGram.checkLocal c2527M c2527S 2) c2527trl.values = true := by
  decide +kernel
theorem c2527trr_closed : every (GhostNGram.checkLocal c2527M c2527S 2) c2527trr.values = true := by
  decide +kernel
theorem c2527tr_closed : every (GhostNGram.checkLocal c2527M c2527S 2) c2527tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c2527trl c2527trr (by decide +kernel) c2527trl_closed c2527trr_closed
theorem c2527t_closed : every (GhostNGram.checkLocal c2527M c2527S 2) c2527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c2527tl c2527tr (by decide +kernel) c2527tl_closed c2527tr_closed
noncomputable def c2527 : VerifiedNonhalting4 := ⟨c2527M,
  GhostNGram.check_neverHalts c2527M c2527S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2527t_closed)⟩
noncomputable def c2528M : Machine 4 := unpackMachine4 8137589217
noncomputable def c2528tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c4ccf103cc400f1303c43f30cfcc33330000c0333003cc0c031
noncomputable def c2528tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330320c3c8ccfd30ff4cffd33cf4c0fd33fc4c03d30cf40cfd
noncomputable def c2528tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c2528tll c2528tlr
noncomputable def c2528trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330eccc3b3ff20c03b300e0cfcb33f20f3cb3cf200fc83ff2
noncomputable def c2528trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcf33f3cc0cf00f3cc3cfccf3b3fcecfc3b30cecf3380fc3
noncomputable def c2528tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c2528trl c2528trr
noncomputable def c2528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c2528tl c2528tr
noncomputable def c2528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2528t⟩
theorem c2528tll_closed : every (GhostNGram.checkLocal c2528M c2528S 2) c2528tll.values = true := by
  decide +kernel
theorem c2528tlr_closed : every (GhostNGram.checkLocal c2528M c2528S 2) c2528tlr.values = true := by
  decide +kernel
theorem c2528tl_closed : every (GhostNGram.checkLocal c2528M c2528S 2) c2528tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c2528tll c2528tlr (by decide +kernel) c2528tll_closed c2528tlr_closed
theorem c2528trl_closed : every (GhostNGram.checkLocal c2528M c2528S 2) c2528trl.values = true := by
  decide +kernel
theorem c2528trr_closed : every (GhostNGram.checkLocal c2528M c2528S 2) c2528trr.values = true := by
  decide +kernel
theorem c2528tr_closed : every (GhostNGram.checkLocal c2528M c2528S 2) c2528tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c2528trl c2528trr (by decide +kernel) c2528trl_closed c2528trr_closed
theorem c2528t_closed : every (GhostNGram.checkLocal c2528M c2528S 2) c2528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c2528tl c2528tr (by decide +kernel) c2528tl_closed c2528tr_closed
noncomputable def c2528 : VerifiedNonhalting4 := ⟨c2528M,
  GhostNGram.check_neverHalts c2528M c2528S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2528t_closed)⟩
noncomputable def c2529M : Machine 4 := unpackMachine4 8201589217
noncomputable def c2529t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc33033c300e03cc803f20330c0cfdcc0c8c031000c03330003c40332
noncomputable def c2529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c2529t⟩
theorem c2529t_closed : every (GhostNGram.checkLocal c2529M c2529S 2) c2529t.values = true := by
  decide +kernel
noncomputable def c2529 : VerifiedNonhalting4 := ⟨c2529M,
  GhostNGram.check_neverHalts c2529M c2529S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2529t_closed)⟩
noncomputable def c2530M : Machine 4 := unpackMachine4 8265589217
noncomputable def c2530tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfccb30f2cf0c80cfdcc0cb333233cc4cc3130cc43f30000c03330300c400f1
noncomputable def c2530tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3cf33f3cc0cf03c0c0fc33333c3c0e0000f3ff200fcb33f20c0380c03
noncomputable def c2530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c2530tl c2530tr
noncomputable def c2530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2530t⟩
theorem c2530tl_closed : every (GhostNGram.checkLocal c2530M c2530S 2) c2530tl.values = true := by
  decide +kernel
theorem c2530tr_closed : every (GhostNGram.checkLocal c2530M c2530S 2) c2530tr.values = true := by
  decide +kernel
theorem c2530t_closed : every (GhostNGram.checkLocal c2530M c2530S 2) c2530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c2530tl c2530tr (by decide +kernel) c2530tl_closed c2530tr_closed
noncomputable def c2530 : VerifiedNonhalting4 := ⟨c2530M,
  GhostNGram.check_neverHalts c2530M c2530S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2530t_closed)⟩
noncomputable def c2531M : Machine 4 := unpackMachine4 8457589217
noncomputable def c2531t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3033c0fce03fcc0ff2cc0c803f20c0380ffd00ff433fd003c400300ccc0c031033f43ffd
noncomputable def c2531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c2531t⟩
theorem c2531t_closed : every (GhostNGram.checkLocal c2531M c2531S 2) c2531t.values = true := by
  decide +kernel
noncomputable def c2531 : VerifiedNonhalting4 := ⟨c2531M,
  GhostNGram.check_neverHalts c2531M c2531S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2531t_closed)⟩
noncomputable def c2532M : Machine 4 := unpackMachine4 8521589217
noncomputable def c2532tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333c4c3f1003c4c0f1033c43f30cfcc33330000c0333003cc0c031
noncomputable def c2532tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f2cc3c8c3fd33ff73032303f40cfd300f4c33d33cf4ccfd
noncomputable def c2532tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53233) c2532tll c2532tlr
noncomputable def c2532trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3b3f0ecc038330eccc383ff2cffc833f2cf3c803f2ccfc8300e
noncomputable def c2532trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcf33f3cc0cf00f3cc3cf0ff3b3fcecf33833ceccf380ff3
noncomputable def c2532tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c2532trl c2532trr
noncomputable def c2532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c2532tl c2532tr
noncomputable def c2532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2532t⟩
theorem c2532tll_closed : every (GhostNGram.checkLocal c2532M c2532S 2) c2532tll.values = true := by
  decide +kernel
theorem c2532tlr_closed : every (GhostNGram.checkLocal c2532M c2532S 2) c2532tlr.values = true := by
  decide +kernel
theorem c2532tl_closed : every (GhostNGram.checkLocal c2532M c2532S 2) c2532tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53233) c2532tll c2532tlr (by decide +kernel) c2532tll_closed c2532tlr_closed
theorem c2532trl_closed : every (GhostNGram.checkLocal c2532M c2532S 2) c2532trl.values = true := by
  decide +kernel
theorem c2532trr_closed : every (GhostNGram.checkLocal c2532M c2532S 2) c2532trr.values = true := by
  decide +kernel
theorem c2532tr_closed : every (GhostNGram.checkLocal c2532M c2532S 2) c2532tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c2532trl c2532trr (by decide +kernel) c2532trl_closed c2532trr_closed
theorem c2532t_closed : every (GhostNGram.checkLocal c2532M c2532S 2) c2532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c2532tl c2532tr (by decide +kernel) c2532tl_closed c2532tr_closed
noncomputable def c2532 : VerifiedNonhalting4 := ⟨c2532M,
  GhostNGram.check_neverHalts c2532M c2532S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2532t_closed)⟩
noncomputable def c2533M : Machine 4 := unpackMachine4 8713589217
noncomputable def c2533tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c4ccf1300c400f1303c43f30cfcc33330000c0333003cc00ff0
noncomputable def c2533tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0c830f2333f4c3fd33ff4cf3d303f4c03d03fc4cff130cf40cfd
noncomputable def c2533tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c2533tll c2533tlr
noncomputable def c2533trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccc383f0e0c03b300e0cc3b33f20ffc803f20f3cb3cf20cfcb3ff2
noncomputable def c2533trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3ccfcf3033c03cf30f3c3fcecff3833cecc33b3cceccf380ff3
noncomputable def c2533tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212750) c2533trl c2533trr
noncomputable def c2533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c2533tl c2533tr
noncomputable def c2533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2533t⟩
theorem c2533tll_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533tll.values = true := by
  decide +kernel
theorem c2533tlr_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533tlr.values = true := by
  decide +kernel
theorem c2533tl_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c2533tll c2533tlr (by decide +kernel) c2533tll_closed c2533tlr_closed
theorem c2533trl_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533trl.values = true := by
  decide +kernel
theorem c2533trr_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533trr.values = true := by
  decide +kernel
theorem c2533tr_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212750) c2533trl c2533trr (by decide +kernel) c2533trl_closed c2533trr_closed
theorem c2533t_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c2533tl c2533tr (by decide +kernel) c2533tl_closed c2533tr_closed
noncomputable def c2533 : VerifiedNonhalting4 := ⟨c2533M,
  GhostNGram.check_neverHalts c2533M c2533S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2533t_closed)⟩
noncomputable def c2534M : Machine 4 := unpackMachine4 8777589217
noncomputable def c2534tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333c4c3f1003c4c0f1033c43f30cfcc33330000c0333003cc0c031
noncomputable def c2534tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3cb30f230ff4cffdcc0c8c0fd033f4c33d33fc4c03d33cf4ccfd
noncomputable def c2534tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c2534tll c2534tlr
noncomputable def c2534trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3b3f0ecc038330eccc383ff2cffc833f2cf3c803f2ccfc8300e
noncomputable def c2534trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcf33f3cc0cf00f3cc3cf0ff3b3fcecf33833ceccf380ff3
noncomputable def c2534tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c2534trl c2534trr
noncomputable def c2534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c2534tl c2534tr
noncomputable def c2534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2534t⟩
theorem c2534tll_closed : every (GhostNGram.checkLocal c2534M c2534S 2) c2534tll.values = true := by
  decide +kernel
theorem c2534tlr_closed : every (GhostNGram.checkLocal c2534M c2534S 2) c2534tlr.values = true := by
  decide +kernel
theorem c2534tl_closed : every (GhostNGram.checkLocal c2534M c2534S 2) c2534tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c2534tll c2534tlr (by decide +kernel) c2534tll_closed c2534tlr_closed
theorem c2534trl_closed : every (GhostNGram.checkLocal c2534M c2534S 2) c2534trl.values = true := by
  decide +kernel
theorem c2534trr_closed : every (GhostNGram.checkLocal c2534M c2534S 2) c2534trr.values = true := by
  decide +kernel
theorem c2534tr_closed : every (GhostNGram.checkLocal c2534M c2534S 2) c2534tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c2534trl c2534trr (by decide +kernel) c2534trl_closed c2534trr_closed
theorem c2534t_closed : every (GhostNGram.checkLocal c2534M c2534S 2) c2534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c2534tl c2534tr (by decide +kernel) c2534tl_closed c2534tr_closed
noncomputable def c2534 : VerifiedNonhalting4 := ⟨c2534M,
  GhostNGram.check_neverHalts c2534M c2534S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2534t_closed)⟩
noncomputable def c2535M : Machine 4 := unpackMachine4 8841589217
noncomputable def c2535t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff33033c03f203fc8300e003c40cfd000c03330300c73032
noncomputable def c2535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c2535t⟩
theorem c2535t_closed : every (GhostNGram.checkLocal c2535M c2535S 2) c2535t.values = true := by
  decide +kernel
noncomputable def c2535 : VerifiedNonhalting4 := ⟨c2535M,
  GhostNGram.check_neverHalts c2535M c2535S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2535t_closed)⟩
noncomputable def c2536M : Machine 4 := unpackMachine4 8905589217
noncomputable def c2536t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3033c03f20c0380ff3003c40cfd000c03330300c73032
noncomputable def c2536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c2536t⟩
theorem c2536t_closed : every (GhostNGram.checkLocal c2536M c2536S 2) c2536t.values = true := by
  decide +kernel
noncomputable def c2536 : VerifiedNonhalting4 := ⟨c2536M,
  GhostNGram.check_neverHalts c2536M c2536S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2536t_closed)⟩
noncomputable def c2537M : Machine 4 := unpackMachine4 7817597217
noncomputable def c2537t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3033f30320c03803c3003c400fd000c03330300c40cfd
noncomputable def c2537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c2537t⟩
theorem c2537t_closed : every (GhostNGram.checkLocal c2537M c2537S 2) c2537t.values = true := by
  decide +kernel
noncomputable def c2537 : VerifiedNonhalting4 := ⟨c2537M,
  GhostNGram.check_neverHalts c2537M c2537S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2537t_closed)⟩
noncomputable def c2538M : Machine 4 := unpackMachine4 7881597217
noncomputable def c2538tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x37428000382c624785dfb4ac28000382c62403c17771890007dc1022403c17751891e177ed0000785de565ba00002810000000ca0712d80f0bd00000000060000280f0bb001580000a051890007dc1
noncomputable def c2538tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x318c42efc4b02310bbf12d18c42efc4b4630782f12e5ba00078170010782f12f18c1e0bc4b00010bbd00d18c1e1793ec630785e4fb18c00f092ec4b6000287808c00f092e0010785e4f80560007817
noncomputable def c2538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090190) c2538tl c2538tr
noncomputable def c2538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3c2e03c00038000), (unpackWindows 11 3 5 0x1896f18c231802312dd31892312015800200028000), c2538t⟩
theorem c2538tl_closed : every (GhostNGram.checkLocal c2538M c2538S 2) c2538tl.values = true := by
  decide +kernel
theorem c2538tr_closed : every (GhostNGram.checkLocal c2538M c2538S 2) c2538tr.values = true := by
  decide +kernel
theorem c2538t_closed : every (GhostNGram.checkLocal c2538M c2538S 2) c2538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090190) c2538tl c2538tr (by decide +kernel) c2538tl_closed c2538tr_closed
noncomputable def c2538 : VerifiedNonhalting4 := ⟨c2538M,
  GhostNGram.check_neverHalts c2538M c2538S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2538t_closed)⟩
noncomputable def c2539M : Machine 4 := unpackMachine4 7945597217
noncomputable def c2539tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcfd333f4c0f1033c4ccf1cccc0c031000c003300ccc000f1
noncomputable def c2539tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf3333f33c30033cc0cfccc3803c30c03b300e0cc3833c3
noncomputable def c2539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2539tl c2539tr
noncomputable def c2539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2539t⟩
theorem c2539tl_closed : every (GhostNGram.checkLocal c2539M c2539S 2) c2539tl.values = true := by
  decide +kernel
theorem c2539tr_closed : every (GhostNGram.checkLocal c2539M c2539S 2) c2539tr.values = true := by
  decide +kernel
theorem c2539t_closed : every (GhostNGram.checkLocal c2539M c2539S 2) c2539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2539tl c2539tr (by decide +kernel) c2539tl_closed c2539tr_closed
noncomputable def c2539 : VerifiedNonhalting4 := ⟨c2539M,
  GhostNGram.check_neverHalts c2539M c2539S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2539t_closed)⟩
noncomputable def c2540M : Machine 4 := unpackMachine4 8137597217
noncomputable def c2540tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333c4c3f1003c4c0f1033c4c03100cc73330000c0333003cc00f31
noncomputable def c2540tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0c830f2333f4c3fd33ff4cf3d303f4c33d300f4033d03cf40cfd
noncomputable def c2540tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53233) c2540tll c2540tlr
noncomputable def c2540trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccf3b3fcecfc3b30cecf338330eccc38300e0cfc83ff2cc0383f0e
noncomputable def c2540trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c0fcf0ff0f3fc33033c03c30cf0c3cc3cc30c0cc3cf30f33c3
noncomputable def c2540tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12483) c2540trl c2540trr
noncomputable def c2540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c2540tl c2540tr
noncomputable def c2540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2540t⟩
theorem c2540tll_closed : every (GhostNGram.checkLocal c2540M c2540S 2) c2540tll.values = true := by
  decide +kernel
theorem c2540tlr_closed : every (GhostNGram.checkLocal c2540M c2540S 2) c2540tlr.values = true := by
  decide +kernel
theorem c2540tl_closed : every (GhostNGram.checkLocal c2540M c2540S 2) c2540tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53233) c2540tll c2540tlr (by decide +kernel) c2540tll_closed c2540tlr_closed
theorem c2540trl_closed : every (GhostNGram.checkLocal c2540M c2540S 2) c2540trl.values = true := by
  decide +kernel
theorem c2540trr_closed : every (GhostNGram.checkLocal c2540M c2540S 2) c2540trr.values = true := by
  decide +kernel
theorem c2540tr_closed : every (GhostNGram.checkLocal c2540M c2540S 2) c2540tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12483) c2540trl c2540trr (by decide +kernel) c2540trl_closed c2540trr_closed
theorem c2540t_closed : every (GhostNGram.checkLocal c2540M c2540S 2) c2540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c2540tl c2540tr (by decide +kernel) c2540tl_closed c2540tr_closed
noncomputable def c2540 : VerifiedNonhalting4 := ⟨c2540M,
  GhostNGram.check_neverHalts c2540M c2540S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2540t_closed)⟩
noncomputable def c2541M : Machine 4 := unpackMachine4 8201597217
noncomputable def c2541t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0cc0cf03cc8300e0330c0cfdcc0c8c031000c03330003c40332
noncomputable def c2541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c2541t⟩
theorem c2541t_closed : every (GhostNGram.checkLocal c2541M c2541S 2) c2541t.values = true := by
  decide +kernel
noncomputable def c2541 : VerifiedNonhalting4 := ⟨c2541M,
  GhostNGram.check_neverHalts c2541M c2541S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2541t_closed)⟩
noncomputable def c2542M : Machine 4 := unpackMachine4 8265597217
noncomputable def c2542tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33332cfccb3032003c40cfdcf0c8cc3130cc43f30000c03330300c4cf31
noncomputable def c2542tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3cf33f3cc0cf03c0c03c33333c3c0e0000f3ff2cf3cb33f20c0380c03
noncomputable def c2542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c2542tl c2542tr
noncomputable def c2542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2542t⟩
theorem c2542tl_closed : every (GhostNGram.checkLocal c2542M c2542S 2) c2542tl.values = true := by
  decide +kernel
theorem c2542tr_closed : every (GhostNGram.checkLocal c2542M c2542S 2) c2542tr.values = true := by
  decide +kernel
theorem c2542t_closed : every (GhostNGram.checkLocal c2542M c2542S 2) c2542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c2542tl c2542tr (by decide +kernel) c2542tl_closed c2542tr_closed
noncomputable def c2542 : VerifiedNonhalting4 := ⟨c2542M,
  GhostNGram.check_neverHalts c2542M c2542S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2542t_closed)⟩
noncomputable def c2543M : Machine 4 := unpackMachine4 8521597217
noncomputable def c2543tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x37428000382ce64785dfb4ac28000382ce6403c17773990007dc1026403c17753991e177ed0000785de565ba00002810000000ca0732d80f0bd00000000060000280f0bb001580000a053990007dc1
noncomputable def c2543tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x339cc2efccb02730bbf32d39cc2efccb4e72782f32e5ba00078170012782f32f39c9e0bccb00010bbd20d39c9e1793ece72785e4fb39c80f092eccb6000287809c80f092e0012785e4f80560007817
noncomputable def c2543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090190) c2543tl c2543tr
noncomputable def c2543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3c2e03c00038000), (unpackWindows 11 3 5 0x1996f39ca73902732dd33992732015800240028000), c2543t⟩
theorem c2543tl_closed : every (GhostNGram.checkLocal c2543M c2543S 2) c2543tl.values = true := by
  decide +kernel
theorem c2543tr_closed : every (GhostNGram.checkLocal c2543M c2543S 2) c2543tr.values = true := by
  decide +kernel
theorem c2543t_closed : every (GhostNGram.checkLocal c2543M c2543S 2) c2543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090190) c2543tl c2543tr (by decide +kernel) c2543tl_closed c2543tr_closed
noncomputable def c2543 : VerifiedNonhalting4 := ⟨c2543M,
  GhostNGram.check_neverHalts c2543M c2543S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2543t_closed)⟩
noncomputable def c2544M : Machine 4 := unpackMachine4 8777597217
noncomputable def c2544tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff40cfd333f4c3fd003c40ff1000c03330300c4c0fd
noncomputable def c2544tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cf0cfcc0ff30ffcc3fcecc0c8300e0cf3803f3
noncomputable def c2544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c2544tl c2544tr
noncomputable def c2544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c2544t⟩
theorem c2544tl_closed : every (GhostNGram.checkLocal c2544M c2544S 2) c2544tl.values = true := by
  decide +kernel
theorem c2544tr_closed : every (GhostNGram.checkLocal c2544M c2544S 2) c2544tr.values = true := by
  decide +kernel
theorem c2544t_closed : every (GhostNGram.checkLocal c2544M c2544S 2) c2544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c2544tl c2544tr (by decide +kernel) c2544tl_closed c2544tr_closed
noncomputable def c2544 : VerifiedNonhalting4 := ⟨c2544M,
  GhostNGram.check_neverHalts c2544M c2544S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2544t_closed)⟩
noncomputable def c2545M : Machine 4 := unpackMachine4 8841597217
noncomputable def c2545t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff33033c0ff20c03803f3003c40cfd000c03330300c73032
noncomputable def c2545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c2545t⟩
theorem c2545t_closed : every (GhostNGram.checkLocal c2545M c2545S 2) c2545t.values = true := by
  decide +kernel
noncomputable def c2545 : VerifiedNonhalting4 := ⟨c2545M,
  GhostNGram.check_neverHalts c2545M c2545S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2545t_closed)⟩
noncomputable def c2546M : Machine 4 := unpackMachine4 8905597217
noncomputable def c2546t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3033c300e00fcc0ff3003c40cfd000c03330300c73032
noncomputable def c2546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c2546t⟩
theorem c2546t_closed : every (GhostNGram.checkLocal c2546M c2546S 2) c2546t.values = true := by
  decide +kernel
noncomputable def c2546 : VerifiedNonhalting4 := ⟨c2546M,
  GhostNGram.check_neverHalts c2546M c2546S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2546t_closed)⟩
noncomputable def c2547M : Machine 4 := unpackMachine4 9353469217
noncomputable def c2547tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3747f7b0ba0dd15dec2e80007f7b0ba0951fdec2e8000577b0ba00000000060000077b0180000bdec2e8254577b0ba0
noncomputable def c2547tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x292a000091d0001d80ca040001fac5150001d85d4551ba0000281dd2403c2f400540000281a4a80000a040000003281
noncomputable def c2547tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2562217413584) c2547tllll c2547tlllr
noncomputable def c2547tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa41fbddc146e9d85d4f68f40007dc101507ef7704000761753d0001d85dea692a76177a946e9d85dea692a761753d
noncomputable def c2547tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x11ba1fac7c903d1def77068f477bddc1a4a87eb1f240a477bddc103d07ef77068f41fbddc10151def77068a477bddc1
noncomputable def c2547tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2792835767745) c2547tllrl c2547tllrr
noncomputable def c2547tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672058529) c2547tlll c2547tllr
noncomputable def c2547tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x254977accd12a3603b334548d80eccd17a3603b334654900eccd146e9deb1f2692a1e177c946e8785df2774900eccd1
noncomputable def c2547tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5477ac56da2907eb15b40f41fac56da3d07eb15b40541fac56d2a37deb334548df7accd17a37deb33440a41fac56d
noncomputable def c2547tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3799292497105) c2547tlrll c2547tlrlr
noncomputable def c2547tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x11ba1fbd975a4a803f65d51ba00fd975a4a87ef65d692a0007975a291deb15b40f477ac56da3d1deb15b51ba0007975
noncomputable def c2547tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x37490000a1e000a0001038002f7b040e9524000287b742800038246e9def65d4a828000382950a0000e0a5490000382
noncomputable def c2547tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2828898392437) c2547tlrrl c2547tlrrr
noncomputable def c2547tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 44148901229) c2547tlrl c2547tlrr
noncomputable def c2547tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2828898322377) c2547tll c2547tlr
noncomputable def c2547trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x374780fdeb2521403f7ac9e8500fdeb2951e03f7ac800500fdeb20172001faca92c8007eb246f2001fac8a8500fdeb2
noncomputable def c2547trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1e8577bdeb246f27ef7ac8a8577bdeb25215def7acb7479fbdeb252147ef7ac9e851fbdeb2951e7ef7aca92c9fbdeb2
noncomputable def c2547trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 722929966770) c2547trlll c2547trllr
noncomputable def c2547trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7f7b045e0015dec117a54577b045edd15dec117a54780f045edd1fdef7aca92cf7bdeb246f3def7acb74780f045e
noncomputable def c2547trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x25491fbda762a3603f69d948d80fda767a3603f69da54900fda76dd1fdec117a5490007a76dd24001e9db74900fda76
noncomputable def c2547trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2561939276894) c2547trlrl c2547trlrr
noncomputable def c2547trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2561939332786) c2547trll c2547trlr
noncomputable def c2547trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5400076172a37def69d948df7bda767a37def69da54977bda762a367ef69d948d9fbda767a367ef69db74977bda76
noncomputable def c2547trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa477bd82b03d07ef60ae8f41fbd82b0151def60ac0a41fbd82b46e8001d85c0001fbd82b01507ef60ae8a41fbd82b
noncomputable def c2547trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2828772865559) c2547trrll c2547trrlr
noncomputable def c2547trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x254900fd66746e9def58fe92a000784b000a03f599d1ba1fbd63f03d1def60ae8f477bd82ba4a87ef58fe92a77bd63f
noncomputable def c2547trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7a37def599ca8df7bd6675237def599e54977bd6672a3603f599d48d80fd6677a3603f599f74977bd667
noncomputable def c2547trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3799168046695) c2547trrrl c2547trrrr
noncomputable def c2547trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2792928041003) c2547trrl c2547trrr
noncomputable def c2547tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3799200291446) c2547trl c2547trr
noncomputable def c2547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2099567921694) c2547tl c2547tr
noncomputable def c2547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1def4fde80fdef6003c00038000), (unpackWindows 20 3 5 0x7a36a46ca8da374a4a9ba4a5496e8f951e003f7454a8a001547a00f45148029002a00028000), c2547t⟩
theorem c2547tllll_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547tllll.values = true := by
  decide +kernel
theorem c2547tlllr_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547tlllr.values = true := by
  decide +kernel
theorem c2547tlll_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2562217413584) c2547tllll c2547tlllr (by decide +kernel) c2547tllll_closed c2547tlllr_closed
theorem c2547tllrl_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547tllrl.values = true := by
  decide +kernel
theorem c2547tllrr_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547tllrr.values = true := by
  decide +kernel
theorem c2547tllr_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2792835767745) c2547tllrl c2547tllrr (by decide +kernel) c2547tllrl_closed c2547tllrr_closed
theorem c2547tll_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672058529) c2547tlll c2547tllr (by decide +kernel) c2547tlll_closed c2547tllr_closed
theorem c2547tlrll_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547tlrll.values = true := by
  decide +kernel
theorem c2547tlrlr_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547tlrlr.values = true := by
  decide +kernel
theorem c2547tlrl_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3799292497105) c2547tlrll c2547tlrlr (by decide +kernel) c2547tlrll_closed c2547tlrlr_closed
theorem c2547tlrrl_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547tlrrl.values = true := by
  decide +kernel
theorem c2547tlrrr_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547tlrrr.values = true := by
  decide +kernel
theorem c2547tlrr_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2828898392437) c2547tlrrl c2547tlrrr (by decide +kernel) c2547tlrrl_closed c2547tlrrr_closed
theorem c2547tlr_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 44148901229) c2547tlrl c2547tlrr (by decide +kernel) c2547tlrl_closed c2547tlrr_closed
theorem c2547tl_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2828898322377) c2547tll c2547tlr (by decide +kernel) c2547tll_closed c2547tlr_closed
theorem c2547trlll_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547trlll.values = true := by
  decide +kernel
theorem c2547trllr_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547trllr.values = true := by
  decide +kernel
theorem c2547trll_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 722929966770) c2547trlll c2547trllr (by decide +kernel) c2547trlll_closed c2547trllr_closed
theorem c2547trlrl_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547trlrl.values = true := by
  decide +kernel
theorem c2547trlrr_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547trlrr.values = true := by
  decide +kernel
theorem c2547trlr_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2561939276894) c2547trlrl c2547trlrr (by decide +kernel) c2547trlrl_closed c2547trlrr_closed
theorem c2547trl_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2561939332786) c2547trll c2547trlr (by decide +kernel) c2547trll_closed c2547trlr_closed
theorem c2547trrll_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547trrll.values = true := by
  decide +kernel
theorem c2547trrlr_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547trrlr.values = true := by
  decide +kernel
theorem c2547trrl_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2828772865559) c2547trrll c2547trrlr (by decide +kernel) c2547trrll_closed c2547trrlr_closed
theorem c2547trrrl_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547trrrl.values = true := by
  decide +kernel
theorem c2547trrrr_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547trrrr.values = true := by
  decide +kernel
theorem c2547trrr_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3799168046695) c2547trrrl c2547trrrr (by decide +kernel) c2547trrrl_closed c2547trrrr_closed
theorem c2547trr_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2792928041003) c2547trrl c2547trrr (by decide +kernel) c2547trrl_closed c2547trrr_closed
theorem c2547tr_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3799200291446) c2547trl c2547trr (by decide +kernel) c2547trl_closed c2547trr_closed
theorem c2547t_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2099567921694) c2547tl c2547tr (by decide +kernel) c2547tl_closed c2547tr_closed
noncomputable def c2547 : VerifiedNonhalting4 := ⟨c2547M,
  GhostNGram.check_neverHalts c2547M c2547S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2547t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168
