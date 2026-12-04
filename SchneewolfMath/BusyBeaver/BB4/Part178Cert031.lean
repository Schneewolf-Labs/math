import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part178
noncomputable def c2686M : Machine 4 := unpackMachine4 8559365597
noncomputable def c2686tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f0f3cfcf3c3c00c033030f033c
noncomputable def c2686tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fbcf2ffcbc323ff3ffc03c7f32
noncomputable def c2686tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2686tll c2686tlr
noncomputable def c2686trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3303cfffe3cfbf3ef3fbc33
noncomputable def c2686trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccff03ff0f033fccf
noncomputable def c2686tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c2686trl c2686trr
noncomputable def c2686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2686tl c2686tr
noncomputable def c2686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2686t⟩
theorem c2686tll_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686tll.values = true := by
  decide +kernel
theorem c2686tlr_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686tlr.values = true := by
  decide +kernel
theorem c2686tl_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2686tll c2686tlr (by decide +kernel) c2686tll_closed c2686tlr_closed
theorem c2686trl_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686trl.values = true := by
  decide +kernel
theorem c2686trr_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686trr.values = true := by
  decide +kernel
theorem c2686tr_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c2686trl c2686trr (by decide +kernel) c2686trl_closed c2686trr_closed
theorem c2686t_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2686tl c2686tr (by decide +kernel) c2686tl_closed c2686tr_closed
noncomputable def c2686 : VerifiedNonhalting4 := ⟨c2686M,
  GhostNGram.check_neverHalts c2686M c2686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2686t_closed)⟩
noncomputable def c2687M : Machine 4 := unpackMachine4 11119365597
noncomputable def c2687tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc7ffc03c7cfc00c00f033f0ffc
noncomputable def c2687tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfbc3e0cfbff20ccbf32f3c8c3e
noncomputable def c2687tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2687tll c2687tlr
noncomputable def c2687tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3ff0fffcfc0ff33fcf3fccccf3fff8cfef3f8ffef0ccff3
noncomputable def c2687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2687tl c2687tr
noncomputable def c2687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2687t⟩
theorem c2687tll_closed : every (GhostNGram.checkLocal c2687M c2687S 1) c2687tll.values = true := by
  decide +kernel
theorem c2687tlr_closed : every (GhostNGram.checkLocal c2687M c2687S 1) c2687tlr.values = true := by
  decide +kernel
theorem c2687tl_closed : every (GhostNGram.checkLocal c2687M c2687S 1) c2687tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2687tll c2687tlr (by decide +kernel) c2687tll_closed c2687tlr_closed
theorem c2687tr_closed : every (GhostNGram.checkLocal c2687M c2687S 1) c2687tr.values = true := by
  decide +kernel
theorem c2687t_closed : every (GhostNGram.checkLocal c2687M c2687S 1) c2687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2687tl c2687tr (by decide +kernel) c2687tl_closed c2687tr_closed
noncomputable def c2687 : VerifiedNonhalting4 := ⟨c2687M,
  GhostNGram.check_neverHalts c2687M c2687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2687t_closed)⟩
noncomputable def c2688M : Machine 4 := unpackMachine4 14959365597
noncomputable def c2688t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc330ffcfff03c7c3200c0cfcf3f0c3e
noncomputable def c2688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2688t⟩
theorem c2688t_closed : every (GhostNGram.checkLocal c2688M c2688S 1) c2688t.values = true := by
  decide +kernel
noncomputable def c2688 : VerifiedNonhalting4 := ⟨c2688M,
  GhostNGram.check_neverHalts c2688M c2688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2688t_closed)⟩
noncomputable def c2689M : Machine 4 := unpackMachine4 21359365597
noncomputable def c2689tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbffc03c43f1f3f03fc00c03f033f0ffc
noncomputable def c2689tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc3f333f8ffef0cfc3f
noncomputable def c2689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2689tl c2689tr
noncomputable def c2689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2689t⟩
theorem c2689tl_closed : every (GhostNGram.checkLocal c2689M c2689S 1) c2689tl.values = true := by
  decide +kernel
theorem c2689tr_closed : every (GhostNGram.checkLocal c2689M c2689S 1) c2689tr.values = true := by
  decide +kernel
theorem c2689t_closed : every (GhostNGram.checkLocal c2689M c2689S 1) c2689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2689tl c2689tr (by decide +kernel) c2689tl_closed c2689tr_closed
noncomputable def c2689 : VerifiedNonhalting4 := ⟨c2689M,
  GhostNGram.check_neverHalts c2689M c2689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2689t_closed)⟩
noncomputable def c2690M : Machine 4 := unpackMachine4 23919365597
noncomputable def c2690tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fbc320fc8c3ef3f00f100c03f033f03f1
noncomputable def c2690tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0cfc3f0ff8ffefff8cff
noncomputable def c2690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2690tl c2690tr
noncomputable def c2690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2690t⟩
theorem c2690tl_closed : every (GhostNGram.checkLocal c2690M c2690S 1) c2690tl.values = true := by
  decide +kernel
theorem c2690tr_closed : every (GhostNGram.checkLocal c2690M c2690S 1) c2690tr.values = true := by
  decide +kernel
theorem c2690t_closed : every (GhostNGram.checkLocal c2690M c2690S 1) c2690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2690tl c2690tr (by decide +kernel) c2690tl_closed c2690tr_closed
noncomputable def c2690 : VerifiedNonhalting4 := ⟨c2690M,
  GhostNGram.check_neverHalts c2690M c2690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2690t_closed)⟩
noncomputable def c2691M : Machine 4 := unpackMachine4 879573257
noncomputable def c2691t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc333337ccdf0cbf0c03c730c00c030c3c330f1
noncomputable def c2691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2691t⟩
theorem c2691t_closed : every (GhostNGram.checkLocal c2691M c2691S 1) c2691t.values = true := by
  decide +kernel
noncomputable def c2691 : VerifiedNonhalting4 := ⟨c2691M,
  GhostNGram.check_neverHalts c2691M c2691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2691t_closed)⟩
noncomputable def c2692M : Machine 4 := unpackMachine4 879573297
noncomputable def c2692t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f330fbccdf0cbc33c3c7f0c03c730c00c030c3c30ccd
noncomputable def c2692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2692t⟩
theorem c2692t_closed : every (GhostNGram.checkLocal c2692M c2692S 1) c2692t.values = true := by
  decide +kernel
noncomputable def c2692 : VerifiedNonhalting4 := ⟨c2692M,
  GhostNGram.check_neverHalts c2692M c2692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2692t_closed)⟩
noncomputable def c2693M : Machine 4 := unpackMachine4 879573337
noncomputable def c2693tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f032ff0c8fccd3cf34ffcd0fc3000f1000c00c0c0cc30f0cd
noncomputable def c2693tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3333fccc3c3e3c0ccfc33fcfcbfff2ffccbf0f2ff3c8303e
noncomputable def c2693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258866) c2693tl c2693tr
noncomputable def c2693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2693t⟩
theorem c2693tl_closed : every (GhostNGram.checkLocal c2693M c2693S 2) c2693tl.values = true := by
  decide +kernel
theorem c2693tr_closed : every (GhostNGram.checkLocal c2693M c2693S 2) c2693tr.values = true := by
  decide +kernel
theorem c2693t_closed : every (GhostNGram.checkLocal c2693M c2693S 2) c2693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258866) c2693tl c2693tr (by decide +kernel) c2693tl_closed c2693tr_closed
noncomputable def c2693 : VerifiedNonhalting4 := ⟨c2693M,
  GhostNGram.check_neverHalts c2693M c2693S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2693t_closed)⟩
noncomputable def c2694M : Machine 4 := unpackMachine4 879573357
noncomputable def c2694tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f032ff0c8fccd3cf34ffcd003c40c0d000c0330c0fc30f0cd
noncomputable def c2694tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3333fccc3c3e3c0ccfc33fcfcbfff2ffccbf0f2ff3c8303e
noncomputable def c2694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258866) c2694tl c2694tr
noncomputable def c2694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2694t⟩
theorem c2694tl_closed : every (GhostNGram.checkLocal c2694M c2694S 2) c2694tl.values = true := by
  decide +kernel
theorem c2694tr_closed : every (GhostNGram.checkLocal c2694M c2694S 2) c2694tr.values = true := by
  decide +kernel
theorem c2694t_closed : every (GhostNGram.checkLocal c2694M c2694S 2) c2694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258866) c2694tl c2694tr (by decide +kernel) c2694tl_closed c2694tr_closed
noncomputable def c2694 : VerifiedNonhalting4 := ⟨c2694M,
  GhostNGram.check_neverHalts c2694M c2694S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2694t_closed)⟩
noncomputable def c2695M : Machine 4 := unpackMachine4 879573377
noncomputable def c2695tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffccbfc32fcccbf0320ff34ffcd030c833cd3c334fccd0fc3000300cc300f0c003c4f3cd
noncomputable def c2695tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fcccf3330fcccfc330f0f8f0330cccc303e3ffcbfff23cfcbf0f23f3cbfcf2fcfc80c3e
noncomputable def c2695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c2695tl c2695tr
noncomputable def c2695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2695t⟩
theorem c2695tl_closed : every (GhostNGram.checkLocal c2695M c2695S 2) c2695tl.values = true := by
  decide +kernel
theorem c2695tr_closed : every (GhostNGram.checkLocal c2695M c2695S 2) c2695tr.values = true := by
  decide +kernel
theorem c2695t_closed : every (GhostNGram.checkLocal c2695M c2695S 2) c2695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c2695tl c2695tr (by decide +kernel) c2695tl_closed c2695tr_closed
noncomputable def c2695 : VerifiedNonhalting4 := ⟨c2695M,
  GhostNGram.check_neverHalts c2695M c2695S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2695t_closed)⟩
noncomputable def c2696M : Machine 4 := unpackMachine4 879573457
noncomputable def c2696t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ef0cfc323337ccd30f80f133c4f3c00c033cfcf3cf1
noncomputable def c2696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2696t⟩
theorem c2696t_closed : every (GhostNGram.checkLocal c2696M c2696S 1) c2696t.values = true := by
  decide +kernel
noncomputable def c2696 : VerifiedNonhalting4 := ⟨c2696M,
  GhostNGram.check_neverHalts c2696M c2696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2696t_closed)⟩
noncomputable def c2697M : Machine 4 := unpackMachine4 879573497
noncomputable def c2697t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cfc3ef0c8c3ef0cc0f13334f3c00c033cfcf3ccd
noncomputable def c2697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2697t⟩
theorem c2697t_closed : every (GhostNGram.checkLocal c2697M c2697S 1) c2697t.values = true := by
  decide +kernel
noncomputable def c2697 : VerifiedNonhalting4 := ⟨c2697M,
  GhostNGram.check_neverHalts c2697M c2697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2697t_closed)⟩
noncomputable def c2698M : Machine 4 := unpackMachine4 879573557
noncomputable def c2698tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33343ccd033c4f0cdfc334f33cfccf0033c000c003300ccf000f1
noncomputable def c2698tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3cffcf3fc0ccf0f3fc3cc333efccf8303eff337f032fc0f8f033
noncomputable def c2698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c2698tl c2698tr
noncomputable def c2698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c2698t⟩
theorem c2698tl_closed : every (GhostNGram.checkLocal c2698M c2698S 2) c2698tl.values = true := by
  decide +kernel
theorem c2698tr_closed : every (GhostNGram.checkLocal c2698M c2698S 2) c2698tr.values = true := by
  decide +kernel
theorem c2698t_closed : every (GhostNGram.checkLocal c2698M c2698S 2) c2698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c2698tl c2698tr (by decide +kernel) c2698tl_closed c2698tr_closed
noncomputable def c2698 : VerifiedNonhalting4 := ⟨c2698M,
  GhostNGram.check_neverHalts c2698M c2698S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2698t_closed)⟩
noncomputable def c2699M : Machine 4 := unpackMachine4 879589217
noncomputable def c2699t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cff3e0cf8f3ef0cfc3230f8ccd00c00f1f337c3e
noncomputable def c2699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2699t⟩
theorem c2699t_closed : every (GhostNGram.checkLocal c2699M c2699S 1) c2699t.values = true := by
  decide +kernel
noncomputable def c2699 : VerifiedNonhalting4 := ⟨c2699M,
  GhostNGram.check_neverHalts c2699M c2699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2699t_closed)⟩
noncomputable def c2700M : Machine 4 := unpackMachine4 2159597217
noncomputable def c2700tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff13337cf10fc4ff1c3c00f100c303003c0cf1
noncomputable def c2700tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0f33fbcfef0c8c3ef0fbc33
noncomputable def c2700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2700tl c2700tr
noncomputable def c2700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2700t⟩
theorem c2700tl_closed : every (GhostNGram.checkLocal c2700M c2700S 1) c2700tl.values = true := by
  decide +kernel
theorem c2700tr_closed : every (GhostNGram.checkLocal c2700M c2700S 1) c2700tr.values = true := by
  decide +kernel
theorem c2700t_closed : every (GhostNGram.checkLocal c2700M c2700S 1) c2700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2700tl c2700tr (by decide +kernel) c2700tl_closed c2700tr_closed
noncomputable def c2700 : VerifiedNonhalting4 := ⟨c2700M,
  GhostNGram.check_neverHalts c2700M c2700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2700t_closed)⟩
noncomputable def c2701M : Machine 4 := unpackMachine4 879653237
noncomputable def c2701t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f0c8c3e33f40f1c3c7cfd3f303cccf300cc00c000cc333fcc
noncomputable def c2701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2701t⟩
theorem c2701t_closed : every (GhostNGram.checkLocal c2701M c2701S 1) c2701t.values = true := by
  decide +kernel
noncomputable def c2701 : VerifiedNonhalting4 := ⟨c2701M,
  GhostNGram.check_neverHalts c2701M c2701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2701t_closed)⟩
noncomputable def c2702M : Machine 4 := unpackMachine4 879653337
noncomputable def c2702tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfffd003c4f0fd3f3f433cc000c00c3003c303fcc
noncomputable def c2702tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff330f0f8f0333f0cffff2ff0cbff32fcfc8303e
noncomputable def c2702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c2702tl c2702tr
noncomputable def c2702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2702t⟩
theorem c2702tl_closed : every (GhostNGram.checkLocal c2702M c2702S 2) c2702tl.values = true := by
  decide +kernel
theorem c2702tr_closed : every (GhostNGram.checkLocal c2702M c2702S 2) c2702tr.values = true := by
  decide +kernel
theorem c2702t_closed : every (GhostNGram.checkLocal c2702M c2702S 2) c2702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c2702tl c2702tr (by decide +kernel) c2702tl_closed c2702tr_closed
noncomputable def c2702 : VerifiedNonhalting4 := ⟨c2702M,
  GhostNGram.check_neverHalts c2702M c2702S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2702t_closed)⟩
noncomputable def c2703M : Machine 4 := unpackMachine4 879653437
noncomputable def c2703t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc33f3f40f133f7c323ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c2703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2703t⟩
theorem c2703t_closed : every (GhostNGram.checkLocal c2703M c2703S 1) c2703t.values = true := by
  decide +kernel
noncomputable def c2703 : VerifiedNonhalting4 := ⟨c2703M,
  GhostNGram.check_neverHalts c2703M c2703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2703t_closed)⟩
noncomputable def c2704M : Machine 4 := unpackMachine4 879653457
noncomputable def c2704t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfcfdf0c8c3efff00f100c03fc3ff0cfd
noncomputable def c2704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2704t⟩
theorem c2704t_closed : every (GhostNGram.checkLocal c2704M c2704S 1) c2704t.values = true := by
  decide +kernel
noncomputable def c2704 : VerifiedNonhalting4 := ⟨c2704M,
  GhostNGram.check_neverHalts c2704M c2704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2704t_closed)⟩
noncomputable def c2705M : Machine 4 := unpackMachine4 8559685337
noncomputable def c2705t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f03cc3e33fbcfef0300f100c000c3033c32
noncomputable def c2705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2705t⟩
theorem c2705t_closed : every (GhostNGram.checkLocal c2705M c2705S 1) c2705t.values = true := by
  decide +kernel
noncomputable def c2705 : VerifiedNonhalting4 := ⟨c2705M,
  GhostNGram.check_neverHalts c2705M c2705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2705t_closed)⟩
noncomputable def c2706M : Machine 4 := unpackMachine4 8559685397
noncomputable def c2706t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303c03333fbcfef0ccc3e30cbc32f0300300030c0c03c40fe
noncomputable def c2706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2706t⟩
theorem c2706t_closed : every (GhostNGram.checkLocal c2706M c2706S 1) c2706t.values = true := by
  decide +kernel
noncomputable def c2706 : VerifiedNonhalting4 := ⟨c2706M,
  GhostNGram.check_neverHalts c2706M c2706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2706t_closed)⟩
noncomputable def c2707M : Machine 4 := unpackMachine4 8559685537
noncomputable def c2707tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f3f3c03f3c3c00c03f030f0f3c
noncomputable def c2707tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbc32fcc80f10ff0ffcfff03f1
noncomputable def c2707tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2707tll c2707tlr
noncomputable def c2707tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33fff3fccfcf3f03fffef3f8ffefcf8c3ef0f8f3e33fbc33
noncomputable def c2707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2707tl c2707tr
noncomputable def c2707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2707t⟩
theorem c2707tll_closed : every (GhostNGram.checkLocal c2707M c2707S 1) c2707tll.values = true := by
  decide +kernel
theorem c2707tlr_closed : every (GhostNGram.checkLocal c2707M c2707S 1) c2707tlr.values = true := by
  decide +kernel
theorem c2707tl_closed : every (GhostNGram.checkLocal c2707M c2707S 1) c2707tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2707tll c2707tlr (by decide +kernel) c2707tll_closed c2707tlr_closed
theorem c2707tr_closed : every (GhostNGram.checkLocal c2707M c2707S 1) c2707tr.values = true := by
  decide +kernel
theorem c2707t_closed : every (GhostNGram.checkLocal c2707M c2707S 1) c2707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2707tl c2707tr (by decide +kernel) c2707tl_closed c2707tr_closed
noncomputable def c2707 : VerifiedNonhalting4 := ⟨c2707M,
  GhostNGram.check_neverHalts c2707M c2707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2707t_closed)⟩
noncomputable def c2708M : Machine 4 := unpackMachine4 8559685597
noncomputable def c2708tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f8f3ef3cbc32fcc8c3efcf033c3cf0c3c00c0330f0f00f1
noncomputable def c2708tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33ff0ff3cfc0f033fc33fcccffe33fbcfefff80f3
noncomputable def c2708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2708tl c2708tr
noncomputable def c2708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2708t⟩
theorem c2708tl_closed : every (GhostNGram.checkLocal c2708M c2708S 1) c2708tl.values = true := by
  decide +kernel
theorem c2708tr_closed : every (GhostNGram.checkLocal c2708M c2708S 1) c2708tr.values = true := by
  decide +kernel
theorem c2708t_closed : every (GhostNGram.checkLocal c2708M c2708S 1) c2708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2708tl c2708tr (by decide +kernel) c2708tl_closed c2708tr_closed
noncomputable def c2708 : VerifiedNonhalting4 := ⟨c2708M,
  GhostNGram.check_neverHalts c2708M c2708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2708t_closed)⟩
noncomputable def c2709M : Machine 4 := unpackMachine4 14959741217
noncomputable def c2709tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x7c631d55000168eacf4abc8003d55000a3d5acb400047562810001ab59854000463ab3d0000000ca040fada318e803ebab463a00fa8f568d80000000060179a800018003eb18c63a00005acc281
noncomputable def c2709tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x7da3aacf001fab5ab3c007c63aacf0156000120c002c63a9da000b68ea768abc8000a9f0156001f2980005ad379600011d4de58ab48000382001fab47554055807ab65000a0001638002ead69b2
noncomputable def c2709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2107841877) c2709tl c2709tr
noncomputable def c2709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2d1d463a00f43d5b56b6ad1b46318c40018000), (unpackWindows 5 3 5 0x1579001e02ac0028000), c2709t⟩
theorem c2709tl_closed : every (GhostNGram.checkLocal c2709M c2709S 2) c2709tl.values = true := by
  decide +kernel
theorem c2709tr_closed : every (GhostNGram.checkLocal c2709M c2709S 2) c2709tr.values = true := by
  decide +kernel
theorem c2709t_closed : every (GhostNGram.checkLocal c2709M c2709S 2) c2709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2107841877) c2709tl c2709tr (by decide +kernel) c2709tl_closed c2709tr_closed
noncomputable def c2709 : VerifiedNonhalting4 := ⟨c2709M,
  GhostNGram.check_neverHalts c2709M c2709S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2709t_closed)⟩
noncomputable def c2710M : Machine 4 := unpackMachine4 14959749217
noncomputable def c2710tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbc3230f8ccd00c3c3003c7ccd
noncomputable def c2710tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf3f3cfcfe3cfbf3e33fbc33
noncomputable def c2710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2710tl c2710tr
noncomputable def c2710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2710t⟩
theorem c2710tl_closed : every (GhostNGram.checkLocal c2710M c2710S 1) c2710tl.values = true := by
  decide +kernel
theorem c2710tr_closed : every (GhostNGram.checkLocal c2710M c2710S 1) c2710tr.values = true := by
  decide +kernel
theorem c2710t_closed : every (GhostNGram.checkLocal c2710M c2710S 1) c2710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2710tl c2710tr (by decide +kernel) c2710tl_closed c2710tr_closed
noncomputable def c2710 : VerifiedNonhalting4 := ⟨c2710M,
  GhostNGram.check_neverHalts c2710M c2710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2710t_closed)⟩
noncomputable def c2711M : Machine 4 := unpackMachine4 21359685337
noncomputable def c2711tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcbf32f3c80f13f33fccf0c8ccc3c33f0cf0300300030c0c0c33ccc
noncomputable def c2711tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcffffcff33f3cfc3ffffbcfe3ffbf3ef0f8f3e33fbc33
noncomputable def c2711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2711tl c2711tr
noncomputable def c2711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2711t⟩
theorem c2711tl_closed : every (GhostNGram.checkLocal c2711M c2711S 1) c2711tl.values = true := by
  decide +kernel
theorem c2711tr_closed : every (GhostNGram.checkLocal c2711M c2711S 1) c2711tr.values = true := by
  decide +kernel
theorem c2711t_closed : every (GhostNGram.checkLocal c2711M c2711S 1) c2711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2711tl c2711tr (by decide +kernel) c2711tl_closed c2711tr_closed
noncomputable def c2711 : VerifiedNonhalting4 := ⟨c2711M,
  GhostNGram.check_neverHalts c2711M c2711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2711t_closed)⟩
noncomputable def c2712M : Machine 4 := unpackMachine4 21359685397
noncomputable def c2712tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10f30fccff30ccc00c00f00333ccc
noncomputable def c2712tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3effc8c3ef0fbcf2f0cbf3233c8ff2
noncomputable def c2712tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2712tll c2712tlr
noncomputable def c2712trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f0cc333fcccffe33fbcfe0ffbffe
noncomputable def c2712trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3ff0fc33f3cfccff
noncomputable def c2712tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c2712trl c2712trr
noncomputable def c2712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2712tl c2712tr
noncomputable def c2712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2712t⟩
theorem c2712tll_closed : every (GhostNGram.checkLocal c2712M c2712S 1) c2712tll.values = true := by
  decide +kernel
theorem c2712tlr_closed : every (GhostNGram.checkLocal c2712M c2712S 1) c2712tlr.values = true := by
  decide +kernel
theorem c2712tl_closed : every (GhostNGram.checkLocal c2712M c2712S 1) c2712tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2712tll c2712tlr (by decide +kernel) c2712tll_closed c2712tlr_closed
theorem c2712trl_closed : every (GhostNGram.checkLocal c2712M c2712S 1) c2712trl.values = true := by
  decide +kernel
theorem c2712trr_closed : every (GhostNGram.checkLocal c2712M c2712S 1) c2712trr.values = true := by
  decide +kernel
theorem c2712tr_closed : every (GhostNGram.checkLocal c2712M c2712S 1) c2712tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c2712trl c2712trr (by decide +kernel) c2712trl_closed c2712trr_closed
theorem c2712t_closed : every (GhostNGram.checkLocal c2712M c2712S 1) c2712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2712tl c2712tr (by decide +kernel) c2712tl_closed c2712tr_closed
noncomputable def c2712 : VerifiedNonhalting4 := ⟨c2712M,
  GhostNGram.check_neverHalts c2712M c2712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2712t_closed)⟩
noncomputable def c2713M : Machine 4 := unpackMachine4 21359685537
noncomputable def c2713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13ff3ffc03c7cfc00c03f033f03fc
noncomputable def c2713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fcffe30f8cfef3fbc33
noncomputable def c2713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2713tl c2713tr
noncomputable def c2713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2713t⟩
theorem c2713tl_closed : every (GhostNGram.checkLocal c2713M c2713S 1) c2713tl.values = true := by
  decide +kernel
theorem c2713tr_closed : every (GhostNGram.checkLocal c2713M c2713S 1) c2713tr.values = true := by
  decide +kernel
theorem c2713t_closed : every (GhostNGram.checkLocal c2713M c2713S 1) c2713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2713tl c2713tr (by decide +kernel) c2713tl_closed c2713tr_closed
noncomputable def c2713 : VerifiedNonhalting4 := ⟨c2713M,
  GhostNGram.check_neverHalts c2713M c2713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2713t_closed)⟩
noncomputable def c2714M : Machine 4 := unpackMachine4 21359685597
noncomputable def c2714tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbffc03c43f1f3f03fc00c03f033f0ffc
noncomputable def c2714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0cc3f333fbcfe3ffbc3f
noncomputable def c2714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2714tl c2714tr
noncomputable def c2714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2714t⟩
theorem c2714tl_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714tl.values = true := by
  decide +kernel
theorem c2714tr_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714tr.values = true := by
  decide +kernel
theorem c2714t_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2714tl c2714tr (by decide +kernel) c2714tl_closed c2714tr_closed
noncomputable def c2714 : VerifiedNonhalting4 := ⟨c2714M,
  GhostNGram.check_neverHalts c2714M c2714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2714t_closed)⟩
noncomputable def c2715M : Machine 4 := unpackMachine4 8559845237
noncomputable def c2715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c7cf13c33f0c03c4c0cf0300f000c3030c3c030c
noncomputable def c2715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fcfef0cfc0f30fbc3e3fc7ff1f0c8cfe
noncomputable def c2715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2715tl c2715tr
noncomputable def c2715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2715t⟩
theorem c2715tl_closed : every (GhostNGram.checkLocal c2715M c2715S 1) c2715tl.values = true := by
  decide +kernel
theorem c2715tr_closed : every (GhostNGram.checkLocal c2715M c2715S 1) c2715tr.values = true := by
  decide +kernel
theorem c2715t_closed : every (GhostNGram.checkLocal c2715M c2715S 1) c2715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2715tl c2715tr (by decide +kernel) c2715tl_closed c2715tr_closed
noncomputable def c2715 : VerifiedNonhalting4 := ⟨c2715M,
  GhostNGram.check_neverHalts c2715M c2715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2715t_closed)⟩
noncomputable def c2716M : Machine 4 := unpackMachine4 8559845257
noncomputable def c2716t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccff0c8c3ef0cff0c03c730c00c030c3c330f1
noncomputable def c2716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2716t⟩
theorem c2716t_closed : every (GhostNGram.checkLocal c2716M c2716S 1) c2716t.values = true := by
  decide +kernel
noncomputable def c2716 : VerifiedNonhalting4 := ⟨c2716M,
  GhostNGram.check_neverHalts c2716M c2716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2716t_closed)⟩
noncomputable def c2717M : Machine 4 := unpackMachine4 8559845277
noncomputable def c2717tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c8c3ec0cbc3203c8f0cfc33c0c00c0c0c0c300f1
noncomputable def c2717tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cff3ffcfc0f33cfcf333fbcfef0cc3f3
noncomputable def c2717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2717tl c2717tr
noncomputable def c2717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2717t⟩
theorem c2717tl_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717tl.values = true := by
  decide +kernel
theorem c2717tr_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717tr.values = true := by
  decide +kernel
theorem c2717t_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2717tl c2717tr (by decide +kernel) c2717tl_closed c2717tr_closed
noncomputable def c2717 : VerifiedNonhalting4 := ⟨c2717M,
  GhostNGram.check_neverHalts c2717M c2717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2717t_closed)⟩
noncomputable def c2718M : Machine 4 := unpackMachine4 8559845297
noncomputable def c2718t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf03ccc3ef0cf0f3c3c7f0c03c730c00c030c3c33c32
noncomputable def c2718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2718t⟩
theorem c2718t_closed : every (GhostNGram.checkLocal c2718M c2718S 1) c2718t.values = true := by
  decide +kernel
noncomputable def c2718 : VerifiedNonhalting4 := ⟨c2718M,
  GhostNGram.check_neverHalts c2718M c2718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2718t_closed)⟩
noncomputable def c2719M : Machine 4 := unpackMachine4 8559845337
noncomputable def c2719tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc3ef3cbc32fccbff2fc3030c3c30c0c00c000cf0300f1
noncomputable def c2719tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccff03ff0ff33ff33f3cfffefcfbcfef0cfff3
noncomputable def c2719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2719tl c2719tr
noncomputable def c2719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2719t⟩
theorem c2719tl_closed : every (GhostNGram.checkLocal c2719M c2719S 1) c2719tl.values = true := by
  decide +kernel
theorem c2719tr_closed : every (GhostNGram.checkLocal c2719M c2719S 1) c2719tr.values = true := by
  decide +kernel
theorem c2719t_closed : every (GhostNGram.checkLocal c2719M c2719S 1) c2719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2719tl c2719tr (by decide +kernel) c2719tl_closed c2719tr_closed
noncomputable def c2719 : VerifiedNonhalting4 := ⟨c2719M,
  GhostNGram.check_neverHalts c2719M c2719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2719t_closed)⟩
noncomputable def c2720M : Machine 4 := unpackMachine4 8559845377
noncomputable def c2720tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf8c3ef0fbff2fccbcf200f8032fc300f10c300303033c0c3c33c32
noncomputable def c2720tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcffc3fff3f03cccf03ccf33fcccc33f3fbffef0cfcf3
noncomputable def c2720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2720tl c2720tr
noncomputable def c2720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2720t⟩
theorem c2720tl_closed : every (GhostNGram.checkLocal c2720M c2720S 1) c2720tl.values = true := by
  decide +kernel
theorem c2720tr_closed : every (GhostNGram.checkLocal c2720M c2720S 1) c2720tr.values = true := by
  decide +kernel
theorem c2720t_closed : every (GhostNGram.checkLocal c2720M c2720S 1) c2720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2720tl c2720tr (by decide +kernel) c2720tl_closed c2720tr_closed
noncomputable def c2720 : VerifiedNonhalting4 := ⟨c2720M,
  GhostNGram.check_neverHalts c2720M c2720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2720t_closed)⟩
noncomputable def c2721M : Machine 4 := unpackMachine4 8559845397
noncomputable def c2721tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3030c3c30c0c00c03300033c0c
noncomputable def c2721tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbff230fbf3230cbc323ccbcf2
noncomputable def c2721tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2721tll c2721tlr
noncomputable def c2721trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3cc033fcfbcfefffbc33
noncomputable def c2721trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3c0cf303fc0ffc3cccf
noncomputable def c2721tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c2721trl c2721trr
noncomputable def c2721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2721tl c2721tr
noncomputable def c2721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2721t⟩
theorem c2721tll_closed : every (GhostNGram.checkLocal c2721M c2721S 1) c2721tll.values = true := by
  decide +kernel
theorem c2721tlr_closed : every (GhostNGram.checkLocal c2721M c2721S 1) c2721tlr.values = true := by
  decide +kernel
theorem c2721tl_closed : every (GhostNGram.checkLocal c2721M c2721S 1) c2721tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2721tll c2721tlr (by decide +kernel) c2721tll_closed c2721tlr_closed
theorem c2721trl_closed : every (GhostNGram.checkLocal c2721M c2721S 1) c2721trl.values = true := by
  decide +kernel
theorem c2721trr_closed : every (GhostNGram.checkLocal c2721M c2721S 1) c2721trr.values = true := by
  decide +kernel
theorem c2721tr_closed : every (GhostNGram.checkLocal c2721M c2721S 1) c2721tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c2721trl c2721trr (by decide +kernel) c2721trl_closed c2721trr_closed
theorem c2721t_closed : every (GhostNGram.checkLocal c2721M c2721S 1) c2721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2721tl c2721tr (by decide +kernel) c2721tl_closed c2721tr_closed
noncomputable def c2721 : VerifiedNonhalting4 := ⟨c2721M,
  GhostNGram.check_neverHalts c2721M c2721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2721t_closed)⟩
noncomputable def c2722M : Machine 4 := unpackMachine4 8559845457
noncomputable def c2722t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fc3ef0c8c3ef0cc0f133c4f3c00c033cfcf3cf1
noncomputable def c2722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2722t⟩
theorem c2722t_closed : every (GhostNGram.checkLocal c2722M c2722S 1) c2722t.values = true := by
  decide +kernel
noncomputable def c2722 : VerifiedNonhalting4 := ⟨c2722M,
  GhostNGram.check_neverHalts c2722M c2722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2722t_closed)⟩
noncomputable def c2723M : Machine 4 := unpackMachine4 8559845477
noncomputable def c2723tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3e3fcbff233cbc32fccbcf2fcf033c3cf0c3c00c0330f0f00f1
noncomputable def c2723tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf333fc0ffc3fccff3cfc33fccfcfe3cfbf3efffbff3
noncomputable def c2723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2723tl c2723tr
noncomputable def c2723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2723t⟩
theorem c2723tl_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723tl.values = true := by
  decide +kernel
theorem c2723tr_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723tr.values = true := by
  decide +kernel
theorem c2723t_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2723tl c2723tr (by decide +kernel) c2723tl_closed c2723tr_closed
noncomputable def c2723 : VerifiedNonhalting4 := ⟨c2723M,
  GhostNGram.check_neverHalts c2723M c2723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2723t_closed)⟩
noncomputable def c2724M : Machine 4 := unpackMachine4 8559845497
noncomputable def c2724t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33ccf3f0fbc33f3cc0f1f0c8f3c00c033cfcf0c3e
noncomputable def c2724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2724t⟩
theorem c2724t_closed : every (GhostNGram.checkLocal c2724M c2724S 1) c2724t.values = true := by
  decide +kernel
noncomputable def c2724 : VerifiedNonhalting4 := ⟨c2724M,
  GhostNGram.check_neverHalts c2724M c2724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2724t_closed)⟩
noncomputable def c2725M : Machine 4 := unpackMachine4 8559845537
noncomputable def c2725tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc0cf0f3cfcf0c3c00c00f00fc3c3c
noncomputable def c2725tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf20fc7c32fccbffcf3f03fc3ff00f1
noncomputable def c2725tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c2725tll c2725tlr
noncomputable def c2725trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f3f8ffefffbf3e30fbc3e3cf8cfe
noncomputable def c2725trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0ff3cfff3f03cccf
noncomputable def c2725tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c2725trl c2725trr
noncomputable def c2725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2725tl c2725tr
noncomputable def c2725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2725t⟩
theorem c2725tll_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725tll.values = true := by
  decide +kernel
theorem c2725tlr_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725tlr.values = true := by
  decide +kernel
theorem c2725tl_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c2725tll c2725tlr (by decide +kernel) c2725tll_closed c2725tlr_closed
theorem c2725trl_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725trl.values = true := by
  decide +kernel
theorem c2725trr_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725trr.values = true := by
  decide +kernel
theorem c2725tr_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c2725trl c2725trr (by decide +kernel) c2725trl_closed c2725trr_closed
theorem c2725t_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2725tl c2725tr (by decide +kernel) c2725tl_closed c2725tr_closed
noncomputable def c2725 : VerifiedNonhalting4 := ⟨c2725M,
  GhostNGram.check_neverHalts c2725M c2725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2725t_closed)⟩
noncomputable def c2726M : Machine 4 := unpackMachine4 8559845577
noncomputable def c2726tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f3cfcf3c3c00c003c30f033c
noncomputable def c2726tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfbc3e3cfbff2fcc80f2f3c8c3e
noncomputable def c2726tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2726tll c2726tlr
noncomputable def c2726trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cfffe33fbcfe3ffbc33
noncomputable def c2726trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0f303fc0f3c3cccf
noncomputable def c2726tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c2726trl c2726trr
noncomputable def c2726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2726tl c2726tr
noncomputable def c2726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2726t⟩
theorem c2726tll_closed : every (GhostNGram.checkLocal c2726M c2726S 1) c2726tll.values = true := by
  decide +kernel
theorem c2726tlr_closed : every (GhostNGram.checkLocal c2726M c2726S 1) c2726tlr.values = true := by
  decide +kernel
theorem c2726tl_closed : every (GhostNGram.checkLocal c2726M c2726S 1) c2726tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2726tll c2726tlr (by decide +kernel) c2726tll_closed c2726tlr_closed
theorem c2726trl_closed : every (GhostNGram.checkLocal c2726M c2726S 1) c2726trl.values = true := by
  decide +kernel
theorem c2726trr_closed : every (GhostNGram.checkLocal c2726M c2726S 1) c2726trr.values = true := by
  decide +kernel
theorem c2726tr_closed : every (GhostNGram.checkLocal c2726M c2726S 1) c2726tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c2726trl c2726trr (by decide +kernel) c2726trl_closed c2726trr_closed
theorem c2726t_closed : every (GhostNGram.checkLocal c2726M c2726S 1) c2726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2726tl c2726tr (by decide +kernel) c2726tl_closed c2726tr_closed
noncomputable def c2726 : VerifiedNonhalting4 := ⟨c2726M,
  GhostNGram.check_neverHalts c2726M c2726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2726t_closed)⟩
noncomputable def c2727M : Machine 4 := unpackMachine4 8559845597
noncomputable def c2727tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3e30fbc3ef3cbc32fccbff2fcf033c3cf0c3c00c0330f0f00f1
noncomputable def c2727tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333ff0f033fccfffcc0f3f3cfc33f3fbffefccfc0f
noncomputable def c2727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2727tl c2727tr
noncomputable def c2727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2727t⟩
theorem c2727tl_closed : every (GhostNGram.checkLocal c2727M c2727S 1) c2727tl.values = true := by
  decide +kernel
theorem c2727tr_closed : every (GhostNGram.checkLocal c2727M c2727S 1) c2727tr.values = true := by
  decide +kernel
theorem c2727t_closed : every (GhostNGram.checkLocal c2727M c2727S 1) c2727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2727tl c2727tr (by decide +kernel) c2727tl_closed c2727tr_closed
noncomputable def c2727 : VerifiedNonhalting4 := ⟨c2727M,
  GhostNGram.check_neverHalts c2727M c2727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2727t_closed)⟩
noncomputable def c2728M : Machine 4 := unpackMachine4 14959845337
noncomputable def c2728t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3ef0cccfff0300f100c000c3033c32
noncomputable def c2728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2728t⟩
theorem c2728t_closed : every (GhostNGram.checkLocal c2728M c2728S 1) c2728t.values = true := by
  decide +kernel
noncomputable def c2728 : VerifiedNonhalting4 := ⟨c2728M,
  GhostNGram.check_neverHalts c2728M c2728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2728t_closed)⟩
noncomputable def c2729M : Machine 4 := unpackMachine4 14959845537
noncomputable def c2729tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ffc3fff0f3fcfcff00ffc3c3f3f0fc000c00ff0fc0f033fc
noncomputable def c2729tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffcf0333c3fcf3ff0c0f833fe003c40ff1fc0c83ffe
noncomputable def c2729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262140) c2729tl c2729tr
noncomputable def c2729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2729t⟩
theorem c2729tl_closed : every (GhostNGram.checkLocal c2729M c2729S 2) c2729tl.values = true := by
  decide +kernel
theorem c2729tr_closed : every (GhostNGram.checkLocal c2729M c2729S 2) c2729tr.values = true := by
  decide +kernel
theorem c2729t_closed : every (GhostNGram.checkLocal c2729M c2729S 2) c2729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262140) c2729tl c2729tr (by decide +kernel) c2729tl_closed c2729tr_closed
noncomputable def c2729 : VerifiedNonhalting4 := ⟨c2729M,
  GhostNGram.check_neverHalts c2729M c2729S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2729t_closed)⟩
noncomputable def c2730M : Machine 4 := unpackMachine4 21359845237
noncomputable def c2730t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0cccfff0c80f1c3c4c3e3f303cccf300cc00c000cc333fcc
noncomputable def c2730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2730t⟩
theorem c2730t_closed : every (GhostNGram.checkLocal c2730M c2730S 1) c2730t.values = true := by
  decide +kernel
noncomputable def c2730 : VerifiedNonhalting4 := ⟨c2730M,
  GhostNGram.check_neverHalts c2730M c2730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2730t_closed)⟩
noncomputable def c2731M : Machine 4 := unpackMachine4 21359845277
noncomputable def c2731tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13f33fcc03c43cc00c00ccc3333cc
noncomputable def c2731tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0ccc3f33ff0fe00f8c3e03f8c33
noncomputable def c2731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2731tl c2731tr
noncomputable def c2731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2731t⟩
theorem c2731tl_closed : every (GhostNGram.checkLocal c2731M c2731S 1) c2731tl.values = true := by
  decide +kernel
theorem c2731tr_closed : every (GhostNGram.checkLocal c2731M c2731S 1) c2731tr.values = true := by
  decide +kernel
theorem c2731t_closed : every (GhostNGram.checkLocal c2731M c2731S 1) c2731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2731tl c2731tr (by decide +kernel) c2731tl_closed c2731tr_closed
noncomputable def c2731 : VerifiedNonhalting4 := ⟨c2731M,
  GhostNGram.check_neverHalts c2731M c2731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2731t_closed)⟩
noncomputable def c2732M : Machine 4 := unpackMachine4 21359845337
noncomputable def c2732tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3030c3c30c0c00c03300033c0c
noncomputable def c2732tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbc32fccbfccf3303cc3f300f1
noncomputable def c2732tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c2732tll c2732tlr
noncomputable def c2732tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3fffcfc3f33fff33fffbc33fcf8c3ef0f8f3ef3fbcf3
noncomputable def c2732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2732tl c2732tr
noncomputable def c2732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2732t⟩
theorem c2732tll_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732tll.values = true := by
  decide +kernel
theorem c2732tlr_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732tlr.values = true := by
  decide +kernel
theorem c2732tl_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c2732tll c2732tlr (by decide +kernel) c2732tll_closed c2732tlr_closed
theorem c2732tr_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732tr.values = true := by
  decide +kernel
theorem c2732t_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2732tl c2732tr (by decide +kernel) c2732tl_closed c2732tr_closed
noncomputable def c2732 : VerifiedNonhalting4 := ⟨c2732M,
  GhostNGram.check_neverHalts c2732M c2732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2732t_closed)⟩
noncomputable def c2733M : Machine 4 := unpackMachine4 21359845377
noncomputable def c2733tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfbc3e0cfbff2fccbcf230fbc32ff300f10f300303333ccc3f30332
noncomputable def c2733tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcffff3f0fccfff3cc0f333cfc33f3fbffefcccff3
noncomputable def c2733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2733tl c2733tr
noncomputable def c2733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2733t⟩
theorem c2733tl_closed : every (GhostNGram.checkLocal c2733M c2733S 1) c2733tl.values = true := by
  decide +kernel
theorem c2733tr_closed : every (GhostNGram.checkLocal c2733M c2733S 1) c2733tr.values = true := by
  decide +kernel
theorem c2733t_closed : every (GhostNGram.checkLocal c2733M c2733S 1) c2733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2733tl c2733tr (by decide +kernel) c2733tl_closed c2733tr_closed
noncomputable def c2733 : VerifiedNonhalting4 := ⟨c2733M,
  GhostNGram.check_neverHalts c2733M c2733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2733t_closed)⟩
noncomputable def c2734M : Machine 4 := unpackMachine4 21359845397
noncomputable def c2734tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccf3303cc3f300cc00c00f00fc0ccc
noncomputable def c2734tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e3fcbff230f8cf20fc7c32fccbcf2
noncomputable def c2734tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2734tll c2734tlr
noncomputable def c2734trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f0cc333fcccffefcf8cfef3fbffe
noncomputable def c2734trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffff3ff0fc33f3cfccff
noncomputable def c2734tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c2734trl c2734trr
noncomputable def c2734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2734tl c2734tr
noncomputable def c2734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2734t⟩
theorem c2734tll_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734tll.values = true := by
  decide +kernel
theorem c2734tlr_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734tlr.values = true := by
  decide +kernel
theorem c2734tl_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2734tll c2734tlr (by decide +kernel) c2734tll_closed c2734tlr_closed
theorem c2734trl_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734trl.values = true := by
  decide +kernel
theorem c2734trr_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734trr.values = true := by
  decide +kernel
theorem c2734tr_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c2734trl c2734trr (by decide +kernel) c2734trl_closed c2734trr_closed
theorem c2734t_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2734tl c2734tr (by decide +kernel) c2734tl_closed c2734tr_closed
noncomputable def c2734 : VerifiedNonhalting4 := ⟨c2734M,
  GhostNGram.check_neverHalts c2734M c2734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2734t_closed)⟩
noncomputable def c2735M : Machine 4 := unpackMachine4 21359845477
noncomputable def c2735t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffcfef0f8cfef0cfc32fff00f10ff003033f3cfc3ff0c3e
noncomputable def c2735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2735t⟩
theorem c2735t_closed : every (GhostNGram.checkLocal c2735M c2735S 1) c2735t.values = true := by
  decide +kernel
noncomputable def c2735 : VerifiedNonhalting4 := ⟨c2735M,
  GhostNGram.check_neverHalts c2735M c2735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2735t_closed)⟩
noncomputable def c2736M : Machine 4 := unpackMachine4 21359845497
noncomputable def c2736t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3ef0cccfffff00f100c03fc3ff3c32
noncomputable def c2736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2736t⟩
theorem c2736t_closed : every (GhostNGram.checkLocal c2736M c2736S 1) c2736t.values = true := by
  decide +kernel
noncomputable def c2736 : VerifiedNonhalting4 := ⟨c2736M,
  GhostNGram.check_neverHalts c2736M c2736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2736t_closed)⟩
noncomputable def c2737M : Machine 4 := unpackMachine4 21359845537
noncomputable def c2737tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13ff3ffc03c7cfc00c03f033f03fc
noncomputable def c2737tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffccfff3ffc3330f8cfe3ffbc3f
noncomputable def c2737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2737tl c2737tr
noncomputable def c2737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2737t⟩
theorem c2737tl_closed : every (GhostNGram.checkLocal c2737M c2737S 1) c2737tl.values = true := by
  decide +kernel
theorem c2737tr_closed : every (GhostNGram.checkLocal c2737M c2737S 1) c2737tr.values = true := by
  decide +kernel
theorem c2737t_closed : every (GhostNGram.checkLocal c2737M c2737S 1) c2737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2737tl c2737tr (by decide +kernel) c2737tl_closed c2737tr_closed
noncomputable def c2737 : VerifiedNonhalting4 := ⟨c2737M,
  GhostNGram.check_neverHalts c2737M c2737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2737t_closed)⟩
noncomputable def c2738M : Machine 4 := unpackMachine4 21359845577
noncomputable def c2738tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f80f1f0c83f20ff0ffc00c0cfcf3f3ffc
noncomputable def c2738tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0cc3f30ff8ffefffbc3f
noncomputable def c2738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2738tl c2738tr
noncomputable def c2738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2738t⟩
theorem c2738tl_closed : every (GhostNGram.checkLocal c2738M c2738S 1) c2738tl.values = true := by
  decide +kernel
theorem c2738tr_closed : every (GhostNGram.checkLocal c2738M c2738S 1) c2738tr.values = true := by
  decide +kernel
theorem c2738t_closed : every (GhostNGram.checkLocal c2738M c2738S 1) c2738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2738tl c2738tr (by decide +kernel) c2738tl_closed c2738tr_closed
noncomputable def c2738 : VerifiedNonhalting4 := ⟨c2738M,
  GhostNGram.check_neverHalts c2738M c2738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2738t_closed)⟩
noncomputable def c2739M : Machine 4 := unpackMachine4 21359845597
noncomputable def c2739tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbffc03c43f1f3f03fc00c03f033f0ffc
noncomputable def c2739tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcfc3f33f8ffef0cccff
noncomputable def c2739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2739tl c2739tr
noncomputable def c2739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2739t⟩
theorem c2739tl_closed : every (GhostNGram.checkLocal c2739M c2739S 1) c2739tl.values = true := by
  decide +kernel
theorem c2739tr_closed : every (GhostNGram.checkLocal c2739M c2739S 1) c2739tr.values = true := by
  decide +kernel
theorem c2739t_closed : every (GhostNGram.checkLocal c2739M c2739S 1) c2739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2739tl c2739tr (by decide +kernel) c2739tl_closed c2739tr_closed
noncomputable def c2739 : VerifiedNonhalting4 := ⟨c2739M,
  GhostNGram.check_neverHalts c2739M c2739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2739t_closed)⟩
noncomputable def c2740M : Machine 4 := unpackMachine4 1069461257
noncomputable def c2740t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3330fb033cf340cd0f34c0200340f1c3c4ccc00c0cf000c700d
noncomputable def c2740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2740t⟩
theorem c2740t_closed : every (GhostNGram.checkLocal c2740M c2740S 1) c2740t.values = true := by
  decide +kernel
noncomputable def c2740 : VerifiedNonhalting4 := ⟨c2740M,
  GhostNGram.check_neverHalts c2740M c2740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2740t_closed)⟩
noncomputable def c2741M : Machine 4 := unpackMachine4 2348837257
noncomputable def c2741tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf10fc40f1c3c4cf1c3c0ccc00c303003c3ccc
noncomputable def c2741tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fcfe00cfc3330fbc3e3fc7ff1c034cfe
noncomputable def c2741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2741tl c2741tr
noncomputable def c2741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2741t⟩
theorem c2741tl_closed : every (GhostNGram.checkLocal c2741M c2741S 1) c2741tl.values = true := by
  decide +kernel
theorem c2741tr_closed : every (GhostNGram.checkLocal c2741M c2741S 1) c2741tr.values = true := by
  decide +kernel
theorem c2741t_closed : every (GhostNGram.checkLocal c2741M c2741S 1) c2741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2741tl c2741tr (by decide +kernel) c2741tl_closed c2741tr_closed
noncomputable def c2741 : VerifiedNonhalting4 := ⟨c2741M,
  GhostNGram.check_neverHalts c2741M c2741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2741t_closed)⟩
noncomputable def c2742M : Machine 4 := unpackMachine4 11308837257
noncomputable def c2742tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc4ccc00c00f0c3c3ccc
noncomputable def c2742tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff3f8033f0cfc3effc700d30f8cfe
noncomputable def c2742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2742tl c2742tr
noncomputable def c2742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2742t⟩
theorem c2742tl_closed : every (GhostNGram.checkLocal c2742M c2742S 1) c2742tl.values = true := by
  decide +kernel
theorem c2742tr_closed : every (GhostNGram.checkLocal c2742M c2742S 1) c2742tr.values = true := by
  decide +kernel
theorem c2742t_closed : every (GhostNGram.checkLocal c2742M c2742S 1) c2742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2742tl c2742tr (by decide +kernel) c2742tl_closed c2742tr_closed
noncomputable def c2742 : VerifiedNonhalting4 := ⟨c2742M,
  GhostNGram.check_neverHalts c2742M c2742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2742t_closed)⟩
noncomputable def c2743M : Machine 4 := unpackMachine4 15148837257
noncomputable def c2743tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff1ffc43f103c70f1cfc70f03333c3000c0c3003c3ccc
noncomputable def c2743tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0ffc3f00cfc3300fcc3e33f8ccd03370cdf337cfe
noncomputable def c2743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c2743tl c2743tr
noncomputable def c2743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2743t⟩
theorem c2743tl_closed : every (GhostNGram.checkLocal c2743M c2743S 1) c2743tl.values = true := by
  decide +kernel
theorem c2743tr_closed : every (GhostNGram.checkLocal c2743M c2743S 1) c2743tr.values = true := by
  decide +kernel
theorem c2743t_closed : every (GhostNGram.checkLocal c2743M c2743S 1) c2743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c2743tl c2743tr (by decide +kernel) c2743tl_closed c2743tr_closed
noncomputable def c2743 : VerifiedNonhalting4 := ⟨c2743M,
  GhostNGram.check_neverHalts c2743M c2743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2743t_closed)⟩
noncomputable def c2744M : Machine 4 := unpackMachine4 24108837257
noncomputable def c2744tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc4ccc00c00f0c3c3ccc
noncomputable def c2744tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc033f0cccfeffc700d30fbcfe
noncomputable def c2744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2744tl c2744tr
noncomputable def c2744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2744t⟩
theorem c2744tl_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744tl.values = true := by
  decide +kernel
theorem c2744tr_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744tr.values = true := by
  decide +kernel
theorem c2744t_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2744tl c2744tr (by decide +kernel) c2744tl_closed c2744tr_closed
noncomputable def c2744 : VerifiedNonhalting4 := ⟨c2744M,
  GhostNGram.check_neverHalts c2744M c2744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2744t_closed)⟩
noncomputable def c2745M : Machine 4 := unpackMachine4 1068853257
noncomputable def c2745t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc33fcccc3e03370cd3cfb00d3f300f13cc003030c0330333330d
noncomputable def c2745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2745t⟩
theorem c2745t_closed : every (GhostNGram.checkLocal c2745M c2745S 1) c2745t.values = true := by
  decide +kernel
noncomputable def c2745 : VerifiedNonhalting4 := ⟨c2745M,
  GhostNGram.check_neverHalts c2745M c2745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2745t_closed)⟩
noncomputable def c2746M : Machine 4 := unpackMachine4 1070621257
noncomputable def c2746tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf0ff3c0f0f03fcc3ff30fc3c3fc303ccc3f030000c0f0303f0c3f330
noncomputable def c2746tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0d3303400f1030c43c31300343ccc000c7fff0fcfc0fff00c3303031
noncomputable def c2746tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c2746tll c2746tlr
noncomputable def c2746trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fcd3ff3433cd0f334fccd3cf343f0d0c3340f0d30c34330d33c34f0cd
noncomputable def c2746trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3333fcccf0330c0f83c3e3f0ccf3320fcc8fc323c0c83c320ccc8ff32
noncomputable def c2746tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c2746trl c2746trr
noncomputable def c2746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c2746tl c2746tr
noncomputable def c2746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2746t⟩
theorem c2746tll_closed : every (GhostNGram.checkLocal c2746M c2746S 2) c2746tll.values = true := by
  decide +kernel
theorem c2746tlr_closed : every (GhostNGram.checkLocal c2746M c2746S 2) c2746tlr.values = true := by
  decide +kernel
theorem c2746tl_closed : every (GhostNGram.checkLocal c2746M c2746S 2) c2746tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c2746tll c2746tlr (by decide +kernel) c2746tll_closed c2746tlr_closed
theorem c2746trl_closed : every (GhostNGram.checkLocal c2746M c2746S 2) c2746trl.values = true := by
  decide +kernel
theorem c2746trr_closed : every (GhostNGram.checkLocal c2746M c2746S 2) c2746trr.values = true := by
  decide +kernel
theorem c2746tr_closed : every (GhostNGram.checkLocal c2746M c2746S 2) c2746tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c2746trl c2746trr (by decide +kernel) c2746trl_closed c2746trr_closed
theorem c2746t_closed : every (GhostNGram.checkLocal c2746M c2746S 2) c2746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c2746tl c2746tr (by decide +kernel) c2746tl_closed c2746tr_closed
noncomputable def c2746 : VerifiedNonhalting4 := ⟨c2746M,
  GhostNGram.check_neverHalts c2746M c2746S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2746t_closed)⟩
noncomputable def c2747M : Machine 4 := unpackMachine4 1069829257
noncomputable def c2747t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33c034c0230f803100c000c33300f1
noncomputable def c2747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2747t⟩
theorem c2747t_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747t.values = true := by
  decide +kernel
noncomputable def c2747 : VerifiedNonhalting4 := ⟨c2747M,
  GhostNGram.check_neverHalts c2747M c2747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2747t_closed)⟩
noncomputable def c2748M : Machine 4 := unpackMachine4 1071589257
noncomputable def c2748t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc33fcccc3e0cc8f323cfb0cdcc340cd03c40303330fccc034c32
noncomputable def c2748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2748t⟩
theorem c2748t_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748t.values = true := by
  decide +kernel
noncomputable def c2748 : VerifiedNonhalting4 := ⟨c2748M,
  GhostNGram.check_neverHalts c2748M c2748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2748t_closed)⟩
noncomputable def c2749M : Machine 4 := unpackMachine4 2348877257
noncomputable def c2749tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f3300f133c40cc00c303003c0ccc
noncomputable def c2749tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f00ccc33f0cfc3e003700d30f8cfe
noncomputable def c2749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2749tl c2749tr
noncomputable def c2749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2749t⟩
theorem c2749tl_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749tl.values = true := by
  decide +kernel
theorem c2749tr_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749tr.values = true := by
  decide +kernel
theorem c2749t_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2749tl c2749tr (by decide +kernel) c2749tl_closed c2749tr_closed
noncomputable def c2749 : VerifiedNonhalting4 := ⟨c2749M,
  GhostNGram.check_neverHalts c2749M c2749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2749t_closed)⟩
noncomputable def c2750M : Machine 4 := unpackMachine4 11308877257
noncomputable def c2750t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc0f00ccc3e33f8c3300340f10fc40cc00c00f0333300d
noncomputable def c2750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2750t⟩
theorem c2750t_closed : every (GhostNGram.checkLocal c2750M c2750S 1) c2750t.values = true := by
  decide +kernel
noncomputable def c2750 : VerifiedNonhalting4 := ⟨c2750M,
  GhostNGram.check_neverHalts c2750M c2750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2750t_closed)⟩
noncomputable def c2751M : Machine 4 := unpackMachine4 15148877257
noncomputable def c2751tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc0fcf00cfc0f0f0000c3f030003c00cf0
noncomputable def c2751tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3400f100fc400cc0ffc0fff0fffc030cc
noncomputable def c2751tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c2751tll c2751tlr
noncomputable def c2751trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3f8303e0c3f83fcd3c33433cd03f34ffcd
noncomputable def c2751trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcfc0f3f0fcfcf03f0c0ccf03303ccc333f
noncomputable def c2751tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c2751trl c2751trr
noncomputable def c2751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c2751tl c2751tr
noncomputable def c2751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2751t⟩
theorem c2751tll_closed : every (GhostNGram.checkLocal c2751M c2751S 2) c2751tll.values = true := by
  decide +kernel
theorem c2751tlr_closed : every (GhostNGram.checkLocal c2751M c2751S 2) c2751tlr.values = true := by
  decide +kernel
theorem c2751tl_closed : every (GhostNGram.checkLocal c2751M c2751S 2) c2751tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c2751tll c2751tlr (by decide +kernel) c2751tll_closed c2751tlr_closed
theorem c2751trl_closed : every (GhostNGram.checkLocal c2751M c2751S 2) c2751trl.values = true := by
  decide +kernel
theorem c2751trr_closed : every (GhostNGram.checkLocal c2751M c2751S 2) c2751trr.values = true := by
  decide +kernel
theorem c2751tr_closed : every (GhostNGram.checkLocal c2751M c2751S 2) c2751tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c2751trl c2751trr (by decide +kernel) c2751trl_closed c2751trr_closed
theorem c2751t_closed : every (GhostNGram.checkLocal c2751M c2751S 2) c2751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c2751tl c2751tr (by decide +kernel) c2751tl_closed c2751tr_closed
noncomputable def c2751 : VerifiedNonhalting4 := ⟨c2751M,
  GhostNGram.check_neverHalts c2751M c2751S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2751t_closed)⟩
noncomputable def c2752M : Machine 4 := unpackMachine4 24108877257
noncomputable def c2752t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc3f00ccc3e33f8c3300340f10fc40cc00c00f0333300d
noncomputable def c2752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2752t⟩
theorem c2752t_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752t.values = true := by
  decide +kernel
noncomputable def c2752 : VerifiedNonhalting4 := ⟨c2752M,
  GhostNGram.check_neverHalts c2752M c2752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2752t_closed)⟩
noncomputable def c2753M : Machine 4 := unpackMachine4 1069533257
noncomputable def c2753tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c4c0c00c0c3033c0ccc
noncomputable def c2753tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc3ec0cf3fd03f70fd0ff4c02
noncomputable def c2753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c2753tl c2753tr
noncomputable def c2753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2753t⟩
theorem c2753tl_closed : every (GhostNGram.checkLocal c2753M c2753S 1) c2753tl.values = true := by
  decide +kernel
theorem c2753tr_closed : every (GhostNGram.checkLocal c2753M c2753S 1) c2753tr.values = true := by
  decide +kernel
theorem c2753t_closed : every (GhostNGram.checkLocal c2753M c2753S 1) c2753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c2753tl c2753tr (by decide +kernel) c2753tl_closed c2753tr_closed
noncomputable def c2753 : VerifiedNonhalting4 := ⟨c2753M,
  GhostNGram.check_neverHalts c2753M c2753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2753t_closed)⟩
noncomputable def c2754M : Machine 4 := unpackMachine4 1069541257
noncomputable def c2754tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f7c3103c70f13333ccc00c0cf0f3c0c31
noncomputable def c2754tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfc0230fb033cff4ffd33f7cfd0ff7ffd
noncomputable def c2754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2754tl c2754tr
noncomputable def c2754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2754t⟩
theorem c2754tl_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754tl.values = true := by
  decide +kernel
theorem c2754tr_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754tr.values = true := by
  decide +kernel
theorem c2754t_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2754tl c2754tr (by decide +kernel) c2754tl_closed c2754tr_closed
noncomputable def c2754 : VerifiedNonhalting4 := ⟨c2754M,
  GhostNGram.check_neverHalts c2754M c2754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2754t_closed)⟩
noncomputable def c2755M : Machine 4 := unpackMachine4 2348933257
noncomputable def c2755tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xab95db16a0cae40045a80ab945b16a0cae516c5a800005daf180000000006032b90000180000116bc600ab900116a0
noncomputable def c2755tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2af376be8b32bcc5afa2c000b76be8b0002c5afa2c000a001e8b0abc8007a2ccaf2001e8b0abcc5afa2c
noncomputable def c2755tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3485732640416) c2755tlll c2755tllr
noncomputable def c2755tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2af316c5b432b90017434000b16c5b432b95db14342ae516c50d32b945b14342ae576c50d0ab90017434
noncomputable def c2755tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd78ca072bc80176d00000000ca0400280176d0000b76c5b40abcddb16d0caf376c5b40abc80176d0
noncomputable def c2755tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3486646998736) c2755tlrl c2755tlrr
noncomputable def c2755tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3486672157228) c2755tll c2755tlr
noncomputable def c2755trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x172402ed8c501680bb62f579a02ed8bd5c90d8b631405a362d8bd00000bb5e5405a0000b9d5e680002e7579a362d8bd
noncomputable def c2755trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1560bb5f94055b62d7e55e56d8b5f95795b62dcc9015608b7325795822dcc90156d8b732572400008dd
noncomputable def c2755trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1620679081161) c2755trll c2755trlr
noncomputable def c2755trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xcaf316c56db2bc80115b62af316c56d8002ddaf58e000a000163b2bc800058e000b16bd638abc80115b6
noncomputable def c2755trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5e560bb651d79580009475e56d8b651c055b62d93fcaf376c56d805580003835e560000e0c05582ed93f
noncomputable def c2755trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 737893094838) c2755trrl c2755trrr
noncomputable def c2755tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1620682135525) c2755trl c2755trr
noncomputable def c2755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 56809365) c2755tl c2755tr
noncomputable def c2755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x17bb6316c4008ddaf8b5e0bb5b168000), (unpackWindows 8 3 5 0xcaf255e72b915725e5602ac0028000), c2755t⟩
theorem c2755tlll_closed : every (GhostNGram.checkLocal c2755M c2755S 2) c2755tlll.values = true := by
  decide +kernel
theorem c2755tllr_closed : every (GhostNGram.checkLocal c2755M c2755S 2) c2755tllr.values = true := by
  decide +kernel
theorem c2755tll_closed : every (GhostNGram.checkLocal c2755M c2755S 2) c2755tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3485732640416) c2755tlll c2755tllr (by decide +kernel) c2755tlll_closed c2755tllr_closed
theorem c2755tlrl_closed : every (GhostNGram.checkLocal c2755M c2755S 2) c2755tlrl.values = true := by
  decide +kernel
theorem c2755tlrr_closed : every (GhostNGram.checkLocal c2755M c2755S 2) c2755tlrr.values = true := by
  decide +kernel
theorem c2755tlr_closed : every (GhostNGram.checkLocal c2755M c2755S 2) c2755tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3486646998736) c2755tlrl c2755tlrr (by decide +kernel) c2755tlrl_closed c2755tlrr_closed
theorem c2755tl_closed : every (GhostNGram.checkLocal c2755M c2755S 2) c2755tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3486672157228) c2755tll c2755tlr (by decide +kernel) c2755tll_closed c2755tlr_closed
theorem c2755trll_closed : every (GhostNGram.checkLocal c2755M c2755S 2) c2755trll.values = true := by
  decide +kernel
theorem c2755trlr_closed : every (GhostNGram.checkLocal c2755M c2755S 2) c2755trlr.values = true := by
  decide +kernel
theorem c2755trl_closed : every (GhostNGram.checkLocal c2755M c2755S 2) c2755trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1620679081161) c2755trll c2755trlr (by decide +kernel) c2755trll_closed c2755trlr_closed
theorem c2755trrl_closed : every (GhostNGram.checkLocal c2755M c2755S 2) c2755trrl.values = true := by
  decide +kernel
theorem c2755trrr_closed : every (GhostNGram.checkLocal c2755M c2755S 2) c2755trrr.values = true := by
  decide +kernel
theorem c2755trr_closed : every (GhostNGram.checkLocal c2755M c2755S 2) c2755trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 737893094838) c2755trrl c2755trrr (by decide +kernel) c2755trrl_closed c2755trrr_closed
theorem c2755tr_closed : every (GhostNGram.checkLocal c2755M c2755S 2) c2755tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1620682135525) c2755trl c2755trr (by decide +kernel) c2755trl_closed c2755trr_closed
theorem c2755t_closed : every (GhostNGram.checkLocal c2755M c2755S 2) c2755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 56809365) c2755tl c2755tr (by decide +kernel) c2755tl_closed c2755tr_closed
noncomputable def c2755 : VerifiedNonhalting4 := ⟨c2755M,
  GhostNGram.check_neverHalts c2755M c2755S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2755t_closed)⟩
noncomputable def c2756M : Machine 4 := unpackMachine4 3628933257
noncomputable def c2756tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c03df03f40ff103f3000f1300f40ff03ffc0f0f0000c030f03cfc030cc
noncomputable def c2756tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3cffcf0fff8f0333c33c3ffd0c0f80ffdf0ff433fdf3ff433fe
noncomputable def c2756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2756tl c2756tr
noncomputable def c2756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2756t⟩
theorem c2756tl_closed : every (GhostNGram.checkLocal c2756M c2756S 2) c2756tl.values = true := by
  decide +kernel
theorem c2756tr_closed : every (GhostNGram.checkLocal c2756M c2756S 2) c2756tr.values = true := by
  decide +kernel
theorem c2756t_closed : every (GhostNGram.checkLocal c2756M c2756S 2) c2756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2756tl c2756tr (by decide +kernel) c2756tl_closed c2756tr_closed
noncomputable def c2756 : VerifiedNonhalting4 := ⟨c2756M,
  GhostNGram.check_neverHalts c2756M c2756S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2756t_closed)⟩
noncomputable def c2757M : Machine 4 := unpackMachine4 15148933257
noncomputable def c2757tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xbb5e5400035e32810000d8b5e5400280176d02ae6005d0d0002c5b16d00000000ca04ab98011434000a001e8b0002c5b9a2c2ae60045a800000000180000116bc6000005daf1802ae716c5a80ab9c5b1434
noncomputable def c2757tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5582ed9bf015608b66fc055b62d9bf000b76bd638002800058e000b16bd6380558000383016808b6394055b62dccd5cd00002375734362d8c55cd00002315734022d8c5015608b733405a362d8e5
noncomputable def c2757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24159194013) c2757tl c2757tr
noncomputable def c2757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x178b620046ed7c5af05dad8b41168000), (unpackWindows 4 3 5 0x2ae602ac0028000), c2757t⟩
theorem c2757tl_closed : every (GhostNGram.checkLocal c2757M c2757S 2) c2757tl.values = true := by
  decide +kernel
theorem c2757tr_closed : every (GhostNGram.checkLocal c2757M c2757S 2) c2757tr.values = true := by
  decide +kernel
theorem c2757t_closed : every (GhostNGram.checkLocal c2757M c2757S 2) c2757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24159194013) c2757tl c2757tr (by decide +kernel) c2757tl_closed c2757tr_closed
noncomputable def c2757 : VerifiedNonhalting4 := ⟨c2757M,
  GhostNGram.check_neverHalts c2757M c2757S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2757t_closed)⟩
noncomputable def c2758M : Machine 4 := unpackMachine4 16428933257
noncomputable def c2758tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0f4c03df00f400f103f30ffcc03fc4f0cc3ffc030cc3cfc000300c3c0f0f003fc0f3cc
noncomputable def c2758tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fffcf0ff3cffc3ffe0c0f833fe3c0cc3ffd03ff7cffd0cff7f0fd00ff7c3fdfcff7fffd
noncomputable def c2758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c2758tl c2758tr
noncomputable def c2758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2758t⟩
theorem c2758tl_closed : every (GhostNGram.checkLocal c2758M c2758S 2) c2758tl.values = true := by
  decide +kernel
theorem c2758tr_closed : every (GhostNGram.checkLocal c2758M c2758S 2) c2758tr.values = true := by
  decide +kernel
theorem c2758t_closed : every (GhostNGram.checkLocal c2758M c2758S 2) c2758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c2758tl c2758tr (by decide +kernel) c2758tl_closed c2758tr_closed
noncomputable def c2758 : VerifiedNonhalting4 := ⟨c2758M,
  GhostNGram.check_neverHalts c2758M c2758S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2758t_closed)⟩
noncomputable def c2759M : Machine 4 := unpackMachine4 1069909257
noncomputable def c2759t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccc230f80f100c030c333303d
noncomputable def c2759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2759t⟩
theorem c2759t_closed : every (GhostNGram.checkLocal c2759M c2759S 1) c2759t.values = true := by
  decide +kernel
noncomputable def c2759 : VerifiedNonhalting4 := ⟨c2759M,
  GhostNGram.check_neverHalts c2759M c2759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2759t_closed)⟩
noncomputable def c2760M : Machine 4 := unpackMachine4 1070069257
noncomputable def c2760tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc0f433dccf433100c0ccc3f300f1
noncomputable def c2760tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f0cff33f3ccc3e0308cc23f08f3e
noncomputable def c2760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2760tl c2760tr
noncomputable def c2760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2760t⟩
theorem c2760tl_closed : every (GhostNGram.checkLocal c2760M c2760S 1) c2760tl.values = true := by
  decide +kernel
theorem c2760tr_closed : every (GhostNGram.checkLocal c2760M c2760S 1) c2760tr.values = true := by
  decide +kernel
theorem c2760t_closed : every (GhostNGram.checkLocal c2760M c2760S 1) c2760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2760tl c2760tr (by decide +kernel) c2760tl_closed c2760tr_closed
noncomputable def c2760 : VerifiedNonhalting4 := ⟨c2760M,
  GhostNGram.check_neverHalts c2760M c2760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2760t_closed)⟩
noncomputable def c2761M : Machine 4 := unpackMachine4 2348957257
noncomputable def c2761tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2af800565b0abe02b596c002156fe5900028007b2c0000d4b7f000086dbf9642af95db6490abe56ad9242af9bab6490000036d714000000006000006f6d1802af80ab6490abe6f6d924
noncomputable def c2761tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1575ab7fc0055eeadff02af9bdee5b0abe037b96c2af95dee5b005582adff02af95aee5b0abe001b96c2af80aee5b0abe577596c2af9bad65b0abe037596c2af9bdd65b0abe6ebb96c
noncomputable def c2761tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 738288425324) c2761tlll c2761tllr
noncomputable def c2761tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5f255dd76d57c96f75db55f25bad76d57c902b5db55f255ad76d57c90375db5000bb6ff2b405b0000d9d000b56ff2b40006da32810157bdb7fc00000003281000096fca057c90015db5
noncomputable def c2761tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x17c90375ad55f255dd6b557c956b5ad55f240056b557c902b5ad55f25bad6b557c9577bdb55f25bdef6d57c96ebbdb55f240aef6d57c956bbdb55f240def6d57c90000ad5
noncomputable def c2761tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1879162293) c2761tlrl c2761tlrr
noncomputable def c2761tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23042908144) c2761tll c2761tlr
noncomputable def c2761trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5f240dd6bb57c95775aed5f255ad6bb57c90015aed5f240ad6bb57c96eb5aed5f25bdeeb557c9037bad55f255deeb557c956bbad55f24006eb557c902bbad55f25baeeb557c90000aed
noncomputable def c2761trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1096f6d4fd000a00016381096ead4fd04240ab53f410956ad4fd04255db53f57c9037baed5f255deebb57c956bbaed5f24006ebb57c902bbaed5f25baeebb57c96f7baed
noncomputable def c2761trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1634620365549) c2761trll c2761trlr
noncomputable def c2761trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xdedaec00855a96cb01575def8dc055eebbe3701560def8dc055ef7be3701560aef8dc055d5a9e370157b6a78dc0558000383000bbdb5638002b52d5fe0000dfe605c055d6bbe37
noncomputable def c2761trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xabe6f7b6cb000a006db6cabe6ebb6cb2af80aedb2cabe56bb6cb2af95dedb2cabe03756cb2af95dd5b2cabe56b56cb2af80055b2cabe02b56cb2af9bad5b2cabe6f756cb
noncomputable def c2761trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2262472395) c2761trrl c2761trrr
noncomputable def c2761tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 762762638) c2761trl c2761trr
noncomputable def c2761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1634620365525) c2761tl c2761tr
noncomputable def c2761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 25 3 5 0x6dbfab7fbdeebbd837bdd775aec15d801bdeeb5dd41baeeb5ad6a0ad400aef6daedbbab6b5682ad6a5bb6a6ad48000), (unpackWindows 5 3 5 0x157c002002ac0028000), c2761t⟩
theorem c2761tlll_closed : every (GhostNGram.checkLocal c2761M c2761S 2) c2761tlll.values = true := by
  decide +kernel
theorem c2761tllr_closed : every (GhostNGram.checkLocal c2761M c2761S 2) c2761tllr.values = true := by
  decide +kernel
theorem c2761tll_closed : every (GhostNGram.checkLocal c2761M c2761S 2) c2761tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 738288425324) c2761tlll c2761tllr (by decide +kernel) c2761tlll_closed c2761tllr_closed
theorem c2761tlrl_closed : every (GhostNGram.checkLocal c2761M c2761S 2) c2761tlrl.values = true := by
  decide +kernel
theorem c2761tlrr_closed : every (GhostNGram.checkLocal c2761M c2761S 2) c2761tlrr.values = true := by
  decide +kernel
theorem c2761tlr_closed : every (GhostNGram.checkLocal c2761M c2761S 2) c2761tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1879162293) c2761tlrl c2761tlrr (by decide +kernel) c2761tlrl_closed c2761tlrr_closed
theorem c2761tl_closed : every (GhostNGram.checkLocal c2761M c2761S 2) c2761tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23042908144) c2761tll c2761tlr (by decide +kernel) c2761tll_closed c2761tlr_closed
theorem c2761trll_closed : every (GhostNGram.checkLocal c2761M c2761S 2) c2761trll.values = true := by
  decide +kernel
theorem c2761trlr_closed : every (GhostNGram.checkLocal c2761M c2761S 2) c2761trlr.values = true := by
  decide +kernel
theorem c2761trl_closed : every (GhostNGram.checkLocal c2761M c2761S 2) c2761trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1634620365549) c2761trll c2761trlr (by decide +kernel) c2761trll_closed c2761trlr_closed
theorem c2761trrl_closed : every (GhostNGram.checkLocal c2761M c2761S 2) c2761trrl.values = true := by
  decide +kernel
theorem c2761trrr_closed : every (GhostNGram.checkLocal c2761M c2761S 2) c2761trrr.values = true := by
  decide +kernel
theorem c2761trr_closed : every (GhostNGram.checkLocal c2761M c2761S 2) c2761trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2262472395) c2761trrl c2761trrr (by decide +kernel) c2761trrl_closed c2761trrr_closed
theorem c2761tr_closed : every (GhostNGram.checkLocal c2761M c2761S 2) c2761tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 762762638) c2761trl c2761trr (by decide +kernel) c2761trl_closed c2761trr_closed
theorem c2761t_closed : every (GhostNGram.checkLocal c2761M c2761S 2) c2761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1634620365525) c2761tl c2761tr (by decide +kernel) c2761tl_closed c2761tr_closed
noncomputable def c2761 : VerifiedNonhalting4 := ⟨c2761M,
  GhostNGram.check_neverHalts c2761M c2761S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2761t_closed)⟩
noncomputable def c2762M : Machine 4 := unpackMachine4 3628957257
noncomputable def c2762tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c40fcc0ff3003cc000c00ff00c33033cc
noncomputable def c2762tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0ff403fd30ff4c0fd300f7c03d003f7c0fd
noncomputable def c2762tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c2762tll c2762tlr
noncomputable def c2762trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3ccf0330c3cc33fe33ff7cffd0c0f83ffe
noncomputable def c2762trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3cf0cf3cf3c3ff30cfccf3f303fccfff3
noncomputable def c2762tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c2762trl c2762trr
noncomputable def c2762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2762tl c2762tr
noncomputable def c2762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2762t⟩
theorem c2762tll_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762tll.values = true := by
  decide +kernel
theorem c2762tlr_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762tlr.values = true := by
  decide +kernel
theorem c2762tl_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c2762tll c2762tlr (by decide +kernel) c2762tll_closed c2762tlr_closed
theorem c2762trl_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762trl.values = true := by
  decide +kernel
theorem c2762trr_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762trr.values = true := by
  decide +kernel
theorem c2762tr_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c2762trl c2762trr (by decide +kernel) c2762trl_closed c2762trr_closed
theorem c2762t_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2762tl c2762tr (by decide +kernel) c2762tl_closed c2762tr_closed
noncomputable def c2762 : VerifiedNonhalting4 := ⟨c2762M,
  GhostNGram.check_neverHalts c2762M c2762S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2762t_closed)⟩
noncomputable def c2763M : Machine 4 := unpackMachine4 11308957257
noncomputable def c2763tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff73fdc0f40fdc3f4fcc03c4ccc00c03f00f303f1
noncomputable def c2763tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcf3fcfff3f03ccf3f3ccffe3cf8cfef0cc3f3
noncomputable def c2763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2763tl c2763tr
noncomputable def c2763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2763t⟩
theorem c2763tl_closed : every (GhostNGram.checkLocal c2763M c2763S 1) c2763tl.values = true := by
  decide +kernel
theorem c2763tr_closed : every (GhostNGram.checkLocal c2763M c2763S 1) c2763tr.values = true := by
  decide +kernel
theorem c2763t_closed : every (GhostNGram.checkLocal c2763M c2763S 1) c2763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2763tl c2763tr (by decide +kernel) c2763tl_closed c2763tr_closed
noncomputable def c2763 : VerifiedNonhalting4 := ⟨c2763M,
  GhostNGram.check_neverHalts c2763M c2763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2763t_closed)⟩
noncomputable def c2764M : Machine 4 := unpackMachine4 15148957257
noncomputable def c2764tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a6e08d5d50002c6ab9242a6e0055d5000056ab6140000000060000056ab18000000aad8500028007924
noncomputable def c2764tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca04054c62bc5c015358af170a9bd6b57542a6f58d5d50a9b82b57542a6f1ad5d50054822bc5c
noncomputable def c2764tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 729010100052) c2764tlll c2764tllr
noncomputable def c2764tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4ddc000235400646b5aad00195ad6ab40595635aad016408d6ab40594635aad00180ad6ab4a9c56b1aad2a700ac6ab4a9c46b1aad2a7118c6ab40590000a9d2a700046ab4a9c0231aad2a7158c6ab40060015aad
noncomputable def c2764tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89535105) c2764tll c2764tlr
noncomputable def c2764trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1520000e0c002800048e000b5aad23937746b58d54ddd58d635537702b58d54ddd5ad635537702358d54ddd5ac635537700158d54ddc0ac635537702318d54ddd18c635537756318d54ddd1ac635537746358d5
noncomputable def c2764trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x15358d578c05482355e3015318d578c00280155cb2a6f1ac56eca9bd6b15bb000b1ad572ca9bd6315bb2a6e08c56eca9bc6315bb00015ad56cc054c6b5baf01535ad6ebc00002b55b32a6e00456eca9b82b15bb
noncomputable def c2764tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22685637551) c2764trl c2764trr
noncomputable def c2764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1337613949141) c2764tl c2764tr
noncomputable def c2764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xad6b1ad415ad6358c6a08d400ad6b18d620ac6b18c63104620046b558000), (unpackWindows 4 3 5 0x2a6e02a40028000), c2764t⟩
theorem c2764tlll_closed : every (GhostNGram.checkLocal c2764M c2764S 2) c2764tlll.values = true := by
  decide +kernel
theorem c2764tllr_closed : every (GhostNGram.checkLocal c2764M c2764S 2) c2764tllr.values = true := by
  decide +kernel
theorem c2764tll_closed : every (GhostNGram.checkLocal c2764M c2764S 2) c2764tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 729010100052) c2764tlll c2764tllr (by decide +kernel) c2764tlll_closed c2764tllr_closed
theorem c2764tlr_closed : every (GhostNGram.checkLocal c2764M c2764S 2) c2764tlr.values = true := by
  decide +kernel
theorem c2764tl_closed : every (GhostNGram.checkLocal c2764M c2764S 2) c2764tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89535105) c2764tll c2764tlr (by decide +kernel) c2764tll_closed c2764tlr_closed
theorem c2764trl_closed : every (GhostNGram.checkLocal c2764M c2764S 2) c2764trl.values = true := by
  decide +kernel
theorem c2764trr_closed : every (GhostNGram.checkLocal c2764M c2764S 2) c2764trr.values = true := by
  decide +kernel
theorem c2764tr_closed : every (GhostNGram.checkLocal c2764M c2764S 2) c2764tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22685637551) c2764trl c2764trr (by decide +kernel) c2764trl_closed c2764trr_closed
theorem c2764t_closed : every (GhostNGram.checkLocal c2764M c2764S 2) c2764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1337613949141) c2764tl c2764tr (by decide +kernel) c2764tl_closed c2764tr_closed
noncomputable def c2764 : VerifiedNonhalting4 := ⟨c2764M,
  GhostNGram.check_neverHalts c2764M c2764S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2764t_closed)⟩
noncomputable def c2765M : Machine 4 := unpackMachine4 16428957257
noncomputable def c2765tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3f4c03dfc0f400fd00f3000f1000c00ff00c3300ff1
noncomputable def c2765tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffc03f33c3fcf3ff0fff8f033ffff4303e0cff830f3
noncomputable def c2765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c2765tl c2765tr
noncomputable def c2765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2765t⟩
theorem c2765tl_closed : every (GhostNGram.checkLocal c2765M c2765S 2) c2765tl.values = true := by
  decide +kernel
theorem c2765tr_closed : every (GhostNGram.checkLocal c2765M c2765S 2) c2765tr.values = true := by
  decide +kernel
theorem c2765t_closed : every (GhostNGram.checkLocal c2765M c2765S 2) c2765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c2765tl c2765tr (by decide +kernel) c2765tl_closed c2765tr_closed
noncomputable def c2765 : VerifiedNonhalting4 := ⟨c2765M,
  GhostNGram.check_neverHalts c2765M c2765S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2765t_closed)⟩
noncomputable def c2766M : Machine 4 := unpackMachine4 24108957257
noncomputable def c2766tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0fc703d03f43cc00c03f033300f1
noncomputable def c2766tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fccf333f8ffef0cc3f3
noncomputable def c2766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2766tl c2766tr
noncomputable def c2766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2766t⟩
theorem c2766tl_closed : every (GhostNGram.checkLocal c2766M c2766S 1) c2766tl.values = true := by
  decide +kernel
theorem c2766tr_closed : every (GhostNGram.checkLocal c2766M c2766S 1) c2766tr.values = true := by
  decide +kernel
theorem c2766t_closed : every (GhostNGram.checkLocal c2766M c2766S 1) c2766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2766tl c2766tr (by decide +kernel) c2766tl_closed c2766tr_closed
noncomputable def c2766 : VerifiedNonhalting4 := ⟨c2766M,
  GhostNGram.check_neverHalts c2766M c2766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2766t_closed)⟩
noncomputable def c2767M : Machine 4 := unpackMachine4 3629765297
noncomputable def c2767tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c7ccc00c7031003300c00c00f0c3c0ccc
noncomputable def c2767tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300ff03fcfe00cfc333008c3ecfc4ff1ffc4cfe
noncomputable def c2767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2767tl c2767tr
noncomputable def c2767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2767t⟩
theorem c2767tl_closed : every (GhostNGram.checkLocal c2767M c2767S 1) c2767tl.values = true := by
  decide +kernel
theorem c2767tr_closed : every (GhostNGram.checkLocal c2767M c2767S 1) c2767tr.values = true := by
  decide +kernel
theorem c2767t_closed : every (GhostNGram.checkLocal c2767M c2767S 1) c2767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2767tl c2767tr (by decide +kernel) c2767tl_closed c2767tr_closed
noncomputable def c2767 : VerifiedNonhalting4 := ⟨c2767M,
  GhostNGram.check_neverHalts c2767M c2767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2767t_closed)⟩
noncomputable def c2768M : Machine 4 := unpackMachine4 4909445297
noncomputable def c2768tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc70f10fc73f13333ccc00c00f0c3c00f1
noncomputable def c2768tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f00cfc33c03ccfe000b00230fbcfe
noncomputable def c2768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2768tl c2768tr
noncomputable def c2768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2768t⟩
theorem c2768tl_closed : every (GhostNGram.checkLocal c2768M c2768S 1) c2768tl.values = true := by
  decide +kernel
theorem c2768tr_closed : every (GhostNGram.checkLocal c2768M c2768S 1) c2768tr.values = true := by
  decide +kernel
theorem c2768t_closed : every (GhostNGram.checkLocal c2768M c2768S 1) c2768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2768tl c2768tr (by decide +kernel) c2768tl_closed c2768tr_closed
noncomputable def c2768 : VerifiedNonhalting4 := ⟨c2768M,
  GhostNGram.check_neverHalts c2768M c2768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2768t_closed)⟩
noncomputable def c2769M : Machine 4 := unpackMachine4 4909765297
noncomputable def c2769t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33c03cc3ef3c4002f0f80f1c3c4ccc00c3030f330cf1
noncomputable def c2769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2769t⟩
theorem c2769t_closed : every (GhostNGram.checkLocal c2769M c2769S 1) c2769t.values = true := by
  decide +kernel
noncomputable def c2769 : VerifiedNonhalting4 := ⟨c2769M,
  GhostNGram.check_neverHalts c2769M c2769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2769t_closed)⟩
noncomputable def c2770M : Machine 4 := unpackMachine4 6188869297
noncomputable def c2770tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fccf3f303fccc3f3330cc03f30cfccfc3c3c0f03c3c300f0000c000f0303c030cc
noncomputable def c2770tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3cdccf34f3cdfcfc733f13cfc433cdf0fc703f130fc700f1fff3000f100fc433f1
noncomputable def c2770tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65484) c2770tll c2770tlr
noncomputable def c2770trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c033000cf00333c3f830fecc3fbf0fe3fcf83f3ecfcf8cf3e03cfb0f3ef3cfbff3e
noncomputable def c2770trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f3fc3cf00f3c00cfc033f03cf3c03c000f3003cf3f30cfcf33f3fcfcff00f
noncomputable def c2770tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c2770trl c2770trr
noncomputable def c2770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c2770tl c2770tr
noncomputable def c2770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2770t⟩
theorem c2770tll_closed : every (GhostNGram.checkLocal c2770M c2770S 2) c2770tll.values = true := by
  decide +kernel
theorem c2770tlr_closed : every (GhostNGram.checkLocal c2770M c2770S 2) c2770tlr.values = true := by
  decide +kernel
theorem c2770tl_closed : every (GhostNGram.checkLocal c2770M c2770S 2) c2770tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65484) c2770tll c2770tlr (by decide +kernel) c2770tll_closed c2770tlr_closed
theorem c2770trl_closed : every (GhostNGram.checkLocal c2770M c2770S 2) c2770trl.values = true := by
  decide +kernel
theorem c2770trr_closed : every (GhostNGram.checkLocal c2770M c2770S 2) c2770trr.values = true := by
  decide +kernel
theorem c2770tr_closed : every (GhostNGram.checkLocal c2770M c2770S 2) c2770tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c2770trl c2770trr (by decide +kernel) c2770trl_closed c2770trr_closed
theorem c2770t_closed : every (GhostNGram.checkLocal c2770M c2770S 2) c2770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c2770tl c2770tr (by decide +kernel) c2770tl_closed c2770tr_closed
noncomputable def c2770 : VerifiedNonhalting4 := ⟨c2770M,
  GhostNGram.check_neverHalts c2770M c2770S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2770t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part178
