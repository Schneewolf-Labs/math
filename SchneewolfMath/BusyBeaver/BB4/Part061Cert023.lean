import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part061
noncomputable def c2873M : Machine 4 := unpackMachine4 21698245227
noncomputable def c2873t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc32f0cc3cc000000c0330031
noncomputable def c2873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2873t⟩
theorem c2873t_closed : every (GhostNGram.checkLocal c2873M c2873S 1) c2873t.values = true := by
  decide +kernel
noncomputable def c2873 : VerifiedNonhalting4 := ⟨c2873M,
  GhostNGram.check_neverHalts c2873M c2873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2873t_closed)⟩
noncomputable def c2874M : Machine 4 := unpackMachine4 21698253247
noncomputable def c2874t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc32f0cc031000000c0f300cd
noncomputable def c2874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2874t⟩
theorem c2874t_closed : every (GhostNGram.checkLocal c2874M c2874S 1) c2874t.values = true := by
  decide +kernel
noncomputable def c2874 : VerifiedNonhalting4 := ⟨c2874M,
  GhostNGram.check_neverHalts c2874M c2874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2874t_closed)⟩
noncomputable def c2875M : Machine 4 := unpackMachine4 21698261247
noncomputable def c2875t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc32f0cc00d00003cc00c40cd
noncomputable def c2875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2875t⟩
theorem c2875t_closed : every (GhostNGram.checkLocal c2875M c2875S 1) c2875t.values = true := by
  decide +kernel
noncomputable def c2875 : VerifiedNonhalting4 := ⟨c2875M,
  GhostNGram.check_neverHalts c2875M c2875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2875t_closed)⟩
noncomputable def c2876M : Machine 4 := unpackMachine4 21698293247
noncomputable def c2876t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffff3cfc33fccfff330c80cd0f343cc000030000c4f32
noncomputable def c2876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2876t⟩
theorem c2876t_closed : every (GhostNGram.checkLocal c2876M c2876S 1) c2876t.values = true := by
  decide +kernel
noncomputable def c2876 : VerifiedNonhalting4 := ⟨c2876M,
  GhostNGram.check_neverHalts c2876M c2876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2876t_closed)⟩
noncomputable def c2877M : Machine 4 := unpackMachine4 21698309247
noncomputable def c2877tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c83320f340cdc3373cd0cc4fcc00c4ccc00003c00f3300d
noncomputable def c2877tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0fffcf33fcfc3333c8ff233cfff3
noncomputable def c2877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2877tl c2877tr
noncomputable def c2877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2877t⟩
theorem c2877tl_closed : every (GhostNGram.checkLocal c2877M c2877S 1) c2877tl.values = true := by
  decide +kernel
theorem c2877tr_closed : every (GhostNGram.checkLocal c2877M c2877S 1) c2877tr.values = true := by
  decide +kernel
theorem c2877t_closed : every (GhostNGram.checkLocal c2877M c2877S 1) c2877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2877tl c2877tr (by decide +kernel) c2877tl_closed c2877tr_closed
noncomputable def c2877 : VerifiedNonhalting4 := ⟨c2877M,
  GhostNGram.check_neverHalts c2877M c2877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2877t_closed)⟩
noncomputable def c2878M : Machine 4 := unpackMachine4 21698333247
noncomputable def c2878t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc0fd30cbc33cf300310000c0c0f33031
noncomputable def c2878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2878t⟩
theorem c2878t_closed : every (GhostNGram.checkLocal c2878M c2878S 1) c2878t.values = true := by
  decide +kernel
noncomputable def c2878 : VerifiedNonhalting4 := ⟨c2878M,
  GhostNGram.check_neverHalts c2878M c2878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2878t_closed)⟩
noncomputable def c2879M : Machine 4 := unpackMachine4 21698341247
noncomputable def c2879t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3333fcc3203f70fdf0cbc3100c70313f300000f333ccff30c3d
noncomputable def c2879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2879t⟩
theorem c2879t_closed : every (GhostNGram.checkLocal c2879M c2879S 1) c2879t.values = true := by
  decide +kernel
noncomputable def c2879 : VerifiedNonhalting4 := ⟨c2879M,
  GhostNGram.check_neverHalts c2879M c2879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2879t_closed)⟩
noncomputable def c2880M : Machine 4 := unpackMachine4 21698389247
noncomputable def c2880t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3f2f0cc0fd00003cc00c4c32
noncomputable def c2880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2880t⟩
theorem c2880t_closed : every (GhostNGram.checkLocal c2880M c2880S 1) c2880t.values = true := by
  decide +kernel
noncomputable def c2880 : VerifiedNonhalting4 := ⟨c2880M,
  GhostNGram.check_neverHalts c2880M c2880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2880t_closed)⟩
noncomputable def c2881M : Machine 4 := unpackMachine4 21701445267
noncomputable def c2881tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f33000c00f3303cc30f03c3c00000003c0c0f00000c
noncomputable def c2881tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3cc40f31c3cc4cf31fcf3000310cf3333cc3cf330031
noncomputable def c2881tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246732) c2881tll c2881tlr
noncomputable def c2881trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33b33f23cfcbf3f2000c83032cfcc4ff31ffcc433f2
noncomputable def c2881trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3fc30ffcc3fcf0ff3c0cc00ff3033bc0ce0c0cf00ff
noncomputable def c2881tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196814) c2881trl c2881trr
noncomputable def c2881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16177) c2881tl c2881tr
noncomputable def c2881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2881t⟩
theorem c2881tll_closed : every (GhostNGram.checkLocal c2881M c2881S 2) c2881tll.values = true := by
  decide +kernel
theorem c2881tlr_closed : every (GhostNGram.checkLocal c2881M c2881S 2) c2881tlr.values = true := by
  decide +kernel
theorem c2881tl_closed : every (GhostNGram.checkLocal c2881M c2881S 2) c2881tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246732) c2881tll c2881tlr (by decide +kernel) c2881tll_closed c2881tlr_closed
theorem c2881trl_closed : every (GhostNGram.checkLocal c2881M c2881S 2) c2881trl.values = true := by
  decide +kernel
theorem c2881trr_closed : every (GhostNGram.checkLocal c2881M c2881S 2) c2881trr.values = true := by
  decide +kernel
theorem c2881tr_closed : every (GhostNGram.checkLocal c2881M c2881S 2) c2881tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196814) c2881trl c2881trr (by decide +kernel) c2881trl_closed c2881trr_closed
theorem c2881t_closed : every (GhostNGram.checkLocal c2881M c2881S 2) c2881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16177) c2881tl c2881tr (by decide +kernel) c2881tl_closed c2881tr_closed
noncomputable def c2881 : VerifiedNonhalting4 := ⟨c2881M,
  GhostNGram.check_neverHalts c2881M c2881S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2881t_closed)⟩
noncomputable def c2882M : Machine 4 := unpackMachine4 21707845267
noncomputable def c2882tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3303cc30f33c3cc30f03c3c00000003c0c0f0003cc
noncomputable def c2882tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfcc4cf31f3cc43f31c00c40f313cf33f3cc000c70f31
noncomputable def c2882tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209868) c2882tll c2882tlr
noncomputable def c2882trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33bf3f20003b000e0cfcb33f2ffcc400320c0c8f3f2
noncomputable def c2882trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3fc30ffcc3fcf0ff3c0cc00ff3033bc0ce0c0cf00ff
noncomputable def c2882tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196814) c2882trl c2882trr
noncomputable def c2882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65329) c2882tl c2882tr
noncomputable def c2882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2882t⟩
theorem c2882tll_closed : every (GhostNGram.checkLocal c2882M c2882S 2) c2882tll.values = true := by
  decide +kernel
theorem c2882tlr_closed : every (GhostNGram.checkLocal c2882M c2882S 2) c2882tlr.values = true := by
  decide +kernel
theorem c2882tl_closed : every (GhostNGram.checkLocal c2882M c2882S 2) c2882tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209868) c2882tll c2882tlr (by decide +kernel) c2882tll_closed c2882tlr_closed
theorem c2882trl_closed : every (GhostNGram.checkLocal c2882M c2882S 2) c2882trl.values = true := by
  decide +kernel
theorem c2882trr_closed : every (GhostNGram.checkLocal c2882M c2882S 2) c2882trr.values = true := by
  decide +kernel
theorem c2882tr_closed : every (GhostNGram.checkLocal c2882M c2882S 2) c2882tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196814) c2882trl c2882trr (by decide +kernel) c2882trl_closed c2882trr_closed
theorem c2882t_closed : every (GhostNGram.checkLocal c2882M c2882S 2) c2882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65329) c2882tl c2882tr (by decide +kernel) c2882tl_closed c2882tr_closed
noncomputable def c2882 : VerifiedNonhalting4 := ⟨c2882M,
  GhostNGram.check_neverHalts c2882M c2882S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2882t_closed)⟩
noncomputable def c2883M : Machine 4 := unpackMachine4 21711045267
noncomputable def c2883tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfc030f03c3c003f03c0c00000000c03030003c0
noncomputable def c2883tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcc3cf33f3cc03f3003cc0c330f0ccfc33033cc
noncomputable def c2883tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249792) c2883tlll c2883tllr
noncomputable def c2883tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff31fccc40f310fcc43331fff30003100cc4f331
noncomputable def c2883tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc8f3f2fcfcbf0f20c0c830f23c3c833f2
noncomputable def c2883tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261937) c2883tlrl c2883tlrr
noncomputable def c2883tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65484) c2883tll c2883tlr
noncomputable def c2883trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3cef033803ce30f3800cefffc8c00ef0038c0ce
noncomputable def c2883trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfcfc0f30cfccf03333f3bcfcec00ccc0f3
noncomputable def c2883trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4046) c2883trll c2883trlr
noncomputable def c2883trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0ffc03fc30ff3c3fff03f000ff003f3c0fc00ff
noncomputable def c2883trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffc3fff3fffc0fffc0ffcf3fffcfff0fff
noncomputable def c2883trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1023) c2883trrl c2883trrr
noncomputable def c2883tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259059) c2883trl c2883trr
noncomputable def c2883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65522) c2883tl c2883tr
noncomputable def c2883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c2883t⟩
theorem c2883tlll_closed : every (GhostNGram.checkLocal c2883M c2883S 2) c2883tlll.values = true := by
  decide +kernel
theorem c2883tllr_closed : every (GhostNGram.checkLocal c2883M c2883S 2) c2883tllr.values = true := by
  decide +kernel
theorem c2883tll_closed : every (GhostNGram.checkLocal c2883M c2883S 2) c2883tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249792) c2883tlll c2883tllr (by decide +kernel) c2883tlll_closed c2883tllr_closed
theorem c2883tlrl_closed : every (GhostNGram.checkLocal c2883M c2883S 2) c2883tlrl.values = true := by
  decide +kernel
theorem c2883tlrr_closed : every (GhostNGram.checkLocal c2883M c2883S 2) c2883tlrr.values = true := by
  decide +kernel
theorem c2883tlr_closed : every (GhostNGram.checkLocal c2883M c2883S 2) c2883tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261937) c2883tlrl c2883tlrr (by decide +kernel) c2883tlrl_closed c2883tlrr_closed
theorem c2883tl_closed : every (GhostNGram.checkLocal c2883M c2883S 2) c2883tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65484) c2883tll c2883tlr (by decide +kernel) c2883tll_closed c2883tlr_closed
theorem c2883trll_closed : every (GhostNGram.checkLocal c2883M c2883S 2) c2883trll.values = true := by
  decide +kernel
theorem c2883trlr_closed : every (GhostNGram.checkLocal c2883M c2883S 2) c2883trlr.values = true := by
  decide +kernel
theorem c2883trl_closed : every (GhostNGram.checkLocal c2883M c2883S 2) c2883trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4046) c2883trll c2883trlr (by decide +kernel) c2883trll_closed c2883trlr_closed
theorem c2883trrl_closed : every (GhostNGram.checkLocal c2883M c2883S 2) c2883trrl.values = true := by
  decide +kernel
theorem c2883trrr_closed : every (GhostNGram.checkLocal c2883M c2883S 2) c2883trrr.values = true := by
  decide +kernel
theorem c2883trr_closed : every (GhostNGram.checkLocal c2883M c2883S 2) c2883trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1023) c2883trrl c2883trrr (by decide +kernel) c2883trrl_closed c2883trrr_closed
theorem c2883tr_closed : every (GhostNGram.checkLocal c2883M c2883S 2) c2883tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259059) c2883trl c2883trr (by decide +kernel) c2883trl_closed c2883trr_closed
theorem c2883t_closed : every (GhostNGram.checkLocal c2883M c2883S 2) c2883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65522) c2883tl c2883tr (by decide +kernel) c2883tl_closed c2883tr_closed
noncomputable def c2883 : VerifiedNonhalting4 := ⟨c2883M,
  GhostNGram.check_neverHalts c2883M c2883S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2883t_closed)⟩
noncomputable def c2884M : Machine 4 := unpackMachine4 21717445267
noncomputable def c2884t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffff3cfc33fccfff30338c323cc83cc000030000c43ce
noncomputable def c2884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2884t⟩
theorem c2884t_closed : every (GhostNGram.checkLocal c2884M c2884S 1) c2884t.values = true := by
  decide +kernel
noncomputable def c2884 : VerifiedNonhalting4 := ⟨c2884M,
  GhostNGram.check_neverHalts c2884M c2884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2884t_closed)⟩
noncomputable def c2885M : Machine 4 := unpackMachine4 21720645267
noncomputable def c2885tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3313cc403130c7c310f30fcc0000cccf333fcc
noncomputable def c2885tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ff0cef0cfc3ff3cb00e30cbc3233c80ce
noncomputable def c2885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2885tl c2885tr
noncomputable def c2885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2885t⟩
theorem c2885tl_closed : every (GhostNGram.checkLocal c2885M c2885S 1) c2885tl.values = true := by
  decide +kernel
theorem c2885tr_closed : every (GhostNGram.checkLocal c2885M c2885S 1) c2885tr.values = true := by
  decide +kernel
theorem c2885t_closed : every (GhostNGram.checkLocal c2885M c2885S 1) c2885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2885tl c2885tr (by decide +kernel) c2885tl_closed c2885tr_closed
noncomputable def c2885 : VerifiedNonhalting4 := ⟨c2885M,
  GhostNGram.check_neverHalts c2885M c2885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2885t_closed)⟩
noncomputable def c2886M : Machine 4 := unpackMachine4 21723845267
noncomputable def c2886tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0380ce33c83323cc8ff20cc4fcc00c4ccc00003c00f30c32
noncomputable def c2886tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0fffcf33fcfc330f3b3ce33cfff3
noncomputable def c2886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c2886tl c2886tr
noncomputable def c2886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2886t⟩
theorem c2886tl_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886tl.values = true := by
  decide +kernel
theorem c2886tr_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886tr.values = true := by
  decide +kernel
theorem c2886t_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c2886tl c2886tr (by decide +kernel) c2886tl_closed c2886tr_closed
noncomputable def c2886 : VerifiedNonhalting4 := ⟨c2886M,
  GhostNGram.check_neverHalts c2886M c2886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2886t_closed)⟩
noncomputable def c2887M : Machine 4 := unpackMachine4 21727045267
noncomputable def c2887t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fffff333ffcf3fccc0f30fcfc3303383ce30c80000f300313cc8333
noncomputable def c2887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2887t⟩
theorem c2887t_closed : every (GhostNGram.checkLocal c2887M c2887S 1) c2887t.values = true := by
  decide +kernel
noncomputable def c2887 : VerifiedNonhalting4 := ⟨c2887M,
  GhostNGram.check_neverHalts c2887M c2887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2887t_closed)⟩
noncomputable def c2888M : Machine 4 := unpackMachine4 21739845267
noncomputable def c2888t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0cccff03fbc3230fb0fec0c7fcc00c73cc00003cc3f30c32
noncomputable def c2888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2888t⟩
theorem c2888t_closed : every (GhostNGram.checkLocal c2888M c2888S 1) c2888t.values = true := by
  decide +kernel
noncomputable def c2888 : VerifiedNonhalting4 := ⟨c2888M,
  GhostNGram.check_neverHalts c2888M c2888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2888t_closed)⟩
noncomputable def c2889M : Machine 4 := unpackMachine4 21743045267
noncomputable def c2889tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f30c3cc30333c0cc00f33c3c00033303c00000003c030f0300cc
noncomputable def c2889tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf310fcc40f31c3cc4cf31fcf3000310cf3333cc3cf330031
noncomputable def c2889tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246732) c2889tll c2889tlr
noncomputable def c2889trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfec03fbf3f2000fb003e0cfcb33f23fcc7ff310c0c8f3f2
noncomputable def c2889trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fffc3ff00ff0c3ff30ff0c0ff303ff03f830333c0cc00ff
noncomputable def c2889tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c2889trl c2889trr
noncomputable def c2889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212785) c2889tl c2889tr
noncomputable def c2889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2889t⟩
theorem c2889tll_closed : every (GhostNGram.checkLocal c2889M c2889S 2) c2889tll.values = true := by
  decide +kernel
theorem c2889tlr_closed : every (GhostNGram.checkLocal c2889M c2889S 2) c2889tlr.values = true := by
  decide +kernel
theorem c2889tl_closed : every (GhostNGram.checkLocal c2889M c2889S 2) c2889tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246732) c2889tll c2889tlr (by decide +kernel) c2889tll_closed c2889tlr_closed
theorem c2889trl_closed : every (GhostNGram.checkLocal c2889M c2889S 2) c2889trl.values = true := by
  decide +kernel
theorem c2889trr_closed : every (GhostNGram.checkLocal c2889M c2889S 2) c2889trr.values = true := by
  decide +kernel
theorem c2889tr_closed : every (GhostNGram.checkLocal c2889M c2889S 2) c2889tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c2889trl c2889trr (by decide +kernel) c2889trl_closed c2889trr_closed
theorem c2889t_closed : every (GhostNGram.checkLocal c2889M c2889S 2) c2889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212785) c2889tl c2889tr (by decide +kernel) c2889tl_closed c2889tr_closed
noncomputable def c2889 : VerifiedNonhalting4 := ⟨c2889M,
  GhostNGram.check_neverHalts c2889M c2889S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2889t_closed)⟩
noncomputable def c2890M : Machine 4 := unpackMachine4 21755845267
noncomputable def c2890t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc0fef0ccc3200003cc00c43f2
noncomputable def c2890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2890t⟩
theorem c2890t_closed : every (GhostNGram.checkLocal c2890M c2890S 1) c2890t.values = true := by
  decide +kernel
noncomputable def c2890 : VerifiedNonhalting4 := ⟨c2890M,
  GhostNGram.check_neverHalts c2890M c2890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2890t_closed)⟩
noncomputable def c2891M : Machine 4 := unpackMachine4 21759045267
noncomputable def c2891t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0ffbc330fccc3200003cc00c40fe
noncomputable def c2891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2891t⟩
theorem c2891t_closed : every (GhostNGram.checkLocal c2891M c2891S 1) c2891t.values = true := by
  decide +kernel
noncomputable def c2891 : VerifiedNonhalting4 := ⟨c2891M,
  GhostNGram.check_neverHalts c2891M c2891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2891t_closed)⟩
noncomputable def c2892M : Machine 4 := unpackMachine4 21698309287
noncomputable def c2892tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cccf23fc8c320c340323cc80310f30fcc3f0000033003c03330331
noncomputable def c2892tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcffc3fccff0ffff3ff0ff33fffccf33fccfcf3c0fc0ff
noncomputable def c2892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2892tl c2892tr
noncomputable def c2892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2892t⟩
theorem c2892tl_closed : every (GhostNGram.checkLocal c2892M c2892S 1) c2892tl.values = true := by
  decide +kernel
theorem c2892tr_closed : every (GhostNGram.checkLocal c2892M c2892S 1) c2892tr.values = true := by
  decide +kernel
theorem c2892t_closed : every (GhostNGram.checkLocal c2892M c2892S 1) c2892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2892tl c2892tr (by decide +kernel) c2892tl_closed c2892tr_closed
noncomputable def c2892 : VerifiedNonhalting4 := ⟨c2892M,
  GhostNGram.check_neverHalts c2892M c2892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2892t_closed)⟩
noncomputable def c2893M : Machine 4 := unpackMachine4 21698389287
noncomputable def c2893tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc0330ccc0f303c000000c03300fc0
noncomputable def c2893tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccf23fc8f320cc433d30c80f2
noncomputable def c2893tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2893tll c2893tlr
noncomputable def c2893trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3ff0fc33fccff03ff3cfff300fcc3f
noncomputable def c2893trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c2893tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16191) c2893trl c2893trr
noncomputable def c2893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c2893tl c2893tr
noncomputable def c2893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2893t⟩
theorem c2893tll_closed : every (GhostNGram.checkLocal c2893M c2893S 1) c2893tll.values = true := by
  decide +kernel
theorem c2893tlr_closed : every (GhostNGram.checkLocal c2893M c2893S 1) c2893tlr.values = true := by
  decide +kernel
theorem c2893tl_closed : every (GhostNGram.checkLocal c2893M c2893S 1) c2893tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2893tll c2893tlr (by decide +kernel) c2893tll_closed c2893tlr_closed
theorem c2893trl_closed : every (GhostNGram.checkLocal c2893M c2893S 1) c2893trl.values = true := by
  decide +kernel
theorem c2893trr_closed : every (GhostNGram.checkLocal c2893M c2893S 1) c2893trr.values = true := by
  decide +kernel
theorem c2893tr_closed : every (GhostNGram.checkLocal c2893M c2893S 1) c2893tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16191) c2893trl c2893trr (by decide +kernel) c2893trl_closed c2893trr_closed
theorem c2893t_closed : every (GhostNGram.checkLocal c2893M c2893S 1) c2893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c2893tl c2893tr (by decide +kernel) c2893tl_closed c2893tr_closed
noncomputable def c2893 : VerifiedNonhalting4 := ⟨c2893M,
  GhostNGram.check_neverHalts c2893M c2893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2893t_closed)⟩
noncomputable def c2894M : Machine 4 := unpackMachine4 21698245327
noncomputable def c2894t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffffccfcf3ffccc323cc83cc000030000c7c33
noncomputable def c2894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2894t⟩
theorem c2894t_closed : every (GhostNGram.checkLocal c2894M c2894S 1) c2894t.values = true := by
  decide +kernel
noncomputable def c2894 : VerifiedNonhalting4 := ⟨c2894M,
  GhostNGram.check_neverHalts c2894M c2894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2894t_closed)⟩
noncomputable def c2895M : Machine 4 := unpackMachine4 21698309347
noncomputable def c2895tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf23fc8c320c340323cc8fcc00c4ccc00003c00f30331
noncomputable def c2895tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff03fccfff3ffff3f0fff33f0ccf33f3cff3f
noncomputable def c2895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c2895tl c2895tr
noncomputable def c2895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2895t⟩
theorem c2895tl_closed : every (GhostNGram.checkLocal c2895M c2895S 1) c2895tl.values = true := by
  decide +kernel
theorem c2895tr_closed : every (GhostNGram.checkLocal c2895M c2895S 1) c2895tr.values = true := by
  decide +kernel
theorem c2895t_closed : every (GhostNGram.checkLocal c2895M c2895S 1) c2895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c2895tl c2895tr (by decide +kernel) c2895tl_closed c2895tr_closed
noncomputable def c2895 : VerifiedNonhalting4 := ⟨c2895M,
  GhostNGram.check_neverHalts c2895M c2895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2895t_closed)⟩
noncomputable def c2896M : Machine 4 := unpackMachine4 21698389347
noncomputable def c2896tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c8cf20cf4c323cc8fcc00c4ccc00000cc0f30331
noncomputable def c2896tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3fcc3ff0ffcf3f0cff33ffccf3f
noncomputable def c2896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2896tl c2896tr
noncomputable def c2896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2896t⟩
theorem c2896tl_closed : every (GhostNGram.checkLocal c2896M c2896S 1) c2896tl.values = true := by
  decide +kernel
theorem c2896tr_closed : every (GhostNGram.checkLocal c2896M c2896S 1) c2896tr.values = true := by
  decide +kernel
theorem c2896t_closed : every (GhostNGram.checkLocal c2896M c2896S 1) c2896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2896tl c2896tr (by decide +kernel) c2896tl_closed c2896tr_closed
noncomputable def c2896 : VerifiedNonhalting4 := ⟨c2896M,
  GhostNGram.check_neverHalts c2896M c2896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2896t_closed)⟩
noncomputable def c2897M : Machine 4 := unpackMachine4 21701445367
noncomputable def c2897tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc80310cc4c3233303cc00000c00f00fcc
noncomputable def c2897tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fc3ff33ccff33fc830ef0cfc3f
noncomputable def c2897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2897tl c2897tr
noncomputable def c2897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2897t⟩
theorem c2897tl_closed : every (GhostNGram.checkLocal c2897M c2897S 1) c2897tl.values = true := by
  decide +kernel
theorem c2897tr_closed : every (GhostNGram.checkLocal c2897M c2897S 1) c2897tr.values = true := by
  decide +kernel
theorem c2897t_closed : every (GhostNGram.checkLocal c2897M c2897S 1) c2897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2897tl c2897tr (by decide +kernel) c2897tl_closed c2897tr_closed
noncomputable def c2897 : VerifiedNonhalting4 := ⟨c2897M,
  GhostNGram.check_neverHalts c2897M c2897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2897t_closed)⟩
noncomputable def c2898M : Machine 4 := unpackMachine4 21707845367
noncomputable def c2898tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c8cf20cc4c320cc83cc3f300cc00003c03330031
noncomputable def c2898tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcff330ffc333fc830e33cfc3f
noncomputable def c2898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2898tl c2898tr
noncomputable def c2898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2898t⟩
theorem c2898tl_closed : every (GhostNGram.checkLocal c2898M c2898S 1) c2898tl.values = true := by
  decide +kernel
theorem c2898tr_closed : every (GhostNGram.checkLocal c2898M c2898S 1) c2898tr.values = true := by
  decide +kernel
theorem c2898t_closed : every (GhostNGram.checkLocal c2898M c2898S 1) c2898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2898tl c2898tr (by decide +kernel) c2898tl_closed c2898tr_closed
noncomputable def c2898 : VerifiedNonhalting4 := ⟨c2898M,
  GhostNGram.check_neverHalts c2898M c2898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2898t_closed)⟩
noncomputable def c2899M : Machine 4 := unpackMachine4 21711045367
noncomputable def c2899tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf23fc833130c83320f30fcc00003c03330031
noncomputable def c2899tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fc3ff0fccff3f0cc0f333cfc3f
noncomputable def c2899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c2899tl c2899tr
noncomputable def c2899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2899t⟩
theorem c2899tl_closed : every (GhostNGram.checkLocal c2899M c2899S 1) c2899tl.values = true := by
  decide +kernel
theorem c2899tr_closed : every (GhostNGram.checkLocal c2899M c2899S 1) c2899tr.values = true := by
  decide +kernel
theorem c2899t_closed : every (GhostNGram.checkLocal c2899M c2899S 1) c2899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c2899tl c2899tr (by decide +kernel) c2899tl_closed c2899tr_closed
noncomputable def c2899 : VerifiedNonhalting4 := ⟨c2899M,
  GhostNGram.check_neverHalts c2899M c2899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2899t_closed)⟩
noncomputable def c2900M : Machine 4 := unpackMachine4 21717445367
noncomputable def c2900tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff20c38f3230c833233c8fcc00c4ccc00003c00f30331
noncomputable def c2900tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0fffff3f0ffcf3fccccf33fcff3f
noncomputable def c2900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2900tl c2900tr
noncomputable def c2900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2900t⟩
theorem c2900tl_closed : every (GhostNGram.checkLocal c2900M c2900S 1) c2900tl.values = true := by
  decide +kernel
theorem c2900tr_closed : every (GhostNGram.checkLocal c2900M c2900S 1) c2900tr.values = true := by
  decide +kernel
theorem c2900t_closed : every (GhostNGram.checkLocal c2900M c2900S 1) c2900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2900tl c2900tr (by decide +kernel) c2900tl_closed c2900tr_closed
noncomputable def c2900 : VerifiedNonhalting4 := ⟨c2900M,
  GhostNGram.check_neverHalts c2900M c2900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2900t_closed)⟩
noncomputable def c2901M : Machine 4 := unpackMachine4 21720645367
noncomputable def c2901tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff20c38f3230c833233c8fcc00c4ccc00003c00f30331
noncomputable def c2901tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0fffff3f0ffcf3fccccf33fcff3f
noncomputable def c2901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2901tl c2901tr
noncomputable def c2901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2901t⟩
theorem c2901tl_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901tl.values = true := by
  decide +kernel
theorem c2901tr_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901tr.values = true := by
  decide +kernel
theorem c2901t_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2901tl c2901tr (by decide +kernel) c2901tl_closed c2901tr_closed
noncomputable def c2901 : VerifiedNonhalting4 := ⟨c2901M,
  GhostNGram.check_neverHalts c2901M c2901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2901t_closed)⟩
noncomputable def c2902M : Machine 4 := unpackMachine4 21723845367
noncomputable def c2902tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc333fc830e3cc8c320cc8cf20cc4fcc00c4ccc00003c00f30032
noncomputable def c2902tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3fff0fcff3ffcccf33ccff33f3cff3f
noncomputable def c2902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2902tl c2902tr
noncomputable def c2902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2902t⟩
theorem c2902tl_closed : every (GhostNGram.checkLocal c2902M c2902S 1) c2902tl.values = true := by
  decide +kernel
theorem c2902tr_closed : every (GhostNGram.checkLocal c2902M c2902S 1) c2902tr.values = true := by
  decide +kernel
theorem c2902t_closed : every (GhostNGram.checkLocal c2902M c2902S 1) c2902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2902tl c2902tr (by decide +kernel) c2902tl_closed c2902tr_closed
noncomputable def c2902 : VerifiedNonhalting4 := ⟨c2902M,
  GhostNGram.check_neverHalts c2902M c2902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2902t_closed)⟩
noncomputable def c2903M : Machine 4 := unpackMachine4 21727045367
noncomputable def c2903tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3803333c83323cc8ff20cc4fcc00c4ccc00003c00f30c32
noncomputable def c2903tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fff3f33fc3ffffcc3f33fcccf3fccc0f3f3cfc3f
noncomputable def c2903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2903tl c2903tr
noncomputable def c2903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2903t⟩
theorem c2903tl_closed : every (GhostNGram.checkLocal c2903M c2903S 1) c2903tl.values = true := by
  decide +kernel
theorem c2903tr_closed : every (GhostNGram.checkLocal c2903M c2903S 1) c2903tr.values = true := by
  decide +kernel
theorem c2903t_closed : every (GhostNGram.checkLocal c2903M c2903S 1) c2903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2903tl c2903tr (by decide +kernel) c2903tl_closed c2903tr_closed
noncomputable def c2903 : VerifiedNonhalting4 := ⟨c2903M,
  GhostNGram.check_neverHalts c2903M c2903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2903t_closed)⟩
noncomputable def c2904M : Machine 4 := unpackMachine4 21739845367
noncomputable def c2904tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c833130c83320f30fcc00003c03330031
noncomputable def c2904tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff0ffcff30cfbc3333cfc3f
noncomputable def c2904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2904tl c2904tr
noncomputable def c2904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2904t⟩
theorem c2904tl_closed : every (GhostNGram.checkLocal c2904M c2904S 1) c2904tl.values = true := by
  decide +kernel
theorem c2904tr_closed : every (GhostNGram.checkLocal c2904M c2904S 1) c2904tr.values = true := by
  decide +kernel
theorem c2904t_closed : every (GhostNGram.checkLocal c2904M c2904S 1) c2904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2904tl c2904tr (by decide +kernel) c2904tl_closed c2904tr_closed
noncomputable def c2904 : VerifiedNonhalting4 := ⟨c2904M,
  GhostNGram.check_neverHalts c2904M c2904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2904t_closed)⟩
noncomputable def c2905M : Machine 4 := unpackMachine4 21743045367
noncomputable def c2905tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c833130c83320f30fcc00003c03330031
noncomputable def c2905tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff0ffcff30cfbc3333cfc3f
noncomputable def c2905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2905tl c2905tr
noncomputable def c2905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2905t⟩
theorem c2905tl_closed : every (GhostNGram.checkLocal c2905M c2905S 1) c2905tl.values = true := by
  decide +kernel
theorem c2905tr_closed : every (GhostNGram.checkLocal c2905M c2905S 1) c2905tr.values = true := by
  decide +kernel
theorem c2905t_closed : every (GhostNGram.checkLocal c2905M c2905S 1) c2905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2905tl c2905tr (by decide +kernel) c2905tl_closed c2905tr_closed
noncomputable def c2905 : VerifiedNonhalting4 := ⟨c2905M,
  GhostNGram.check_neverHalts c2905M c2905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2905t_closed)⟩
noncomputable def c2906M : Machine 4 := unpackMachine4 21749445367
noncomputable def c2906tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf23fc83320cc4c323cc83cc3f303c000000c03330031
noncomputable def c2906tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfffcfccff0ffcff3ffcccf3f0cff33f3cfc3f
noncomputable def c2906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2906tl c2906tr
noncomputable def c2906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2906t⟩
theorem c2906tl_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906tl.values = true := by
  decide +kernel
theorem c2906tr_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906tr.values = true := by
  decide +kernel
theorem c2906t_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2906tl c2906tr (by decide +kernel) c2906tl_closed c2906tr_closed
noncomputable def c2906 : VerifiedNonhalting4 := ⟨c2906M,
  GhostNGram.check_neverHalts c2906M c2906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2906t_closed)⟩
noncomputable def c2907M : Machine 4 := unpackMachine4 21755845367
noncomputable def c2907tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33e33c8ff23cc8c320cc80f200c43cc3f300cc00003c03330331
noncomputable def c2907tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fff3f33fc3fff0ffff330ffcf3fccccf33fccf3f
noncomputable def c2907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2907tl c2907tr
noncomputable def c2907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2907t⟩
theorem c2907tl_closed : every (GhostNGram.checkLocal c2907M c2907S 1) c2907tl.values = true := by
  decide +kernel
theorem c2907tr_closed : every (GhostNGram.checkLocal c2907M c2907S 1) c2907tr.values = true := by
  decide +kernel
theorem c2907t_closed : every (GhostNGram.checkLocal c2907M c2907S 1) c2907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2907tl c2907tr (by decide +kernel) c2907tl_closed c2907tr_closed
noncomputable def c2907 : VerifiedNonhalting4 := ⟨c2907M,
  GhostNGram.check_neverHalts c2907M c2907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2907t_closed)⟩
noncomputable def c2908M : Machine 4 := unpackMachine4 21759045367
noncomputable def c2908tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfbc3333c83323cc8ff20cc4fcc00c4ccc00003c00f30c32
noncomputable def c2908tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfffcfccff0ffcff3ffcfcf303cccf30fcfc3f
noncomputable def c2908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c2908tl c2908tr
noncomputable def c2908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2908t⟩
theorem c2908tl_closed : every (GhostNGram.checkLocal c2908M c2908S 1) c2908tl.values = true := by
  decide +kernel
theorem c2908tr_closed : every (GhostNGram.checkLocal c2908M c2908S 1) c2908tr.values = true := by
  decide +kernel
theorem c2908t_closed : every (GhostNGram.checkLocal c2908M c2908S 1) c2908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c2908tl c2908tr (by decide +kernel) c2908tl_closed c2908tr_closed
noncomputable def c2908 : VerifiedNonhalting4 := ⟨c2908M,
  GhostNGram.check_neverHalts c2908M c2908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2908t_closed)⟩
noncomputable def c2909M : Machine 4 := unpackMachine4 21698245387
noncomputable def c2909t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0fcc0f3f3cfff30cccf32f0cc03100003cc30cbf33
noncomputable def c2909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2909t⟩
theorem c2909t_closed : every (GhostNGram.checkLocal c2909M c2909S 1) c2909t.values = true := by
  decide +kernel
noncomputable def c2909 : VerifiedNonhalting4 := ⟨c2909M,
  GhostNGram.check_neverHalts c2909M c2909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2909t_closed)⟩
noncomputable def c2910M : Machine 4 := unpackMachine4 21698261427
noncomputable def c2910tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff03fccff0cfc0003c00f0f3cfc
noncomputable def c2910tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3333ffc0d00c70313034c32
noncomputable def c2910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2910tl c2910tr
noncomputable def c2910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2910t⟩
theorem c2910tl_closed : every (GhostNGram.checkLocal c2910M c2910S 1) c2910tl.values = true := by
  decide +kernel
theorem c2910tr_closed : every (GhostNGram.checkLocal c2910M c2910S 1) c2910tr.values = true := by
  decide +kernel
theorem c2910t_closed : every (GhostNGram.checkLocal c2910M c2910S 1) c2910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2910tl c2910tr (by decide +kernel) c2910tl_closed c2910tr_closed
noncomputable def c2910 : VerifiedNonhalting4 := ⟨c2910M,
  GhostNGram.check_neverHalts c2910M c2910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2910t_closed)⟩
noncomputable def c2911M : Machine 4 := unpackMachine4 21698341427
noncomputable def c2911tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc0003c00f0f3cfc
noncomputable def c2911tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3333fcc32f0c4c3df0f7c32
noncomputable def c2911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2911tl c2911tr
noncomputable def c2911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2911t⟩
theorem c2911tl_closed : every (GhostNGram.checkLocal c2911M c2911S 1) c2911tl.values = true := by
  decide +kernel
theorem c2911tr_closed : every (GhostNGram.checkLocal c2911M c2911S 1) c2911tr.values = true := by
  decide +kernel
theorem c2911t_closed : every (GhostNGram.checkLocal c2911M c2911S 1) c2911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2911tl c2911tr (by decide +kernel) c2911tl_closed c2911tr_closed
noncomputable def c2911 : VerifiedNonhalting4 := ⟨c2911M,
  GhostNGram.check_neverHalts c2911M c2911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2911t_closed)⟩
noncomputable def c2912M : Machine 4 := unpackMachine4 21698253447
noncomputable def c2912t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3333fcc323337ccdf0cb031fff0031cff0000c0f03fc3ff0c31
noncomputable def c2912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2912t⟩
theorem c2912t_closed : every (GhostNGram.checkLocal c2912M c2912S 1) c2912t.values = true := by
  decide +kernel
noncomputable def c2912 : VerifiedNonhalting4 := ⟨c2912M,
  GhostNGram.check_neverHalts c2912M c2912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2912t_closed)⟩
noncomputable def c2913M : Machine 4 := unpackMachine4 21698261447
noncomputable def c2913t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fcccd30cbc3300c703100003fccff300d
noncomputable def c2913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2913t⟩
theorem c2913t_closed : every (GhostNGram.checkLocal c2913M c2913S 1) c2913t.values = true := by
  decide +kernel
noncomputable def c2913 : VerifiedNonhalting4 := ⟨c2913M,
  GhostNGram.check_neverHalts c2913M c2913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2913t_closed)⟩
noncomputable def c2914M : Machine 4 := unpackMachine4 21698333447
noncomputable def c2914t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0cbcfd30cbc33f0c7ffc00c43fc0003c3c3ff0cfd
noncomputable def c2914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2914t⟩
theorem c2914t_closed : every (GhostNGram.checkLocal c2914M c2914S 1) c2914t.values = true := by
  decide +kernel
noncomputable def c2914 : VerifiedNonhalting4 := ⟨c2914M,
  GhostNGram.check_neverHalts c2914M c2914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2914t_closed)⟩
noncomputable def c2915M : Machine 4 := unpackMachine4 21698341447
noncomputable def c2915t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0cbcfd30cbc33f0f4031f0c4ffc00003fcfff0cfd
noncomputable def c2915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2915t⟩
theorem c2915t_closed : every (GhostNGram.checkLocal c2915M c2915S 1) c2915t.values = true := by
  decide +kernel
noncomputable def c2915 : VerifiedNonhalting4 := ⟨c2915M,
  GhostNGram.check_neverHalts c2915M c2915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2915t_closed)⟩
noncomputable def c2916M : Machine 4 := unpackMachine4 21701445467
noncomputable def c2916t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fcc32333bc33cff0031000303c0ff3031
noncomputable def c2916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2916t⟩
theorem c2916t_closed : every (GhostNGram.checkLocal c2916M c2916S 1) c2916t.values = true := by
  decide +kernel
noncomputable def c2916 : VerifiedNonhalting4 := ⟨c2916M,
  GhostNGram.check_neverHalts c2916M c2916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2916t_closed)⟩
noncomputable def c2917M : Machine 4 := unpackMachine4 21707845467
noncomputable def c2917tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff303fc30ff3c3fc30f03c3c00000003c0c0f0003fc
noncomputable def c2917tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfcc4cf31f3cc43f31c00c40f313cff3f3fc000c70f31
noncomputable def c2917tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209916) c2917tll c2917tlr
noncomputable def c2917trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33bf3f23003bc00e0cfcb33f2ffcc700320c0c8f3f2
noncomputable def c2917trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3fc30ffcc3fcf0ff3c0cc00ff3c33bf0ce0c0cf00ff
noncomputable def c2917tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c2917trl c2917trr
noncomputable def c2917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65329) c2917tl c2917tr
noncomputable def c2917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2917t⟩
theorem c2917tll_closed : every (GhostNGram.checkLocal c2917M c2917S 2) c2917tll.values = true := by
  decide +kernel
theorem c2917tlr_closed : every (GhostNGram.checkLocal c2917M c2917S 2) c2917tlr.values = true := by
  decide +kernel
theorem c2917tl_closed : every (GhostNGram.checkLocal c2917M c2917S 2) c2917tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209916) c2917tll c2917tlr (by decide +kernel) c2917tll_closed c2917tlr_closed
theorem c2917trl_closed : every (GhostNGram.checkLocal c2917M c2917S 2) c2917trl.values = true := by
  decide +kernel
theorem c2917trr_closed : every (GhostNGram.checkLocal c2917M c2917S 2) c2917trr.values = true := by
  decide +kernel
theorem c2917tr_closed : every (GhostNGram.checkLocal c2917M c2917S 2) c2917tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c2917trl c2917trr (by decide +kernel) c2917trl_closed c2917trr_closed
theorem c2917t_closed : every (GhostNGram.checkLocal c2917M c2917S 2) c2917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65329) c2917tl c2917tr (by decide +kernel) c2917tl_closed c2917tr_closed
noncomputable def c2917 : VerifiedNonhalting4 := ⟨c2917M,
  GhostNGram.check_neverHalts c2917M c2917S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2917t_closed)⟩
noncomputable def c2918M : Machine 4 := unpackMachine4 21717445467
noncomputable def c2918tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff0cfcf3f03fc0cf0f3c0000c3cf0f3f3c
noncomputable def c2918tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffccef0cfc3ff3cbc0e30cbc3233c8cce
noncomputable def c2918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2918tl c2918tr
noncomputable def c2918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2918t⟩
theorem c2918tl_closed : every (GhostNGram.checkLocal c2918M c2918S 1) c2918tl.values = true := by
  decide +kernel
theorem c2918tr_closed : every (GhostNGram.checkLocal c2918M c2918S 1) c2918tr.values = true := by
  decide +kernel
theorem c2918t_closed : every (GhostNGram.checkLocal c2918M c2918S 1) c2918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2918tl c2918tr (by decide +kernel) c2918tl_closed c2918tr_closed
noncomputable def c2918 : VerifiedNonhalting4 := ⟨c2918M,
  GhostNGram.check_neverHalts c2918M c2918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2918t_closed)⟩
noncomputable def c2919M : Machine 4 := unpackMachine4 21723845467
noncomputable def c2919tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80310cc43fc00003c033f0ffc
noncomputable def c2919tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3bc0e0c3800e3cc8cf23fc8c0e
noncomputable def c2919tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2919tll c2919tlr
noncomputable def c2919trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccfc333ccffce333bcce3f38c33
noncomputable def c2919trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffc0ffffcfc3ffcfccff
noncomputable def c2919tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2919trl c2919trr
noncomputable def c2919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c2919tl c2919tr
noncomputable def c2919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2919t⟩
theorem c2919tll_closed : every (GhostNGram.checkLocal c2919M c2919S 1) c2919tll.values = true := by
  decide +kernel
theorem c2919tlr_closed : every (GhostNGram.checkLocal c2919M c2919S 1) c2919tlr.values = true := by
  decide +kernel
theorem c2919tl_closed : every (GhostNGram.checkLocal c2919M c2919S 1) c2919tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2919tll c2919tlr (by decide +kernel) c2919tll_closed c2919tlr_closed
theorem c2919trl_closed : every (GhostNGram.checkLocal c2919M c2919S 1) c2919trl.values = true := by
  decide +kernel
theorem c2919trr_closed : every (GhostNGram.checkLocal c2919M c2919S 1) c2919trr.values = true := by
  decide +kernel
theorem c2919tr_closed : every (GhostNGram.checkLocal c2919M c2919S 1) c2919tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2919trl c2919trr (by decide +kernel) c2919trl_closed c2919trr_closed
theorem c2919t_closed : every (GhostNGram.checkLocal c2919M c2919S 1) c2919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c2919tl c2919tr (by decide +kernel) c2919tl_closed c2919tr_closed
noncomputable def c2919 : VerifiedNonhalting4 := ⟨c2919M,
  GhostNGram.check_neverHalts c2919M c2919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2919t_closed)⟩
noncomputable def c2920M : Machine 4 := unpackMachine4 21727045467
noncomputable def c2920tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc4ffc00c4cfc00000c003f03fc
noncomputable def c2920tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3338f0efc38c0e3cc8cf23fcbc0e
noncomputable def c2920tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2920tll c2920tlr
noncomputable def c2920tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3f0cfcf3f33fcc3fffcc03ffcccfceff3bc33f3cfc3f
noncomputable def c2920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c2920tl c2920tr
noncomputable def c2920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2920t⟩
theorem c2920tll_closed : every (GhostNGram.checkLocal c2920M c2920S 1) c2920tll.values = true := by
  decide +kernel
theorem c2920tlr_closed : every (GhostNGram.checkLocal c2920M c2920S 1) c2920tlr.values = true := by
  decide +kernel
theorem c2920tl_closed : every (GhostNGram.checkLocal c2920M c2920S 1) c2920tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2920tll c2920tlr (by decide +kernel) c2920tll_closed c2920tlr_closed
theorem c2920tr_closed : every (GhostNGram.checkLocal c2920M c2920S 1) c2920tr.values = true := by
  decide +kernel
theorem c2920t_closed : every (GhostNGram.checkLocal c2920M c2920S 1) c2920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c2920tl c2920tr (by decide +kernel) c2920tl_closed c2920tr_closed
noncomputable def c2920 : VerifiedNonhalting4 := ⟨c2920M,
  GhostNGram.check_neverHalts c2920M c2920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2920t_closed)⟩
noncomputable def c2921M : Machine 4 := unpackMachine4 21733445467
noncomputable def c2921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffcfef0c8cfef0cfffc00c43fc0003c3c3ff0c32
noncomputable def c2921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2921t⟩
theorem c2921t_closed : every (GhostNGram.checkLocal c2921M c2921S 1) c2921t.values = true := by
  decide +kernel
noncomputable def c2921 : VerifiedNonhalting4 := ⟨c2921M,
  GhostNGram.check_neverHalts c2921M c2921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2921t_closed)⟩
noncomputable def c2922M : Machine 4 := unpackMachine4 21739845467
noncomputable def c2922t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffcfef0f8cfef0cc03130c8ffc00003fcfff3c32
noncomputable def c2922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2922t⟩
theorem c2922t_closed : every (GhostNGram.checkLocal c2922M c2922S 1) c2922t.values = true := by
  decide +kernel
noncomputable def c2922 : VerifiedNonhalting4 := ⟨c2922M,
  GhostNGram.check_neverHalts c2922M c2922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2922t_closed)⟩
noncomputable def c2923M : Machine 4 := unpackMachine4 21743045467
noncomputable def c2923t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccfff3fbc3e33fbc3300c4ffcfff3cfc0000cfc0ff0c32
noncomputable def c2923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2923t⟩
theorem c2923t_closed : every (GhostNGram.checkLocal c2923M c2923S 1) c2923t.values = true := by
  decide +kernel
noncomputable def c2923 : VerifiedNonhalting4 := ⟨c2923M,
  GhostNGram.check_neverHalts c2923M c2923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2923t_closed)⟩
noncomputable def c2924M : Machine 4 := unpackMachine4 21749445467
noncomputable def c2924t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff33fbc3300c40000ff0c32
noncomputable def c2924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2924t⟩
theorem c2924t_closed : every (GhostNGram.checkLocal c2924M c2924S 1) c2924t.values = true := by
  decide +kernel
noncomputable def c2924 : VerifiedNonhalting4 := ⟨c2924M,
  GhostNGram.check_neverHalts c2924M c2924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2924t_closed)⟩
noncomputable def c2925M : Machine 4 := unpackMachine4 21755845467
noncomputable def c2925t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3fe3ffbc3330c83f200003fc00c4cfe
noncomputable def c2925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2925t⟩
theorem c2925t_closed : every (GhostNGram.checkLocal c2925M c2925S 1) c2925t.values = true := by
  decide +kernel
noncomputable def c2925 : VerifiedNonhalting4 := ⟨c2925M,
  GhostNGram.check_neverHalts c2925M c2925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2925t_closed)⟩
noncomputable def c2926M : Machine 4 := unpackMachine4 21759045467
noncomputable def c2926tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff2f0f833130c8cf20ff0ffc00003c033f0031
noncomputable def c2926tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0cfc3ff3f8ffefff8cff
noncomputable def c2926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2926tl c2926tr
noncomputable def c2926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2926t⟩
theorem c2926tl_closed : every (GhostNGram.checkLocal c2926M c2926S 1) c2926tl.values = true := by
  decide +kernel
theorem c2926tr_closed : every (GhostNGram.checkLocal c2926M c2926S 1) c2926tr.values = true := by
  decide +kernel
theorem c2926t_closed : every (GhostNGram.checkLocal c2926M c2926S 1) c2926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2926tl c2926tr (by decide +kernel) c2926tl_closed c2926tr_closed
noncomputable def c2926 : VerifiedNonhalting4 := ⟨c2926M,
  GhostNGram.check_neverHalts c2926M c2926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2926t_closed)⟩
noncomputable def c2927M : Machine 4 := unpackMachine4 21698245487
noncomputable def c2927t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0cccff00c40000ff0c32
noncomputable def c2927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2927t⟩
theorem c2927t_closed : every (GhostNGram.checkLocal c2927M c2927S 1) c2927t.values = true := by
  decide +kernel
noncomputable def c2927 : VerifiedNonhalting4 := ⟨c2927M,
  GhostNGram.check_neverHalts c2927M c2927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2927t_closed)⟩
noncomputable def c2928M : Machine 4 := unpackMachine4 21698245527
noncomputable def c2928t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff33ffcfff0cccf23fcbc3f0cc4ffc00c4cfc00003c00ff0c32
noncomputable def c2928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2928t⟩
theorem c2928t_closed : every (GhostNGram.checkLocal c2928M c2928S 1) c2928t.values = true := by
  decide +kernel
noncomputable def c2928 : VerifiedNonhalting4 := ⟨c2928M,
  GhostNGram.check_neverHalts c2928M c2928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2928t_closed)⟩
noncomputable def c2929M : Machine 4 := unpackMachine4 21717445547
noncomputable def c2929tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3203c43f130c83fc000003c0cf0031
noncomputable def c2929tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffff3cfff333ffc333c38cce3f3bf33
noncomputable def c2929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2929tl c2929tr
noncomputable def c2929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2929t⟩
theorem c2929tl_closed : every (GhostNGram.checkLocal c2929M c2929S 1) c2929tl.values = true := by
  decide +kernel
theorem c2929tr_closed : every (GhostNGram.checkLocal c2929M c2929S 1) c2929tr.values = true := by
  decide +kernel
theorem c2929t_closed : every (GhostNGram.checkLocal c2929M c2929S 1) c2929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2929tl c2929tr (by decide +kernel) c2929tl_closed c2929tr_closed
noncomputable def c2929 : VerifiedNonhalting4 := ⟨c2929M,
  GhostNGram.check_neverHalts c2929M c2929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2929t_closed)⟩
noncomputable def c2930M : Machine 4 := unpackMachine4 21749445547
noncomputable def c2930t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff33f8ffef0cc3f100003fc00c4c32
noncomputable def c2930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2930t⟩
theorem c2930t_closed : every (GhostNGram.checkLocal c2930M c2930S 1) c2930t.values = true := by
  decide +kernel
noncomputable def c2930 : VerifiedNonhalting4 := ⟨c2930M,
  GhostNGram.check_neverHalts c2930M c2930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2930t_closed)⟩
noncomputable def c2931M : Machine 4 := unpackMachine4 21755845547
noncomputable def c2931t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0ff8ffef0ccc320fc803100003fc0fc4cfe
noncomputable def c2931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2931t⟩
theorem c2931t_closed : every (GhostNGram.checkLocal c2931M c2931S 1) c2931t.values = true := by
  decide +kernel
noncomputable def c2931 : VerifiedNonhalting4 := ⟨c2931M,
  GhostNGram.check_neverHalts c2931M c2931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2931t_closed)⟩
noncomputable def c2932M : Machine 4 := unpackMachine4 21698245567
noncomputable def c2932t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffc3333fcc3200003fc00c43f2
noncomputable def c2932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2932t⟩
theorem c2932t_closed : every (GhostNGram.checkLocal c2932M c2932S 1) c2932t.values = true := by
  decide +kernel
noncomputable def c2932 : VerifiedNonhalting4 := ⟨c2932M,
  GhostNGram.check_neverHalts c2932M c2932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2932t_closed)⟩
noncomputable def c2933M : Machine 4 := unpackMachine4 21698245587
noncomputable def c2933t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcfff0cc3f300c40000ff0c32
noncomputable def c2933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2933t⟩
theorem c2933t_closed : every (GhostNGram.checkLocal c2933M c2933S 1) c2933t.values = true := by
  decide +kernel
noncomputable def c2933 : VerifiedNonhalting4 := ⟨c2933M,
  GhostNGram.check_neverHalts c2933M c2933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2933t_closed)⟩
noncomputable def c2934M : Machine 4 := unpackMachine4 22978253227
noncomputable def c2934t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc32f0cc031000000c03303cd
noncomputable def c2934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2934t⟩
theorem c2934t_closed : every (GhostNGram.checkLocal c2934M c2934S 1) c2934t.values = true := by
  decide +kernel
noncomputable def c2934 : VerifiedNonhalting4 := ⟨c2934M,
  GhostNGram.check_neverHalts c2934M c2934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2934t_closed)⟩
noncomputable def c2935M : Machine 4 := unpackMachine4 22978253247
noncomputable def c2935t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc32f0cc00d00000cc00c43cd
noncomputable def c2935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2935t⟩
theorem c2935t_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935t.values = true := by
  decide +kernel
noncomputable def c2935 : VerifiedNonhalting4 := ⟨c2935M,
  GhostNGram.check_neverHalts c2935M c2935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2935t_closed)⟩
noncomputable def c2936M : Machine 4 := unpackMachine4 22978253327
noncomputable def c2936t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffff3cfc33fccfff330c80310f340cc00003000f30f32
noncomputable def c2936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2936t⟩
theorem c2936t_closed : every (GhostNGram.checkLocal c2936M c2936S 1) c2936t.values = true := by
  decide +kernel
noncomputable def c2936 : VerifiedNonhalting4 := ⟨c2936M,
  GhostNGram.check_neverHalts c2936M c2936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2936t_closed)⟩
noncomputable def c2937M : Machine 4 := unpackMachine4 22978253347
noncomputable def c2937tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f313337c310cc4f31c330031000300c0330c31
noncomputable def c2937tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffcf2f0cfc3f30cbc320f34fcdff34cf2
noncomputable def c2937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2937tl c2937tr
noncomputable def c2937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2937t⟩
theorem c2937tl_closed : every (GhostNGram.checkLocal c2937M c2937S 1) c2937tl.values = true := by
  decide +kernel
theorem c2937tr_closed : every (GhostNGram.checkLocal c2937M c2937S 1) c2937tr.values = true := by
  decide +kernel
theorem c2937t_closed : every (GhostNGram.checkLocal c2937M c2937S 1) c2937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2937tl c2937tr (by decide +kernel) c2937tl_closed c2937tr_closed
noncomputable def c2937 : VerifiedNonhalting4 := ⟨c2937M,
  GhostNGram.check_neverHalts c2937M c2937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2937t_closed)⟩
noncomputable def c2938M : Machine 4 := unpackMachine4 22978253387
noncomputable def c2938t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fffff333ffcf3fccc0f30fcfc3330c8f3200c400003303cc0f34333
noncomputable def c2938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2938t⟩
theorem c2938t_closed : every (GhostNGram.checkLocal c2938M c2938S 1) c2938t.values = true := by
  decide +kernel
noncomputable def c2938 : VerifiedNonhalting4 := ⟨c2938M,
  GhostNGram.check_neverHalts c2938M c2938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2938t_closed)⟩
noncomputable def c2939M : Machine 4 := unpackMachine4 22978253427
noncomputable def c2939tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c4031c0c4c3130f00fc0003000f0030fc
noncomputable def c2939tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc32f0cccff3f37fcdf0343cdcf34c32
noncomputable def c2939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2939tl c2939tr
noncomputable def c2939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2939t⟩
theorem c2939tl_closed : every (GhostNGram.checkLocal c2939M c2939S 1) c2939tl.values = true := by
  decide +kernel
theorem c2939tr_closed : every (GhostNGram.checkLocal c2939M c2939S 1) c2939tr.values = true := by
  decide +kernel
theorem c2939t_closed : every (GhostNGram.checkLocal c2939M c2939S 1) c2939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2939tl c2939tr (by decide +kernel) c2939tl_closed c2939tr_closed
noncomputable def c2939 : VerifiedNonhalting4 := ⟨c2939M,
  GhostNGram.check_neverHalts c2939M c2939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2939t_closed)⟩
noncomputable def c2940M : Machine 4 := unpackMachine4 22978253447
noncomputable def c2940tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dc0c4c31f0c70fc000300003f0031
noncomputable def c2940tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3333fcc32cf34fcdff37c32
noncomputable def c2940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2940tl c2940tr
noncomputable def c2940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2940t⟩
theorem c2940tl_closed : every (GhostNGram.checkLocal c2940M c2940S 1) c2940tl.values = true := by
  decide +kernel
theorem c2940tr_closed : every (GhostNGram.checkLocal c2940M c2940S 1) c2940tr.values = true := by
  decide +kernel
theorem c2940t_closed : every (GhostNGram.checkLocal c2940M c2940S 1) c2940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2940tl c2940tr (by decide +kernel) c2940tl_closed c2940tr_closed
noncomputable def c2940 : VerifiedNonhalting4 := ⟨c2940M,
  GhostNGram.check_neverHalts c2940M c2940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2940t_closed)⟩
noncomputable def c2941M : Machine 4 := unpackMachine4 22978253527
noncomputable def c2941tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc4331c3f03fccff0fc0c0f0cc000000c00f000fc
noncomputable def c2941tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffc33f0fccff30c8cf233343cd3f34ff2
noncomputable def c2941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c2941tl c2941tr
noncomputable def c2941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2941t⟩
theorem c2941tl_closed : every (GhostNGram.checkLocal c2941M c2941S 1) c2941tl.values = true := by
  decide +kernel
theorem c2941tr_closed : every (GhostNGram.checkLocal c2941M c2941S 1) c2941tr.values = true := by
  decide +kernel
theorem c2941t_closed : every (GhostNGram.checkLocal c2941M c2941S 1) c2941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c2941tl c2941tr (by decide +kernel) c2941tl_closed c2941tr_closed
noncomputable def c2941 : VerifiedNonhalting4 := ⟨c2941M,
  GhostNGram.check_neverHalts c2941M c2941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2941t_closed)⟩
noncomputable def c2942M : Machine 4 := unpackMachine4 22978253567
noncomputable def c2942t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3f2f0cc3cd00000fc00c4c32
noncomputable def c2942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2942t⟩
theorem c2942t_closed : every (GhostNGram.checkLocal c2942M c2942S 1) c2942t.values = true := by
  decide +kernel
noncomputable def c2942 : VerifiedNonhalting4 := ⟨c2942M,
  GhostNGram.check_neverHalts c2942M c2942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2942t_closed)⟩
noncomputable def c2943M : Machine 4 := unpackMachine4 22978253587
noncomputable def c2943t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff30cbc330fcc03100000fc0ff03cd
noncomputable def c2943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2943t⟩
theorem c2943t_closed : every (GhostNGram.checkLocal c2943M c2943S 1) c2943t.values = true := by
  decide +kernel
noncomputable def c2943 : VerifiedNonhalting4 := ⟨c2943M,
  GhostNGram.check_neverHalts c2943M c2943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2943t_closed)⟩
noncomputable def c2944M : Machine 4 := unpackMachine4 22978261207
noncomputable def c2944t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc32f0cc0cd000003100343cd
noncomputable def c2944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2944t⟩
theorem c2944t_closed : every (GhostNGram.checkLocal c2944M c2944S 1) c2944t.values = true := by
  decide +kernel
noncomputable def c2944 : VerifiedNonhalting4 := ⟨c2944M,
  GhostNGram.check_neverHalts c2944M c2944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2944t_closed)⟩
noncomputable def c2945M : Machine 4 := unpackMachine4 22997469207
noncomputable def c2945t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffff3cfc33fccfff30338c323cc803100003000f343ce
noncomputable def c2945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2945t⟩
theorem c2945t_closed : every (GhostNGram.checkLocal c2945M c2945S 1) c2945t.values = true := by
  decide +kernel
noncomputable def c2945 : VerifiedNonhalting4 := ⟨c2945M,
  GhostNGram.check_neverHalts c2945M c2945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2945t_closed)⟩
noncomputable def c2946M : Machine 4 := unpackMachine4 23029469207
noncomputable def c2946tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf230c80f20f340cd3334fcd0cc4fc000c4cc000000c00f0030d
noncomputable def c2946tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fcc3ff0ffcffcffb0fe0ffb03e3fc803e03fbc33
noncomputable def c2946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2946tl c2946tr
noncomputable def c2946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2946t⟩
theorem c2946tl_closed : every (GhostNGram.checkLocal c2946M c2946S 1) c2946tl.values = true := by
  decide +kernel
theorem c2946tr_closed : every (GhostNGram.checkLocal c2946M c2946S 1) c2946tr.values = true := by
  decide +kernel
theorem c2946t_closed : every (GhostNGram.checkLocal c2946M c2946S 1) c2946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2946tl c2946tr (by decide +kernel) c2946tl_closed c2946tr_closed
noncomputable def c2946 : VerifiedNonhalting4 := ⟨c2946M,
  GhostNGram.check_neverHalts c2946M c2946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2946t_closed)⟩
noncomputable def c2947M : Machine 4 := unpackMachine4 22978293207
noncomputable def c2947t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffffccfcf3ffccc323cc803100003000f37c33
noncomputable def c2947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2947t⟩
theorem c2947t_closed : every (GhostNGram.checkLocal c2947M c2947S 1) c2947t.values = true := by
  decide +kernel
noncomputable def c2947 : VerifiedNonhalting4 := ⟨c2947M,
  GhostNGram.check_neverHalts c2947M c2947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2947t_closed)⟩
noncomputable def c2948M : Machine 4 := unpackMachine4 22978301207
noncomputable def c2948tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c8fcd30c8f320c34ccd00000310cc43cd
noncomputable def c2948tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfffffcfc3ff0cff33f3cff3f
noncomputable def c2948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2948tl c2948tr
noncomputable def c2948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2948t⟩
theorem c2948tl_closed : every (GhostNGram.checkLocal c2948M c2948S 1) c2948tl.values = true := by
  decide +kernel
theorem c2948tr_closed : every (GhostNGram.checkLocal c2948M c2948S 1) c2948tr.values = true := by
  decide +kernel
theorem c2948t_closed : every (GhostNGram.checkLocal c2948M c2948S 1) c2948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2948tl c2948tr (by decide +kernel) c2948tl_closed c2948tr_closed
noncomputable def c2948 : VerifiedNonhalting4 := ⟨c2948M,
  GhostNGram.check_neverHalts c2948M c2948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2948t_closed)⟩
noncomputable def c2949M : Machine 4 := unpackMachine4 22978317207
noncomputable def c2949t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0fcc0f3f3cfff30cccf32f0cc3cd000003130cbf33
noncomputable def c2949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2949t⟩
theorem c2949t_closed : every (GhostNGram.checkLocal c2949M c2949S 1) c2949t.values = true := by
  decide +kernel
noncomputable def c2949 : VerifiedNonhalting4 := ⟨c2949M,
  GhostNGram.check_neverHalts c2949M c2949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2949t_closed)⟩
noncomputable def c2950M : Machine 4 := unpackMachine4 22978333227
noncomputable def c2950t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ff3fd30cbc3300c7031000300c33303fd
noncomputable def c2950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2950t⟩
theorem c2950t_closed : every (GhostNGram.checkLocal c2950M c2950S 1) c2950t.values = true := by
  decide +kernel
noncomputable def c2950 : VerifiedNonhalting4 := ⟨c2950M,
  GhostNGram.check_neverHalts c2950M c2950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2950t_closed)⟩
noncomputable def c2951M : Machine 4 := unpackMachine4 22978333247
noncomputable def c2951t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cccff0ff73fd30cb03100f4ccc0000c0000c703d
noncomputable def c2951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2951t⟩
theorem c2951t_closed : every (GhostNGram.checkLocal c2951M c2951S 1) c2951t.values = true := by
  decide +kernel
noncomputable def c2951 : VerifiedNonhalting4 := ⟨c2951M,
  GhostNGram.check_neverHalts c2951M c2951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2951t_closed)⟩
noncomputable def c2952M : Machine 4 := unpackMachine4 22978333327
noncomputable def c2952t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffff3cfc33fccfff330c80310ff4ccc000030c3f30f32
noncomputable def c2952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2952t⟩
theorem c2952t_closed : every (GhostNGram.checkLocal c2952M c2952S 1) c2952t.values = true := by
  decide +kernel
noncomputable def c2952 : VerifiedNonhalting4 := ⟨c2952M,
  GhostNGram.check_neverHalts c2952M c2952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2952t_closed)⟩
noncomputable def c2953M : Machine 4 := unpackMachine4 22978333347
noncomputable def c2953t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0ff4c32f0cc0310000cc0333033d
noncomputable def c2953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2953t⟩
theorem c2953t_closed : every (GhostNGram.checkLocal c2953M c2953S 1) c2953t.values = true := by
  decide +kernel
noncomputable def c2953 : VerifiedNonhalting4 := ⟨c2953M,
  GhostNGram.check_neverHalts c2953M c2953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2953t_closed)⟩
noncomputable def c2954M : Machine 4 := unpackMachine4 22978333427
noncomputable def c2954t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0cccfffff43fd3ff4c3230f7cfc00c7c3c0003c0033f3c3d
noncomputable def c2954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2954t⟩
theorem c2954t_closed : every (GhostNGram.checkLocal c2954M c2954S 1) c2954t.values = true := by
  decide +kernel
noncomputable def c2954 : VerifiedNonhalting4 := ⟨c2954M,
  GhostNGram.check_neverHalts c2954M c2954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2954t_closed)⟩
noncomputable def c2955M : Machine 4 := unpackMachine4 22978333447
noncomputable def c2955t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff30c8ffdfff7c33f0f403130f4cfc0003c00f3f03fd
noncomputable def c2955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2955t⟩
theorem c2955t_closed : every (GhostNGram.checkLocal c2955M c2955S 1) c2955t.values = true := by
  decide +kernel
noncomputable def c2955 : VerifiedNonhalting4 := ⟨c2955M,
  GhostNGram.check_neverHalts c2955M c2955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2955t_closed)⟩
noncomputable def c2956M : Machine 4 := unpackMachine4 22978333487
noncomputable def c2956t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccff30c8ffdfff7c33f3f403133f4cfc0003c3cf3f03fd
noncomputable def c2956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2956t⟩
theorem c2956t_closed : every (GhostNGram.checkLocal c2956M c2956S 1) c2956t.values = true := by
  decide +kernel
noncomputable def c2956 : VerifiedNonhalting4 := ⟨c2956M,
  GhostNGram.check_neverHalts c2956M c2956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2956t_closed)⟩
noncomputable def c2957M : Machine 4 := unpackMachine4 22978333527
noncomputable def c2957tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4ffcfff003133f3cfc00003c0f0f03fc
noncomputable def c2957tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc3f33ffcff33c8ff20ff4ffd30cbc33
noncomputable def c2957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2957tl c2957tr
noncomputable def c2957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2957t⟩
theorem c2957tl_closed : every (GhostNGram.checkLocal c2957M c2957S 1) c2957tl.values = true := by
  decide +kernel
theorem c2957tr_closed : every (GhostNGram.checkLocal c2957M c2957S 1) c2957tr.values = true := by
  decide +kernel
theorem c2957t_closed : every (GhostNGram.checkLocal c2957M c2957S 1) c2957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2957tl c2957tr (by decide +kernel) c2957tl_closed c2957tr_closed
noncomputable def c2957 : VerifiedNonhalting4 := ⟨c2957M,
  GhostNGram.check_neverHalts c2957M c2957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2957t_closed)⟩
noncomputable def c2958M : Machine 4 := unpackMachine4 22978333547
noncomputable def c2958t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff30cbc3300c400033f03fd
noncomputable def c2958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2958t⟩
theorem c2958t_closed : every (GhostNGram.checkLocal c2958M c2958S 1) c2958t.values = true := by
  decide +kernel
noncomputable def c2958 : VerifiedNonhalting4 := ⟨c2958M,
  GhostNGram.check_neverHalts c2958M c2958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2958t_closed)⟩
noncomputable def c2959M : Machine 4 := unpackMachine4 22978341207
noncomputable def c2959t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0cbffd30cbc330ff4cfdf3f7c310000031f0f4ffd
noncomputable def c2959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2959t⟩
theorem c2959t_closed : every (GhostNGram.checkLocal c2959M c2959S 1) c2959t.values = true := by
  decide +kernel
noncomputable def c2959 : VerifiedNonhalting4 := ⟨c2959M,
  GhostNGram.check_neverHalts c2959M c2959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2959t_closed)⟩
noncomputable def c2960M : Machine 4 := unpackMachine4 22978357207
noncomputable def c2960t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0cccff0ff400000c4c32
noncomputable def c2960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2960t⟩
theorem c2960t_closed : every (GhostNGram.checkLocal c2960M c2960S 1) c2960t.values = true := by
  decide +kernel
noncomputable def c2960 : VerifiedNonhalting4 := ⟨c2960M,
  GhostNGram.check_neverHalts c2960M c2960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2960t_closed)⟩
noncomputable def c2961M : Machine 4 := unpackMachine4 22978373227
noncomputable def c2961tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd00c433133f40cc00003c000303cc
noncomputable def c2961tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffccfff3ffc3330c8cf23fcbc3f
noncomputable def c2961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2961tl c2961tr
noncomputable def c2961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2961t⟩
theorem c2961tl_closed : every (GhostNGram.checkLocal c2961M c2961S 1) c2961tl.values = true := by
  decide +kernel
theorem c2961tr_closed : every (GhostNGram.checkLocal c2961M c2961S 1) c2961tr.values = true := by
  decide +kernel
theorem c2961t_closed : every (GhostNGram.checkLocal c2961M c2961S 1) c2961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2961tl c2961tr (by decide +kernel) c2961tl_closed c2961tr_closed
noncomputable def c2961 : VerifiedNonhalting4 := ⟨c2961M,
  GhostNGram.check_neverHalts c2961M c2961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2961t_closed)⟩
noncomputable def c2962M : Machine 4 := unpackMachine4 22978373247
noncomputable def c2962tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40fd33f403100003c00f30331
noncomputable def c2962tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffccfff3ffc3330c8cf23fcbc3f
noncomputable def c2962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2962tl c2962tr
noncomputable def c2962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2962t⟩
theorem c2962tl_closed : every (GhostNGram.checkLocal c2962M c2962S 1) c2962tl.values = true := by
  decide +kernel
theorem c2962tr_closed : every (GhostNGram.checkLocal c2962M c2962S 1) c2962tr.values = true := by
  decide +kernel
theorem c2962t_closed : every (GhostNGram.checkLocal c2962M c2962S 1) c2962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2962tl c2962tr (by decide +kernel) c2962tl_closed c2962tr_closed
noncomputable def c2962 : VerifiedNonhalting4 := ⟨c2962M,
  GhostNGram.check_neverHalts c2962M c2962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2962t_closed)⟩
noncomputable def c2963M : Machine 4 := unpackMachine4 22978373327
noncomputable def c2963tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc323cc8cfd0ff4ffd0f3003100003000f00331
noncomputable def c2963tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcfff3cfff33fcbc33fccfc3f
noncomputable def c2963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2963tl c2963tr
noncomputable def c2963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2963t⟩
theorem c2963tl_closed : every (GhostNGram.checkLocal c2963M c2963S 1) c2963tl.values = true := by
  decide +kernel
theorem c2963tr_closed : every (GhostNGram.checkLocal c2963M c2963S 1) c2963tr.values = true := by
  decide +kernel
theorem c2963t_closed : every (GhostNGram.checkLocal c2963M c2963S 1) c2963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2963tl c2963tr (by decide +kernel) c2963tl_closed c2963tr_closed
noncomputable def c2963 : VerifiedNonhalting4 := ⟨c2963M,
  GhostNGram.check_neverHalts c2963M c2963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2963t_closed)⟩
noncomputable def c2964M : Machine 4 := unpackMachine4 22978373347
noncomputable def c2964t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffccfff3ffc3333c8ff2f0fcffd33f43fd00c40000f003cc0cc4c32
noncomputable def c2964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2964t⟩
theorem c2964t_closed : every (GhostNGram.checkLocal c2964M c2964S 1) c2964t.values = true := by
  decide +kernel
noncomputable def c2964 : VerifiedNonhalting4 := ⟨c2964M,
  GhostNGram.check_neverHalts c2964M c2964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2964t_closed)⟩
noncomputable def c2965M : Machine 4 := unpackMachine4 22978373387
noncomputable def c2965tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c8ff23ff4c323cc833133f43cc00003c000c43fd
noncomputable def c2965tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3fc3f3ffcc0f30ccff33f3cfc3f
noncomputable def c2965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2965tl c2965tr
noncomputable def c2965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2965t⟩
theorem c2965tl_closed : every (GhostNGram.checkLocal c2965M c2965S 1) c2965tl.values = true := by
  decide +kernel
theorem c2965tr_closed : every (GhostNGram.checkLocal c2965M c2965S 1) c2965tr.values = true := by
  decide +kernel
theorem c2965t_closed : every (GhostNGram.checkLocal c2965M c2965S 1) c2965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2965tl c2965tr (by decide +kernel) c2965tl_closed c2965tr_closed
noncomputable def c2965 : VerifiedNonhalting4 := ⟨c2965M,
  GhostNGram.check_neverHalts c2965M c2965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2965t_closed)⟩
noncomputable def c2966M : Machine 4 := unpackMachine4 22978373427
noncomputable def c2966tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc4c3dfff03fc3ff003133f3c3c03f03c00003c0030f3cfc
noncomputable def c2966tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3f3fcbc3333ffffd30c83fd33f7cfd3ff4cf2
noncomputable def c2966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2966tl c2966tr
noncomputable def c2966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2966t⟩
theorem c2966tl_closed : every (GhostNGram.checkLocal c2966M c2966S 1) c2966tl.values = true := by
  decide +kernel
theorem c2966tr_closed : every (GhostNGram.checkLocal c2966M c2966S 1) c2966tr.values = true := by
  decide +kernel
theorem c2966t_closed : every (GhostNGram.checkLocal c2966M c2966S 1) c2966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2966tl c2966tr (by decide +kernel) c2966tl_closed c2966tr_closed
noncomputable def c2966 : VerifiedNonhalting4 := ⟨c2966M,
  GhostNGram.check_neverHalts c2966M c2966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2966t_closed)⟩
noncomputable def c2967M : Machine 4 := unpackMachine4 22978373447
noncomputable def c2967t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffccfff3ffc3333c8ff2f0fcffd33f43fd00c40000f003fc0cc4c32
noncomputable def c2967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2967t⟩
theorem c2967t_closed : every (GhostNGram.checkLocal c2967M c2967S 1) c2967t.values = true := by
  decide +kernel
noncomputable def c2967 : VerifiedNonhalting4 := ⟨c2967M,
  GhostNGram.check_neverHalts c2967M c2967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2967t_closed)⟩
noncomputable def c2968M : Machine 4 := unpackMachine4 22978373487
noncomputable def c2968tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfd0ff403100003c00ff0331
noncomputable def c2968tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f33c8ff2f0cccff
noncomputable def c2968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2968tl c2968tr
noncomputable def c2968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2968t⟩
theorem c2968tl_closed : every (GhostNGram.checkLocal c2968M c2968S 1) c2968tl.values = true := by
  decide +kernel
theorem c2968tr_closed : every (GhostNGram.checkLocal c2968M c2968S 1) c2968tr.values = true := by
  decide +kernel
theorem c2968t_closed : every (GhostNGram.checkLocal c2968M c2968S 1) c2968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2968tl c2968tr (by decide +kernel) c2968tl_closed c2968tr_closed
noncomputable def c2968 : VerifiedNonhalting4 := ⟨c2968M,
  GhostNGram.check_neverHalts c2968M c2968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2968t_closed)⟩
noncomputable def c2969M : Machine 4 := unpackMachine4 22978373527
noncomputable def c2969t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffccfff3ffc3333c8ff2f0fcffd33f43fd00c40000f003fc0cc4c32
noncomputable def c2969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2969t⟩
theorem c2969t_closed : every (GhostNGram.checkLocal c2969M c2969S 1) c2969t.values = true := by
  decide +kernel
noncomputable def c2969 : VerifiedNonhalting4 := ⟨c2969M,
  GhostNGram.check_neverHalts c2969M c2969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2969t_closed)⟩
noncomputable def c2970M : Machine 4 := unpackMachine4 22978373567
noncomputable def c2970tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3233f43fd3ff403100003c00ff0331
noncomputable def c2970tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f0fc8ff2f0cccff
noncomputable def c2970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2970tl c2970tr
noncomputable def c2970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2970t⟩
theorem c2970tl_closed : every (GhostNGram.checkLocal c2970M c2970S 1) c2970tl.values = true := by
  decide +kernel
theorem c2970tr_closed : every (GhostNGram.checkLocal c2970M c2970S 1) c2970tr.values = true := by
  decide +kernel
theorem c2970t_closed : every (GhostNGram.checkLocal c2970M c2970S 1) c2970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2970tl c2970tr (by decide +kernel) c2970tl_closed c2970tr_closed
noncomputable def c2970 : VerifiedNonhalting4 := ⟨c2970M,
  GhostNGram.check_neverHalts c2970M c2970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2970t_closed)⟩
noncomputable def c2971M : Machine 4 := unpackMachine4 22978373587
noncomputable def c2971tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfd0ff403100003c00ff0331
noncomputable def c2971tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffccfff3fc3f333c8ff2f0cfc3f
noncomputable def c2971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2971tl c2971tr
noncomputable def c2971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2971t⟩
theorem c2971tl_closed : every (GhostNGram.checkLocal c2971M c2971S 1) c2971tl.values = true := by
  decide +kernel
theorem c2971tr_closed : every (GhostNGram.checkLocal c2971M c2971S 1) c2971tr.values = true := by
  decide +kernel
theorem c2971t_closed : every (GhostNGram.checkLocal c2971M c2971S 1) c2971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2971tl c2971tr (by decide +kernel) c2971tl_closed c2971tr_closed
noncomputable def c2971 : VerifiedNonhalting4 := ⟨c2971M,
  GhostNGram.check_neverHalts c2971M c2971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2971t_closed)⟩
noncomputable def c2972M : Machine 4 := unpackMachine4 22978389207
noncomputable def c2972t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffc3333fcc3200000310ff43f2
noncomputable def c2972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2972t⟩
theorem c2972t_closed : every (GhostNGram.checkLocal c2972M c2972S 1) c2972t.values = true := by
  decide +kernel
noncomputable def c2972 : VerifiedNonhalting4 := ⟨c2972M,
  GhostNGram.check_neverHalts c2972M c2972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2972t_closed)⟩
noncomputable def c2973M : Machine 4 := unpackMachine4 22978397207
noncomputable def c2973t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcfff0cc3f30ff400000c4c32
noncomputable def c2973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2973t⟩
theorem c2973t_closed : every (GhostNGram.checkLocal c2973M c2973S 1) c2973t.values = true := by
  decide +kernel
noncomputable def c2973 : VerifiedNonhalting4 := ⟨c2973M,
  GhostNGram.check_neverHalts c2973M c2973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2973t_closed)⟩
noncomputable def c2974M : Machine 4 := unpackMachine4 24261445327
noncomputable def c2974t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffff3cfc33fccfff33cc803130c80cc00003000f303ce
noncomputable def c2974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2974t⟩
theorem c2974t_closed : every (GhostNGram.checkLocal c2974M c2974S 1) c2974t.values = true := by
  decide +kernel
noncomputable def c2974 : VerifiedNonhalting4 := ⟨c2974M,
  GhostNGram.check_neverHalts c2974M c2974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2974t_closed)⟩
noncomputable def c2975M : Machine 4 := unpackMachine4 24264693207
noncomputable def c2975t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffff3cfc33fccfff33cc83cd30c8031000030003343ce
noncomputable def c2975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2975t⟩
theorem c2975t_closed : every (GhostNGram.checkLocal c2975M c2975S 1) c2975t.values = true := by
  decide +kernel
noncomputable def c2975 : VerifiedNonhalting4 := ⟨c2975M,
  GhostNGram.check_neverHalts c2975M c2975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2975t_closed)⟩
noncomputable def c2976M : Machine 4 := unpackMachine4 24264773207
noncomputable def c2976tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc320ff73fd03f433dccf70fd0cc4fc000c4cc000000c00f0303d
noncomputable def c2976tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcffff3f0fccfffcccfcef0cccce33c8ff20f3bcf3
noncomputable def c2976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2976tl c2976tr
noncomputable def c2976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2976t⟩
theorem c2976tl_closed : every (GhostNGram.checkLocal c2976M c2976S 1) c2976tl.values = true := by
  decide +kernel
theorem c2976tr_closed : every (GhostNGram.checkLocal c2976M c2976S 1) c2976tr.values = true := by
  decide +kernel
theorem c2976t_closed : every (GhostNGram.checkLocal c2976M c2976S 1) c2976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2976tl c2976tr (by decide +kernel) c2976tl_closed c2976tr_closed
noncomputable def c2976 : VerifiedNonhalting4 := ⟨c2976M,
  GhostNGram.check_neverHalts c2976M c2976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2976t_closed)⟩
noncomputable def c2977M : Machine 4 := unpackMachine4 24277445207
noncomputable def c2977t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffffccfcf3ffccf320f38031000030030cbc33
noncomputable def c2977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2977t⟩
theorem c2977t_closed : every (GhostNGram.checkLocal c2977M c2977S 1) c2977t.values = true := by
  decide +kernel
noncomputable def c2977 : VerifiedNonhalting4 := ⟨c2977M,
  GhostNGram.check_neverHalts c2977M c2977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2977t_closed)⟩
noncomputable def c2978M : Machine 4 := unpackMachine4 24280693207
noncomputable def c2978tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf38cf23fc8cce0c34c3200000310cc4f32
noncomputable def c2978tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfffffcfc3ff0cff33f3cff3f
noncomputable def c2978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c2978tl c2978tr
noncomputable def c2978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2978t⟩
theorem c2978tl_closed : every (GhostNGram.checkLocal c2978M c2978S 1) c2978tl.values = true := by
  decide +kernel
theorem c2978tr_closed : every (GhostNGram.checkLocal c2978M c2978S 1) c2978tr.values = true := by
  decide +kernel
theorem c2978t_closed : every (GhostNGram.checkLocal c2978M c2978S 1) c2978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c2978tl c2978tr (by decide +kernel) c2978tl_closed c2978tr_closed
noncomputable def c2978 : VerifiedNonhalting4 := ⟨c2978M,
  GhostNGram.check_neverHalts c2978M c2978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2978t_closed)⟩
noncomputable def c2979M : Machine 4 := unpackMachine4 24280773207
noncomputable def c2979tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcce0f38f3233c8ff20cc433d00000c000c4c32
noncomputable def c2979tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfffffcfc3ff0cff33f3cff3f
noncomputable def c2979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c2979tl c2979tr
noncomputable def c2979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2979t⟩
theorem c2979tl_closed : every (GhostNGram.checkLocal c2979M c2979S 1) c2979tl.values = true := by
  decide +kernel
theorem c2979tr_closed : every (GhostNGram.checkLocal c2979M c2979S 1) c2979tr.values = true := by
  decide +kernel
theorem c2979t_closed : every (GhostNGram.checkLocal c2979M c2979S 1) c2979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c2979tl c2979tr (by decide +kernel) c2979tl_closed c2979tr_closed
noncomputable def c2979 : VerifiedNonhalting4 := ⟨c2979M,
  GhostNGram.check_neverHalts c2979M c2979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2979t_closed)⟩
noncomputable def c2980M : Machine 4 := unpackMachine4 24293445327
noncomputable def c2980t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffff3cfc33fccfff33cc803130c8ccc000030c3f303fe
noncomputable def c2980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2980t⟩
theorem c2980t_closed : every (GhostNGram.checkLocal c2980M c2980S 1) c2980t.values = true := by
  decide +kernel
noncomputable def c2980 : VerifiedNonhalting4 := ⟨c2980M,
  GhostNGram.check_neverHalts c2980M c2980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2980t_closed)⟩
noncomputable def c2981M : Machine 4 := unpackMachine4 24293445527
noncomputable def c2981tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4ffcfff003133f3cfc00003c0f0f03fc
noncomputable def c2981tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc3f33ffcff0ff8ffe33c8ff233fbc33
noncomputable def c2981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2981tl c2981tr
noncomputable def c2981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2981t⟩
theorem c2981tl_closed : every (GhostNGram.checkLocal c2981M c2981S 1) c2981tl.values = true := by
  decide +kernel
theorem c2981tr_closed : every (GhostNGram.checkLocal c2981M c2981S 1) c2981tr.values = true := by
  decide +kernel
theorem c2981t_closed : every (GhostNGram.checkLocal c2981M c2981S 1) c2981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2981tl c2981tr (by decide +kernel) c2981tl_closed c2981tr_closed
noncomputable def c2981 : VerifiedNonhalting4 := ⟨c2981M,
  GhostNGram.check_neverHalts c2981M c2981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2981t_closed)⟩
noncomputable def c2982M : Machine 4 := unpackMachine4 24309445227
noncomputable def c2982tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf200c433130c80cc00003c000303cc
noncomputable def c2982tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffccfff3ffc3333f83fe3ffbc3f
noncomputable def c2982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2982tl c2982tr
noncomputable def c2982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2982t⟩
theorem c2982tl_closed : every (GhostNGram.checkLocal c2982M c2982S 1) c2982tl.values = true := by
  decide +kernel
theorem c2982tr_closed : every (GhostNGram.checkLocal c2982M c2982S 1) c2982tr.values = true := by
  decide +kernel
theorem c2982t_closed : every (GhostNGram.checkLocal c2982M c2982S 1) c2982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2982tl c2982tr (by decide +kernel) c2982tl_closed c2982tr_closed
noncomputable def c2982 : VerifiedNonhalting4 := ⟨c2982M,
  GhostNGram.check_neverHalts c2982M c2982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2982t_closed)⟩
noncomputable def c2983M : Machine 4 := unpackMachine4 24309445267
noncomputable def c2983tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc8c3233c803100003c00f30331
noncomputable def c2983tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffccfff3ffc3333f83fe3ffbc3f
noncomputable def c2983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2983tl c2983tr
noncomputable def c2983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2983t⟩
theorem c2983tl_closed : every (GhostNGram.checkLocal c2983M c2983S 1) c2983tl.values = true := by
  decide +kernel
theorem c2983tr_closed : every (GhostNGram.checkLocal c2983M c2983S 1) c2983tr.values = true := by
  decide +kernel
theorem c2983t_closed : every (GhostNGram.checkLocal c2983M c2983S 1) c2983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2983tl c2983tr (by decide +kernel) c2983tl_closed c2983tr_closed
noncomputable def c2983 : VerifiedNonhalting4 := ⟨c2983M,
  GhostNGram.check_neverHalts c2983M c2983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2983t_closed)⟩
noncomputable def c2984M : Machine 4 := unpackMachine4 24309445287
noncomputable def c2984tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f8cf20fc8ff200c433100003c00f30c32
noncomputable def c2984tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff3ffbc33f0fccff
noncomputable def c2984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2984tl c2984tr
noncomputable def c2984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2984t⟩
theorem c2984tl_closed : every (GhostNGram.checkLocal c2984M c2984S 1) c2984tl.values = true := by
  decide +kernel
theorem c2984tr_closed : every (GhostNGram.checkLocal c2984M c2984S 1) c2984tr.values = true := by
  decide +kernel
theorem c2984t_closed : every (GhostNGram.checkLocal c2984M c2984S 1) c2984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2984tl c2984tr (by decide +kernel) c2984tl_closed c2984tr_closed
noncomputable def c2984 : VerifiedNonhalting4 := ⟨c2984M,
  GhostNGram.check_neverHalts c2984M c2984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2984t_closed)⟩
noncomputable def c2985M : Machine 4 := unpackMachine4 24309445327
noncomputable def c2985tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff233f8c323cc8cf20f3003100003000f00331
noncomputable def c2985tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcfff3cfff33ffbc33fccfc3f
noncomputable def c2985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2985tl c2985tr
noncomputable def c2985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2985t⟩
theorem c2985tl_closed : every (GhostNGram.checkLocal c2985M c2985S 1) c2985tl.values = true := by
  decide +kernel
theorem c2985tr_closed : every (GhostNGram.checkLocal c2985M c2985S 1) c2985tr.values = true := by
  decide +kernel
theorem c2985t_closed : every (GhostNGram.checkLocal c2985M c2985S 1) c2985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2985tl c2985tr (by decide +kernel) c2985tl_closed c2985tr_closed
noncomputable def c2985 : VerifiedNonhalting4 := ⟨c2985M,
  GhostNGram.check_neverHalts c2985M c2985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2985t_closed)⟩
noncomputable def c2986M : Machine 4 := unpackMachine4 24309445347
noncomputable def c2986t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffccfff3ffc330ff8ffef0fcff230c8cf200c40000f003cc0cc4cfe
noncomputable def c2986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2986t⟩
theorem c2986t_closed : every (GhostNGram.checkLocal c2986M c2986S 1) c2986t.values = true := by
  decide +kernel
noncomputable def c2986 : VerifiedNonhalting4 := ⟨c2986M,
  GhostNGram.check_neverHalts c2986M c2986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2986t_closed)⟩
noncomputable def c2987M : Machine 4 := unpackMachine4 24309445367
noncomputable def c2987tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff233f833233c83f200c433100003c00f30c32
noncomputable def c2987tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff3fcfc3f3ffbc3333cccff
noncomputable def c2987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2987tl c2987tr
noncomputable def c2987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2987t⟩
theorem c2987tl_closed : every (GhostNGram.checkLocal c2987M c2987S 1) c2987tl.values = true := by
  decide +kernel
theorem c2987tr_closed : every (GhostNGram.checkLocal c2987M c2987S 1) c2987tr.values = true := by
  decide +kernel
theorem c2987t_closed : every (GhostNGram.checkLocal c2987M c2987S 1) c2987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2987tl c2987tr (by decide +kernel) c2987tl_closed c2987tr_closed
noncomputable def c2987 : VerifiedNonhalting4 := ⟨c2987M,
  GhostNGram.check_neverHalts c2987M c2987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2987t_closed)⟩
noncomputable def c2988M : Machine 4 := unpackMachine4 24309445387
noncomputable def c2988tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff8ffe33c8ff233f833130c83cc00003c000c4f32
noncomputable def c2988tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3fc3f3ffcc0f30ccff33f3cfc3f
noncomputable def c2988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2988tl c2988tr
noncomputable def c2988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2988t⟩
theorem c2988tl_closed : every (GhostNGram.checkLocal c2988M c2988S 1) c2988tl.values = true := by
  decide +kernel
theorem c2988tr_closed : every (GhostNGram.checkLocal c2988M c2988S 1) c2988tr.values = true := by
  decide +kernel
theorem c2988t_closed : every (GhostNGram.checkLocal c2988M c2988S 1) c2988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2988tl c2988tr (by decide +kernel) c2988tl_closed c2988tr_closed
noncomputable def c2988 : VerifiedNonhalting4 := ⟨c2988M,
  GhostNGram.check_neverHalts c2988M c2988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2988t_closed)⟩
noncomputable def c2989M : Machine 4 := unpackMachine4 24309445467
noncomputable def c2989t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffccfff3ffc330ff8ffef0fcff230c8cf200c40000f003fc0cc4cfe
noncomputable def c2989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2989t⟩
theorem c2989t_closed : every (GhostNGram.checkLocal c2989M c2989S 1) c2989t.values = true := by
  decide +kernel
noncomputable def c2989 : VerifiedNonhalting4 := ⟨c2989M,
  GhostNGram.check_neverHalts c2989M c2989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2989t_closed)⟩
noncomputable def c2990M : Machine 4 := unpackMachine4 24309445487
noncomputable def c2990tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc8c3233c803100003c00ff0331
noncomputable def c2990tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f0ff8ffef0cccff
noncomputable def c2990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2990tl c2990tr
noncomputable def c2990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2990t⟩
theorem c2990tl_closed : every (GhostNGram.checkLocal c2990M c2990S 1) c2990tl.values = true := by
  decide +kernel
theorem c2990tr_closed : every (GhostNGram.checkLocal c2990M c2990S 1) c2990tr.values = true := by
  decide +kernel
theorem c2990t_closed : every (GhostNGram.checkLocal c2990M c2990S 1) c2990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2990tl c2990tr (by decide +kernel) c2990tl_closed c2990tr_closed
noncomputable def c2990 : VerifiedNonhalting4 := ⟨c2990M,
  GhostNGram.check_neverHalts c2990M c2990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2990t_closed)⟩
noncomputable def c2991M : Machine 4 := unpackMachine4 24309445527
noncomputable def c2991t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffccfff3ffc330ff8ffef0fcff230c8cf200c40000f003fc0cc4cfe
noncomputable def c2991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2991t⟩
theorem c2991t_closed : every (GhostNGram.checkLocal c2991M c2991S 1) c2991t.values = true := by
  decide +kernel
noncomputable def c2991 : VerifiedNonhalting4 := ⟨c2991M,
  GhostNGram.check_neverHalts c2991M c2991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2991t_closed)⟩
noncomputable def c2992M : Machine 4 := unpackMachine4 24309445547
noncomputable def c2992tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c83f130c803100003c00ff0331
noncomputable def c2992tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffccfff3ffc3333f83fe3ffbc3f
noncomputable def c2992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2992tl c2992tr
noncomputable def c2992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2992t⟩
theorem c2992tl_closed : every (GhostNGram.checkLocal c2992M c2992S 1) c2992tl.values = true := by
  decide +kernel
theorem c2992tr_closed : every (GhostNGram.checkLocal c2992M c2992S 1) c2992tr.values = true := by
  decide +kernel
theorem c2992t_closed : every (GhostNGram.checkLocal c2992M c2992S 1) c2992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2992tl c2992tr (by decide +kernel) c2992tl_closed c2992tr_closed
noncomputable def c2992 : VerifiedNonhalting4 := ⟨c2992M,
  GhostNGram.check_neverHalts c2992M c2992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2992t_closed)⟩
noncomputable def c2993M : Machine 4 := unpackMachine4 24309445567
noncomputable def c2993tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff230c8cf20fc803100003c00ff0331
noncomputable def c2993tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f0ff8ffef0cccff
noncomputable def c2993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2993tl c2993tr
noncomputable def c2993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2993t⟩
theorem c2993tl_closed : every (GhostNGram.checkLocal c2993M c2993S 1) c2993tl.values = true := by
  decide +kernel
theorem c2993tr_closed : every (GhostNGram.checkLocal c2993M c2993S 1) c2993tr.values = true := by
  decide +kernel
theorem c2993t_closed : every (GhostNGram.checkLocal c2993M c2993S 1) c2993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2993tl c2993tr (by decide +kernel) c2993tl_closed c2993tr_closed
noncomputable def c2993 : VerifiedNonhalting4 := ⟨c2993M,
  GhostNGram.check_neverHalts c2993M c2993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2993t_closed)⟩
noncomputable def c2994M : Machine 4 := unpackMachine4 24309445587
noncomputable def c2994tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc8c3233c803100003c00ff0331
noncomputable def c2994tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffccfff3fc3f30ff8ffef0cfc3f
noncomputable def c2994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2994tl c2994tr
noncomputable def c2994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2994t⟩
theorem c2994tl_closed : every (GhostNGram.checkLocal c2994M c2994S 1) c2994tl.values = true := by
  decide +kernel
theorem c2994tr_closed : every (GhostNGram.checkLocal c2994M c2994S 1) c2994tr.values = true := by
  decide +kernel
theorem c2994t_closed : every (GhostNGram.checkLocal c2994M c2994S 1) c2994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2994tl c2994tr (by decide +kernel) c2994tl_closed c2994tr_closed
noncomputable def c2994 : VerifiedNonhalting4 := ⟨c2994M,
  GhostNGram.check_neverHalts c2994M c2994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2994t_closed)⟩
noncomputable def c2995M : Machine 4 := unpackMachine4 24312693207
noncomputable def c2995t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fffff333fff333ffbc33f3cccfe30c8f320fc40000c000310f343fe
noncomputable def c2995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2995t⟩
theorem c2995t_closed : every (GhostNGram.checkLocal c2995M c2995S 1) c2995t.values = true := by
  decide +kernel
noncomputable def c2995 : VerifiedNonhalting4 := ⟨c2995M,
  GhostNGram.check_neverHalts c2995M c2995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2995t_closed)⟩
noncomputable def c2996M : Machine 4 := unpackMachine4 24312773207
noncomputable def c2996tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c83fd30c833100003c000c43f1
noncomputable def c2996tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffccfff3ffc3333f83fe3ffbc3f
noncomputable def c2996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2996tl c2996tr
noncomputable def c2996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2996t⟩
theorem c2996tl_closed : every (GhostNGram.checkLocal c2996M c2996S 1) c2996tl.values = true := by
  decide +kernel
theorem c2996tr_closed : every (GhostNGram.checkLocal c2996M c2996S 1) c2996tr.values = true := by
  decide +kernel
theorem c2996t_closed : every (GhostNGram.checkLocal c2996M c2996S 1) c2996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2996tl c2996tr (by decide +kernel) c2996tl_closed c2996tr_closed
noncomputable def c2996 : VerifiedNonhalting4 := ⟨c2996M,
  GhostNGram.check_neverHalts c2996M c2996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2996t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part061
