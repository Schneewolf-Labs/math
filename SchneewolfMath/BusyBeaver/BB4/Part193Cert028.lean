import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part193
noncomputable def c2838M : Machine 4 := unpackMachine4 25409799437
noncomputable def c2838tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3343cd03c43f13337cfc3ff3c3c00c3c3033f3ffc
noncomputable def c2838tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0fc0ffc3fc3f33fcccf3ff343f2f3cfff3
noncomputable def c2838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2838tl c2838tr
noncomputable def c2838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2838t⟩
theorem c2838tl_closed : every (GhostNGram.checkLocal c2838M c2838S 1) c2838tl.values = true := by
  decide +kernel
theorem c2838tr_closed : every (GhostNGram.checkLocal c2838M c2838S 1) c2838tr.values = true := by
  decide +kernel
theorem c2838t_closed : every (GhostNGram.checkLocal c2838M c2838S 1) c2838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2838tl c2838tr (by decide +kernel) c2838tl_closed c2838tr_closed
noncomputable def c2838 : VerifiedNonhalting4 := ⟨c2838M,
  GhostNGram.check_neverHalts c2838M c2838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2838t_closed)⟩
noncomputable def c2839M : Machine 4 := unpackMachine4 1815437
noncomputable def c2839tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c3cf0ff0ffc3c3cfcc0cf000c3c300cc3cf0
noncomputable def c2839tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcd0fcbccd0f34fcdfff00f133f3cfc3ff0ccd
noncomputable def c2839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c2839tl c2839tr
noncomputable def c2839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2839t⟩
theorem c2839tl_closed : every (GhostNGram.checkLocal c2839M c2839S 1) c2839tl.values = true := by
  decide +kernel
theorem c2839tr_closed : every (GhostNGram.checkLocal c2839M c2839S 1) c2839tr.values = true := by
  decide +kernel
theorem c2839t_closed : every (GhostNGram.checkLocal c2839M c2839S 1) c2839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c2839tl c2839tr (by decide +kernel) c2839tl_closed c2839tr_closed
noncomputable def c2839 : VerifiedNonhalting4 := ⟨c2839M,
  GhostNGram.check_neverHalts c2839M c2839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2839t_closed)⟩
noncomputable def c2840M : Machine 4 := unpackMachine4 1823437
noncomputable def c2840tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffcfff0cfc3cf3f3cf3f3ff030f3f3000c3c30f3c3c3c
noncomputable def c2840tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf20fc8fcd3337ccdff3430d3c34c0d03c400df037f0d
noncomputable def c2840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2840tl c2840tr
noncomputable def c2840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2840t⟩
theorem c2840tl_closed : every (GhostNGram.checkLocal c2840M c2840S 1) c2840tl.values = true := by
  decide +kernel
theorem c2840tr_closed : every (GhostNGram.checkLocal c2840M c2840S 1) c2840tr.values = true := by
  decide +kernel
theorem c2840t_closed : every (GhostNGram.checkLocal c2840M c2840S 1) c2840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2840tl c2840tr (by decide +kernel) c2840tl_closed c2840tr_closed
noncomputable def c2840 : VerifiedNonhalting4 := ⟨c2840M,
  GhostNGram.check_neverHalts c2840M c2840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2840t_closed)⟩
noncomputable def c2841M : Machine 4 := unpackMachine4 78631437
noncomputable def c2841tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f3ff000f0c3c33c3cf000c0c30f0c0ff0
noncomputable def c2841tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33370f103370cd3ff3ffc33f3cfc0ff00f1
noncomputable def c2841tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c2841tll c2841tlr
noncomputable def c2841trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8f32fcc83f2ff343320f373cd3f37332
noncomputable def c2841trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3030f0c30f0cf0effc830ecc3bf0e
noncomputable def c2841tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2841trl c2841trr
noncomputable def c2841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2841tl c2841tr
noncomputable def c2841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2841t⟩
theorem c2841tll_closed : every (GhostNGram.checkLocal c2841M c2841S 1) c2841tll.values = true := by
  decide +kernel
theorem c2841tlr_closed : every (GhostNGram.checkLocal c2841M c2841S 1) c2841tlr.values = true := by
  decide +kernel
theorem c2841tl_closed : every (GhostNGram.checkLocal c2841M c2841S 1) c2841tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c2841tll c2841tlr (by decide +kernel) c2841tll_closed c2841tlr_closed
theorem c2841trl_closed : every (GhostNGram.checkLocal c2841M c2841S 1) c2841trl.values = true := by
  decide +kernel
theorem c2841trr_closed : every (GhostNGram.checkLocal c2841M c2841S 1) c2841trr.values = true := by
  decide +kernel
theorem c2841tr_closed : every (GhostNGram.checkLocal c2841M c2841S 1) c2841tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2841trl c2841trr (by decide +kernel) c2841trl_closed c2841trr_closed
theorem c2841t_closed : every (GhostNGram.checkLocal c2841M c2841S 1) c2841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2841tl c2841tr (by decide +kernel) c2841tl_closed c2841tr_closed
noncomputable def c2841 : VerifiedNonhalting4 := ⟨c2841M,
  GhostNGram.check_neverHalts c2841M c2841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2841t_closed)⟩
noncomputable def c2842M : Machine 4 := unpackMachine4 398631437
noncomputable def c2842tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffcf3f0ffcfcf3ff0f0f0cfcf3c3f3033c033000c3c303cc0ff0
noncomputable def c2842tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c3c30c3c3fc3830e3c380c30cc8fcdff37ccd0334ccd0f343f2
noncomputable def c2842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2842tl c2842tr
noncomputable def c2842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2842t⟩
theorem c2842tl_closed : every (GhostNGram.checkLocal c2842M c2842S 1) c2842tl.values = true := by
  decide +kernel
theorem c2842tr_closed : every (GhostNGram.checkLocal c2842M c2842S 1) c2842tr.values = true := by
  decide +kernel
theorem c2842t_closed : every (GhostNGram.checkLocal c2842M c2842S 1) c2842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2842tl c2842tr (by decide +kernel) c2842tl_closed c2842tr_closed
noncomputable def c2842 : VerifiedNonhalting4 := ⟨c2842M,
  GhostNGram.check_neverHalts c2842M c2842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2842t_closed)⟩
noncomputable def c2843M : Machine 4 := unpackMachine4 846631437
noncomputable def c2843tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc320fcb0f13337ccd33f3cfc00c3c30f0f00f1
noncomputable def c2843tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cff0ec0cc0f30c3b30e3fcbff23038f0e
noncomputable def c2843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2843tl c2843tr
noncomputable def c2843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2843t⟩
theorem c2843tl_closed : every (GhostNGram.checkLocal c2843M c2843S 1) c2843tl.values = true := by
  decide +kernel
theorem c2843tr_closed : every (GhostNGram.checkLocal c2843M c2843S 1) c2843tr.values = true := by
  decide +kernel
theorem c2843t_closed : every (GhostNGram.checkLocal c2843M c2843S 1) c2843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2843tl c2843tr (by decide +kernel) c2843tl_closed c2843tr_closed
noncomputable def c2843 : VerifiedNonhalting4 := ⟨c2843M,
  GhostNGram.check_neverHalts c2843M c2843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2843t_closed)⟩
noncomputable def c2844M : Machine 4 := unpackMachine4 1038631437
noncomputable def c2844tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf10fc4ffc33f3cfcfff0ff0ffc0cf000c3c300fc3c3c
noncomputable def c2844tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3cfcc0f33c3bf0ec3cc3320fc8fcdf3343cdff3430e
noncomputable def c2844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2844tl c2844tr
noncomputable def c2844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2844t⟩
theorem c2844tl_closed : every (GhostNGram.checkLocal c2844M c2844S 1) c2844tl.values = true := by
  decide +kernel
theorem c2844tr_closed : every (GhostNGram.checkLocal c2844M c2844S 1) c2844tr.values = true := by
  decide +kernel
theorem c2844t_closed : every (GhostNGram.checkLocal c2844M c2844S 1) c2844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2844tl c2844tr (by decide +kernel) c2844tl_closed c2844tr_closed
noncomputable def c2844 : VerifiedNonhalting4 := ⟨c2844M,
  GhostNGram.check_neverHalts c2844M c2844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2844t_closed)⟩
noncomputable def c2845M : Machine 4 := unpackMachine4 1310631437
noncomputable def c2845tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33c3fcf3f3f0fffc0f03c03cc3f0f0000c3f03000cc3fcf0
noncomputable def c2845tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303c03f20cc383f0e3c334f3cd0f3f000f1033c4ffcd
noncomputable def c2845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c2845tl c2845tr
noncomputable def c2845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2845t⟩
theorem c2845tl_closed : every (GhostNGram.checkLocal c2845M c2845S 2) c2845tl.values = true := by
  decide +kernel
theorem c2845tr_closed : every (GhostNGram.checkLocal c2845M c2845S 2) c2845tr.values = true := by
  decide +kernel
theorem c2845t_closed : every (GhostNGram.checkLocal c2845M c2845S 2) c2845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c2845tl c2845tr (by decide +kernel) c2845tl_closed c2845tr_closed
noncomputable def c2845 : VerifiedNonhalting4 := ⟨c2845M,
  GhostNGram.check_neverHalts c2845M c2845S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2845t_closed)⟩
noncomputable def c2846M : Machine 4 := unpackMachine4 3870631437
noncomputable def c2846t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303c03f20cc38033200f340fcd03cc800f13c0f030fc0cfc00030fc0c030f00ffc0f0cd
noncomputable def c2846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3300), (unpackWindows 3 3 2 0xf0c0), c2846t⟩
theorem c2846t_closed : every (GhostNGram.checkLocal c2846M c2846S 2) c2846t.values = true := by
  decide +kernel
noncomputable def c2846 : VerifiedNonhalting4 := ⟨c2846M,
  GhostNGram.check_neverHalts c2846M c2846S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2846t_closed)⟩
noncomputable def c2847M : Machine 4 := unpackMachine4 7710631437
noncomputable def c2847tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f0f0f33cfcfc3fff03c0f3ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c2847tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0e0303cffcd00fc8330e3c334fccd0c3f03cfc003c4f3cd
noncomputable def c2847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65340) c2847tl c2847tr
noncomputable def c2847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2847t⟩
theorem c2847tl_closed : every (GhostNGram.checkLocal c2847M c2847S 2) c2847tl.values = true := by
  decide +kernel
theorem c2847tr_closed : every (GhostNGram.checkLocal c2847M c2847S 2) c2847tr.values = true := by
  decide +kernel
theorem c2847t_closed : every (GhostNGram.checkLocal c2847M c2847S 2) c2847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65340) c2847tl c2847tr (by decide +kernel) c2847tl_closed c2847tr_closed
noncomputable def c2847 : VerifiedNonhalting4 := ⟨c2847M,
  GhostNGram.check_neverHalts c2847M c2847S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2847t_closed)⟩
noncomputable def c2848M : Machine 4 := unpackMachine4 10270631437
noncomputable def c2848tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f0fccc3ff300c3c03c30000c03030fc0c3fc30
noncomputable def c2848tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccf0f03c3f0f03ff0ff3c033f0fcfc3fff0
noncomputable def c2848tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15600) c2848tll c2848tlr
noncomputable def c2848trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf34fccd00f3400cd0c3f03cfc003c4f0cd
noncomputable def c2848trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303c330e0fc380f323ff34003200cc803f2
noncomputable def c2848tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c2848trl c2848trr
noncomputable def c2848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65340) c2848tl c2848tr
noncomputable def c2848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2848t⟩
theorem c2848tll_closed : every (GhostNGram.checkLocal c2848M c2848S 2) c2848tll.values = true := by
  decide +kernel
theorem c2848tlr_closed : every (GhostNGram.checkLocal c2848M c2848S 2) c2848tlr.values = true := by
  decide +kernel
theorem c2848tl_closed : every (GhostNGram.checkLocal c2848M c2848S 2) c2848tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15600) c2848tll c2848tlr (by decide +kernel) c2848tll_closed c2848tlr_closed
theorem c2848trl_closed : every (GhostNGram.checkLocal c2848M c2848S 2) c2848trl.values = true := by
  decide +kernel
theorem c2848trr_closed : every (GhostNGram.checkLocal c2848M c2848S 2) c2848trr.values = true := by
  decide +kernel
theorem c2848tr_closed : every (GhostNGram.checkLocal c2848M c2848S 2) c2848tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c2848trl c2848trr (by decide +kernel) c2848trl_closed c2848trr_closed
theorem c2848t_closed : every (GhostNGram.checkLocal c2848M c2848S 2) c2848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65340) c2848tl c2848tr (by decide +kernel) c2848tl_closed c2848tr_closed
noncomputable def c2848 : VerifiedNonhalting4 := ⟨c2848M,
  GhostNGram.check_neverHalts c2848M c2848S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2848t_closed)⟩
noncomputable def c2849M : Machine 4 := unpackMachine4 14110631437
noncomputable def c2849tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff3c3c0f0f33c0ffc033f0fcfc3fff00f3c030f0fc3c03330000c3f0300fcc3fcf0
noncomputable def c2849tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc380c3f00fc8033203cc8330e03f3403cd3cf34f0cd0f3f000f103334ffcd
noncomputable def c2849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c2849tl c2849tr
noncomputable def c2849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2849t⟩
theorem c2849tl_closed : every (GhostNGram.checkLocal c2849M c2849S 2) c2849tl.values = true := by
  decide +kernel
theorem c2849tr_closed : every (GhostNGram.checkLocal c2849M c2849S 2) c2849tr.values = true := by
  decide +kernel
theorem c2849t_closed : every (GhostNGram.checkLocal c2849M c2849S 2) c2849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c2849tl c2849tr (by decide +kernel) c2849tl_closed c2849tr_closed
noncomputable def c2849 : VerifiedNonhalting4 := ⟨c2849M,
  GhostNGram.check_neverHalts c2849M c2849S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2849t_closed)⟩
noncomputable def c2850M : Machine 4 := unpackMachine4 21790631437
noncomputable def c2850tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f0f0f33cfcfc3fff03c0f3ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c2850tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0e030fcffcd00fc8330e3c334fccd0c3f03cfc003c4f3cd
noncomputable def c2850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65340) c2850tl c2850tr
noncomputable def c2850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2850t⟩
theorem c2850tl_closed : every (GhostNGram.checkLocal c2850M c2850S 2) c2850tl.values = true := by
  decide +kernel
theorem c2850tr_closed : every (GhostNGram.checkLocal c2850M c2850S 2) c2850tr.values = true := by
  decide +kernel
theorem c2850t_closed : every (GhostNGram.checkLocal c2850M c2850S 2) c2850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65340) c2850tl c2850tr (by decide +kernel) c2850tl_closed c2850tr_closed
noncomputable def c2850 : VerifiedNonhalting4 := ⟨c2850M,
  GhostNGram.check_neverHalts c2850M c2850S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2850t_closed)⟩
noncomputable def c2851M : Machine 4 := unpackMachine4 110631437
noncomputable def c2851tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f3ff0c0f0c3c33c3cf000c0c30f0c0ff0
noncomputable def c2851tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33370f103370cd3ff3ffc33f3cfccff00f1
noncomputable def c2851tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c2851tll c2851tlr
noncomputable def c2851trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8f32fcc83f2ff343320f373cd3f37332
noncomputable def c2851trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3330fcc33f0cf3effc833eccfbf3e
noncomputable def c2851tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2851trl c2851trr
noncomputable def c2851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2851tl c2851tr
noncomputable def c2851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2851t⟩
theorem c2851tll_closed : every (GhostNGram.checkLocal c2851M c2851S 1) c2851tll.values = true := by
  decide +kernel
theorem c2851tlr_closed : every (GhostNGram.checkLocal c2851M c2851S 1) c2851tlr.values = true := by
  decide +kernel
theorem c2851tl_closed : every (GhostNGram.checkLocal c2851M c2851S 1) c2851tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c2851tll c2851tlr (by decide +kernel) c2851tll_closed c2851tlr_closed
theorem c2851trl_closed : every (GhostNGram.checkLocal c2851M c2851S 1) c2851trl.values = true := by
  decide +kernel
theorem c2851trr_closed : every (GhostNGram.checkLocal c2851M c2851S 1) c2851trr.values = true := by
  decide +kernel
theorem c2851tr_closed : every (GhostNGram.checkLocal c2851M c2851S 1) c2851tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2851trl c2851trr (by decide +kernel) c2851trl_closed c2851trr_closed
theorem c2851t_closed : every (GhostNGram.checkLocal c2851M c2851S 1) c2851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2851tl c2851tr (by decide +kernel) c2851tl_closed c2851tr_closed
noncomputable def c2851 : VerifiedNonhalting4 := ⟨c2851M,
  GhostNGram.check_neverHalts c2851M c2851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2851t_closed)⟩
noncomputable def c2852M : Machine 4 := unpackMachine4 878631437
noncomputable def c2852t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc3333ccf3ef0f833efcfbc323337ccd33f0030f0c3c3c03c43f2
noncomputable def c2852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2852t⟩
theorem c2852t_closed : every (GhostNGram.checkLocal c2852M c2852S 1) c2852t.values = true := by
  decide +kernel
noncomputable def c2852 : VerifiedNonhalting4 := ⟨c2852M,
  GhostNGram.check_neverHalts c2852M c2852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2852t_closed)⟩
noncomputable def c2853M : Machine 4 := unpackMachine4 1342631437
noncomputable def c2853t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333c03f20ccf80fcd3c33403cd03cc830fc3c0f0033c0cfc00030fc0c030f00ffc000f1
noncomputable def c2853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3300), (unpackWindows 3 3 2 0xf0c0), c2853t⟩
theorem c2853t_closed : every (GhostNGram.checkLocal c2853M c2853S 2) c2853t.values = true := by
  decide +kernel
noncomputable def c2853 : VerifiedNonhalting4 := ⟨c2853M,
  GhostNGram.check_neverHalts c2853M c2853S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2853t_closed)⟩
noncomputable def c2854M : Machine 4 := unpackMachine4 2622631437
noncomputable def c2854tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3f0f33c3fcf3fff0fcfc03ff03c0f3fcf0fc3c03cf00fcc00030fc0c033300c3c033f0
noncomputable def c2854tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333c333e0fcf80f32030c8033200fc80fcd00f34f3cd3c33400f100c340f0d03334ffcd
noncomputable def c2854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15612) c2854tl c2854tr
noncomputable def c2854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2854t⟩
theorem c2854tl_closed : every (GhostNGram.checkLocal c2854M c2854S 2) c2854tl.values = true := by
  decide +kernel
theorem c2854tr_closed : every (GhostNGram.checkLocal c2854M c2854S 2) c2854tr.values = true := by
  decide +kernel
theorem c2854t_closed : every (GhostNGram.checkLocal c2854M c2854S 2) c2854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15612) c2854tl c2854tr (by decide +kernel) c2854tl_closed c2854tr_closed
noncomputable def c2854 : VerifiedNonhalting4 := ⟨c2854M,
  GhostNGram.check_neverHalts c2854M c2854S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2854t_closed)⟩
noncomputable def c2855M : Machine 4 := unpackMachine4 7742631437
noncomputable def c2855tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcf3fff03c0f0f33cfc3c3fcf0000c3f03000cc3f3f0
noncomputable def c2855tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c03f20ccf83f3e3c334f3cd0f3f000f1033c4ffcd
noncomputable def c2855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c2855tl c2855tr
noncomputable def c2855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2855t⟩
theorem c2855tl_closed : every (GhostNGram.checkLocal c2855M c2855S 2) c2855tl.values = true := by
  decide +kernel
theorem c2855tr_closed : every (GhostNGram.checkLocal c2855M c2855S 2) c2855tr.values = true := by
  decide +kernel
theorem c2855t_closed : every (GhostNGram.checkLocal c2855M c2855S 2) c2855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c2855tl c2855tr (by decide +kernel) c2855tl_closed c2855tr_closed
noncomputable def c2855 : VerifiedNonhalting4 := ⟨c2855M,
  GhostNGram.check_neverHalts c2855M c2855S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2855t_closed)⟩
noncomputable def c2856M : Machine 4 := unpackMachine4 10302631437
noncomputable def c2856tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf33c3fcf3fff0fcfc03ff03c0f03cf0ff3c030f0000c3f030fc3c033f0
noncomputable def c2856tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3e0333c03f200cc80f320ccf8f3cd03f34f0cd0f3f000f100f34ffcd
noncomputable def c2856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c2856tl c2856tr
noncomputable def c2856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2856t⟩
theorem c2856tl_closed : every (GhostNGram.checkLocal c2856M c2856S 2) c2856tl.values = true := by
  decide +kernel
theorem c2856tr_closed : every (GhostNGram.checkLocal c2856M c2856S 2) c2856tr.values = true := by
  decide +kernel
theorem c2856t_closed : every (GhostNGram.checkLocal c2856M c2856S 2) c2856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c2856tl c2856tr (by decide +kernel) c2856tl_closed c2856tr_closed
noncomputable def c2856 : VerifiedNonhalting4 := ⟨c2856M,
  GhostNGram.check_neverHalts c2856M c2856S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2856t_closed)⟩
noncomputable def c2857M : Machine 4 := unpackMachine4 16702631437
noncomputable def c2857t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff3c33403f20ccf830fc000c3f0303c0f000f1
noncomputable def c2857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c2857t⟩
theorem c2857t_closed : every (GhostNGram.checkLocal c2857M c2857S 2) c2857t.values = true := by
  decide +kernel
noncomputable def c2857 : VerifiedNonhalting4 := ⟨c2857M,
  GhostNGram.check_neverHalts c2857M c2857S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2857t_closed)⟩
noncomputable def c2858M : Machine 4 := unpackMachine4 20542631437
noncomputable def c2858tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33cfccf3fff03c0f3f03cff3c003f0000c3f030fc3c3f3f0
noncomputable def c2858tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fcfcff3fcfc00ff033fcfc3f03cfcffcf030fc3c3f0fcfc
noncomputable def c2858tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65340) c2858tll c2858tlr
noncomputable def c2858trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ffcd00fc8f3cdfcf34ffcd03fc4f0cd3fff3fffc003c7f0cd
noncomputable def c2858trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3fc0cff0f3fcfcff0fcf8ff3e0ccf8f33efccfbff3e
noncomputable def c2858tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c2858trl c2858trr
noncomputable def c2858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c2858tl c2858tr
noncomputable def c2858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xfcf0c0), c2858t⟩
theorem c2858tll_closed : every (GhostNGram.checkLocal c2858M c2858S 2) c2858tll.values = true := by
  decide +kernel
theorem c2858tlr_closed : every (GhostNGram.checkLocal c2858M c2858S 2) c2858tlr.values = true := by
  decide +kernel
theorem c2858tl_closed : every (GhostNGram.checkLocal c2858M c2858S 2) c2858tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65340) c2858tll c2858tlr (by decide +kernel) c2858tll_closed c2858tlr_closed
theorem c2858trl_closed : every (GhostNGram.checkLocal c2858M c2858S 2) c2858trl.values = true := by
  decide +kernel
theorem c2858trr_closed : every (GhostNGram.checkLocal c2858M c2858S 2) c2858trr.values = true := by
  decide +kernel
theorem c2858tr_closed : every (GhostNGram.checkLocal c2858M c2858S 2) c2858tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c2858trl c2858trr (by decide +kernel) c2858trl_closed c2858trr_closed
theorem c2858t_closed : every (GhostNGram.checkLocal c2858M c2858S 2) c2858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c2858tl c2858tr (by decide +kernel) c2858tl_closed c2858tr_closed
noncomputable def c2858 : VerifiedNonhalting4 := ⟨c2858M,
  GhostNGram.check_neverHalts c2858M c2858S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2858t_closed)⟩
noncomputable def c2859M : Machine 4 := unpackMachine4 21822631437
noncomputable def c2859tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8ef339ce6a23bc80739a88ef239ce6a23bcbe739a8000e000e250003a9b789400000000600f14800018001e200012323bc80039a8
noncomputable def c2859tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x78cd4dddc000ef9ce740003ce739d001e23537770003b5f39d03c7639ab2d0f1dce6acb4000ea6be7400038e739d0
noncomputable def c2859tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1038711434420) c2859tll c2859tlr
noncomputable def c2859trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf1dce7356501e2000d494f1d80735653c7639cd5940003e73a1d0000a6dca0400029afa1d0000d7ce8740004e73a1d
noncomputable def c2859trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3cd4d7c701e239a9bb8078ce6a6ee00003536e7c0004e743820000db94e0800035f43820000f9d0e08003806a6c6
noncomputable def c2859tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c2859trl c2859trr
noncomputable def c2859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c2859tl c2859tr
noncomputable def c2859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x14dbce737ce639cdaf98073535f35346a6ce6a1cd401a80018000), (unpackWindows 4 3 5 0x3c7603c40038000), c2859t⟩
theorem c2859tll_closed : every (GhostNGram.checkLocal c2859M c2859S 2) c2859tll.values = true := by
  decide +kernel
theorem c2859tlr_closed : every (GhostNGram.checkLocal c2859M c2859S 2) c2859tlr.values = true := by
  decide +kernel
theorem c2859tl_closed : every (GhostNGram.checkLocal c2859M c2859S 2) c2859tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1038711434420) c2859tll c2859tlr (by decide +kernel) c2859tll_closed c2859tlr_closed
theorem c2859trl_closed : every (GhostNGram.checkLocal c2859M c2859S 2) c2859trl.values = true := by
  decide +kernel
theorem c2859trr_closed : every (GhostNGram.checkLocal c2859M c2859S 2) c2859trr.values = true := by
  decide +kernel
theorem c2859tr_closed : every (GhostNGram.checkLocal c2859M c2859S 2) c2859tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c2859trl c2859trr (by decide +kernel) c2859trl_closed c2859trr_closed
theorem c2859t_closed : every (GhostNGram.checkLocal c2859M c2859S 2) c2859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c2859tl c2859tr (by decide +kernel) c2859tl_closed c2859tr_closed
noncomputable def c2859 : VerifiedNonhalting4 := ⟨c2859M,
  GhostNGram.check_neverHalts c2859M c2859S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2859t_closed)⟩
noncomputable def c2860M : Machine 4 := unpackMachine4 23102631437
noncomputable def c2860tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3cfffc0f03c3ccf3fcf0000c3f030fc3c3f3f0
noncomputable def c2860tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff00fc8333e0fcf8f3cd0f3f000f13c334ffcd
noncomputable def c2860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c2860tl c2860tr
noncomputable def c2860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2860t⟩
theorem c2860tl_closed : every (GhostNGram.checkLocal c2860M c2860S 2) c2860tl.values = true := by
  decide +kernel
theorem c2860tr_closed : every (GhostNGram.checkLocal c2860M c2860S 2) c2860tr.values = true := by
  decide +kernel
theorem c2860t_closed : every (GhostNGram.checkLocal c2860M c2860S 2) c2860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c2860tl c2860tr (by decide +kernel) c2860tl_closed c2860tr_closed
noncomputable def c2860 : VerifiedNonhalting4 := ⟨c2860M,
  GhostNGram.check_neverHalts c2860M c2860S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2860t_closed)⟩
noncomputable def c2861M : Machine 4 := unpackMachine4 1285039437
noncomputable def c2861tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfccfc0c3cf0f30f000c3c3003c03f0
noncomputable def c2861tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7ffc03c73fc33f3cfc0ff0ffc
noncomputable def c2861tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c2861tll c2861tlr
noncomputable def c2861trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc83f2cfc8ccdcfc4ff1ffc7ccd
noncomputable def c2861trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f30f3c3ffce0f3b3ce3f3830f
noncomputable def c2861tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2861trl c2861trr
noncomputable def c2861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2861tl c2861tr
noncomputable def c2861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2861t⟩
theorem c2861tll_closed : every (GhostNGram.checkLocal c2861M c2861S 1) c2861tll.values = true := by
  decide +kernel
theorem c2861tlr_closed : every (GhostNGram.checkLocal c2861M c2861S 1) c2861tlr.values = true := by
  decide +kernel
theorem c2861tl_closed : every (GhostNGram.checkLocal c2861M c2861S 1) c2861tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c2861tll c2861tlr (by decide +kernel) c2861tll_closed c2861tlr_closed
theorem c2861trl_closed : every (GhostNGram.checkLocal c2861M c2861S 1) c2861trl.values = true := by
  decide +kernel
theorem c2861trr_closed : every (GhostNGram.checkLocal c2861M c2861S 1) c2861trr.values = true := by
  decide +kernel
theorem c2861tr_closed : every (GhostNGram.checkLocal c2861M c2861S 1) c2861tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2861trl c2861trr (by decide +kernel) c2861trl_closed c2861trr_closed
theorem c2861t_closed : every (GhostNGram.checkLocal c2861M c2861S 1) c2861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2861tl c2861tr (by decide +kernel) c2861tl_closed c2861tr_closed
noncomputable def c2861 : VerifiedNonhalting4 := ⟨c2861M,
  GhostNGram.check_neverHalts c2861M c2861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2861t_closed)⟩
noncomputable def c2862M : Machine 4 := unpackMachine4 1294639437
noncomputable def c2862tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3f330fc3c3f300fcfc0f000fc0c3f0303c303c3c0f0003c000303c0c3f030c03c0f03c
noncomputable def c2862tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c33430cdcc334f3f10cfc733f1fcfc4c3f100fc703f1003c733fc3cff3f3fcc03c7c3f1
noncomputable def c2862tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13308) c2862tll c2862tlr
noncomputable def c2862trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3f3b0fce33f3bfff2cffc8fff203f3bcff2c3fc8cff2f0fc803f2c0fc8c3f203fc83ff2
noncomputable def c2862trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3cfc0f3cc3cffcc3f330f3cc3c03cff0c3f030f30c3fffcecff38ffce00c3c330f
noncomputable def c2862tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16334) c2862trl c2862trr
noncomputable def c2862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c2862tl c2862tr
noncomputable def c2862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2862t⟩
theorem c2862tll_closed : every (GhostNGram.checkLocal c2862M c2862S 2) c2862tll.values = true := by
  decide +kernel
theorem c2862tlr_closed : every (GhostNGram.checkLocal c2862M c2862S 2) c2862tlr.values = true := by
  decide +kernel
theorem c2862tl_closed : every (GhostNGram.checkLocal c2862M c2862S 2) c2862tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13308) c2862tll c2862tlr (by decide +kernel) c2862tll_closed c2862tlr_closed
theorem c2862trl_closed : every (GhostNGram.checkLocal c2862M c2862S 2) c2862trl.values = true := by
  decide +kernel
theorem c2862trr_closed : every (GhostNGram.checkLocal c2862M c2862S 2) c2862trr.values = true := by
  decide +kernel
theorem c2862tr_closed : every (GhostNGram.checkLocal c2862M c2862S 2) c2862tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16334) c2862trl c2862trr (by decide +kernel) c2862trl_closed c2862trr_closed
theorem c2862t_closed : every (GhostNGram.checkLocal c2862M c2862S 2) c2862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c2862tl c2862tr (by decide +kernel) c2862tl_closed c2862tr_closed
noncomputable def c2862 : VerifiedNonhalting4 := ⟨c2862M,
  GhostNGram.check_neverHalts c2862M c2862S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2862t_closed)⟩
noncomputable def c2863M : Machine 4 := unpackMachine4 1301039437
noncomputable def c2863tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf03c3fcf3f3f033fc3fff0303c0ccf0000c3f03003cc0c3f0
noncomputable def c2863tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f0fc3cffcd00fc80fce0cfc43ff10f3f000f1033c4f0cd
noncomputable def c2863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c2863tl c2863tr
noncomputable def c2863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2863t⟩
theorem c2863tl_closed : every (GhostNGram.checkLocal c2863M c2863S 2) c2863tl.values = true := by
  decide +kernel
theorem c2863tr_closed : every (GhostNGram.checkLocal c2863M c2863S 2) c2863tr.values = true := by
  decide +kernel
theorem c2863t_closed : every (GhostNGram.checkLocal c2863M c2863S 2) c2863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c2863tl c2863tr (by decide +kernel) c2863tl_closed c2863tr_closed
noncomputable def c2863 : VerifiedNonhalting4 := ⟨c2863M,
  GhostNGram.check_neverHalts c2863M c2863S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2863t_closed)⟩
noncomputable def c2864M : Machine 4 := unpackMachine4 1317039437
noncomputable def c2864tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff00f133f3cfc3ff03f0cfc00f000c3c30c3c3c3c
noncomputable def c2864tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cffefff830ff3343f23fc7ff133343fe
noncomputable def c2864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2864tl c2864tr
noncomputable def c2864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2864t⟩
theorem c2864tl_closed : every (GhostNGram.checkLocal c2864M c2864S 1) c2864tl.values = true := by
  decide +kernel
theorem c2864tr_closed : every (GhostNGram.checkLocal c2864M c2864S 1) c2864tr.values = true := by
  decide +kernel
theorem c2864t_closed : every (GhostNGram.checkLocal c2864M c2864S 1) c2864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2864tl c2864tr (by decide +kernel) c2864tl_closed c2864tr_closed
noncomputable def c2864 : VerifiedNonhalting4 := ⟨c2864M,
  GhostNGram.check_neverHalts c2864M c2864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2864t_closed)⟩
noncomputable def c2865M : Machine 4 := unpackMachine4 1320239437
noncomputable def c2865tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf10fc4ffc33f3cfcfff03f0cfc00f000c3c30c3c3c3c
noncomputable def c2865tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0f3ffbffe0c3ffcd0fcbccdffc4ccd3f343fe
noncomputable def c2865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2865tl c2865tr
noncomputable def c2865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2865t⟩
theorem c2865tl_closed : every (GhostNGram.checkLocal c2865M c2865S 1) c2865tl.values = true := by
  decide +kernel
theorem c2865tr_closed : every (GhostNGram.checkLocal c2865M c2865S 1) c2865tr.values = true := by
  decide +kernel
theorem c2865t_closed : every (GhostNGram.checkLocal c2865M c2865S 1) c2865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2865tl c2865tr (by decide +kernel) c2865tl_closed c2865tr_closed
noncomputable def c2865 : VerifiedNonhalting4 := ⟨c2865M,
  GhostNGram.check_neverHalts c2865M c2865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2865t_closed)⟩
noncomputable def c2866M : Machine 4 := unpackMachine4 1323439437
noncomputable def c2866tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc4ff1fff3cfc3ff00f1f0f03f0cfc00f000c3c30c3c0cfc
noncomputable def c2866tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3fffe0ff8ffe0c3fc3e33fbc323337ccd0fcbcfe
noncomputable def c2866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2866tl c2866tr
noncomputable def c2866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2866t⟩
theorem c2866tl_closed : every (GhostNGram.checkLocal c2866M c2866S 1) c2866tl.values = true := by
  decide +kernel
theorem c2866tr_closed : every (GhostNGram.checkLocal c2866M c2866S 1) c2866tr.values = true := by
  decide +kernel
theorem c2866t_closed : every (GhostNGram.checkLocal c2866M c2866S 1) c2866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2866tl c2866tr (by decide +kernel) c2866tl_closed c2866tr_closed
noncomputable def c2866 : VerifiedNonhalting4 := ⟨c2866M,
  GhostNGram.check_neverHalts c2866M c2866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2866t_closed)⟩
noncomputable def c2867M : Machine 4 := unpackMachine4 1326639437
noncomputable def c2867tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0fc0c3f3f03ccc0f0f03c303f300f0303c3f030000c0f030003c3c0f0
noncomputable def c2867tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3f10c33733f1f0fc433f13cfc400f100fc4f3fcfc3f033fcfcff0c3f1
noncomputable def c2867tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61692) c2867tll c2867tlr
noncomputable def c2867trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ffecfff8cffefffc80ffef3ff83ff2cffc803f23c337f0cd03fc8fff2
noncomputable def c2867trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3ff3cffcc3c33cfccf3c330fccc3cc30fffff8030ff0c3cf30f
noncomputable def c2867tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65534) c2867trl c2867trr
noncomputable def c2867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c2867tl c2867tr
noncomputable def c2867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2867t⟩
theorem c2867tll_closed : every (GhostNGram.checkLocal c2867M c2867S 2) c2867tll.values = true := by
  decide +kernel
theorem c2867tlr_closed : every (GhostNGram.checkLocal c2867M c2867S 2) c2867tlr.values = true := by
  decide +kernel
theorem c2867tl_closed : every (GhostNGram.checkLocal c2867M c2867S 2) c2867tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61692) c2867tll c2867tlr (by decide +kernel) c2867tll_closed c2867tlr_closed
theorem c2867trl_closed : every (GhostNGram.checkLocal c2867M c2867S 2) c2867trl.values = true := by
  decide +kernel
theorem c2867trr_closed : every (GhostNGram.checkLocal c2867M c2867S 2) c2867trr.values = true := by
  decide +kernel
theorem c2867tr_closed : every (GhostNGram.checkLocal c2867M c2867S 2) c2867tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65534) c2867trl c2867trr (by decide +kernel) c2867trl_closed c2867trr_closed
theorem c2867t_closed : every (GhostNGram.checkLocal c2867M c2867S 2) c2867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c2867tl c2867tr (by decide +kernel) c2867tl_closed c2867tr_closed
noncomputable def c2867 : VerifiedNonhalting4 := ⟨c2867M,
  GhostNGram.check_neverHalts c2867M c2867S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2867t_closed)⟩
noncomputable def c2868M : Machine 4 := unpackMachine4 1333039437
noncomputable def c2868tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff3ffc33f3cfc0ff03f0cfc00f000c3c30c3c3c3c
noncomputable def c2868tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0f3ffbffe0c3fccd0fcbff10fc4ff133343fe
noncomputable def c2868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2868tl c2868tr
noncomputable def c2868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2868t⟩
theorem c2868tl_closed : every (GhostNGram.checkLocal c2868M c2868S 1) c2868tl.values = true := by
  decide +kernel
theorem c2868tr_closed : every (GhostNGram.checkLocal c2868M c2868S 1) c2868tr.values = true := by
  decide +kernel
theorem c2868t_closed : every (GhostNGram.checkLocal c2868M c2868S 1) c2868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2868tl c2868tr (by decide +kernel) c2868tl_closed c2868tr_closed
noncomputable def c2868 : VerifiedNonhalting4 := ⟨c2868M,
  GhostNGram.check_neverHalts c2868M c2868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2868t_closed)⟩
noncomputable def c2869M : Machine 4 := unpackMachine4 1336239437
noncomputable def c2869tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbc5d3cb66a2f148e79bb401dc000e6a2f1700039a801dd3cb66a0078800048c000e000e250f148000180000000006022948000180bc520001230003cf35894
noncomputable def c2869tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf1be5b38e40000000ca0629b80738e43c6e01ce39229be5b38e48de33cb53300788e79bd44de2000d33237880034cc4de33cb5330078b679bd4
noncomputable def c2869tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3235375455156) c2869tll c2869tlr
noncomputable def c2869trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x194e0800066a53828de396cf2e6f14cf2d55d01e33cb55763788073cb9000f96cf2e40038073cb9bc52000d49407880035254de201cf2e5378e5b3cb9
noncomputable def c2869trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3806a747000f96a9d1e378806a7274de396a9c9e378e5aa7278a6ed9e5b18f1bb6796c60000d9e6a7a29b8e796c63c6e39e5b19378806a727
noncomputable def c2869tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15178398) c2869trl c2869trr
noncomputable def c2869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 83055233) c2869tl c2869tr
noncomputable def c2869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x6cf239e679ae5b300e73cb40018000), (unpackWindows 8 3 5 0x3c6f14de378a6f101e378a40038000), c2869t⟩
theorem c2869tll_closed : every (GhostNGram.checkLocal c2869M c2869S 2) c2869tll.values = true := by
  decide +kernel
theorem c2869tlr_closed : every (GhostNGram.checkLocal c2869M c2869S 2) c2869tlr.values = true := by
  decide +kernel
theorem c2869tl_closed : every (GhostNGram.checkLocal c2869M c2869S 2) c2869tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3235375455156) c2869tll c2869tlr (by decide +kernel) c2869tll_closed c2869tlr_closed
theorem c2869trl_closed : every (GhostNGram.checkLocal c2869M c2869S 2) c2869trl.values = true := by
  decide +kernel
theorem c2869trr_closed : every (GhostNGram.checkLocal c2869M c2869S 2) c2869trr.values = true := by
  decide +kernel
theorem c2869tr_closed : every (GhostNGram.checkLocal c2869M c2869S 2) c2869tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15178398) c2869trl c2869trr (by decide +kernel) c2869trl_closed c2869trr_closed
theorem c2869t_closed : every (GhostNGram.checkLocal c2869M c2869S 2) c2869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 83055233) c2869tl c2869tr (by decide +kernel) c2869tl_closed c2869tr_closed
noncomputable def c2869 : VerifiedNonhalting4 := ⟨c2869M,
  GhostNGram.check_neverHalts c2869M c2869S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2869t_closed)⟩
noncomputable def c2870M : Machine 4 := unpackMachine4 1339439437
noncomputable def c2870tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff00f133f3cfc3ff03f0cfc00f000c3c30c3c3c3c
noncomputable def c2870tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cffefff830ff3343f23fc7ff133343fe
noncomputable def c2870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2870tl c2870tr
noncomputable def c2870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2870t⟩
theorem c2870tl_closed : every (GhostNGram.checkLocal c2870M c2870S 1) c2870tl.values = true := by
  decide +kernel
theorem c2870tr_closed : every (GhostNGram.checkLocal c2870M c2870S 1) c2870tr.values = true := by
  decide +kernel
theorem c2870t_closed : every (GhostNGram.checkLocal c2870M c2870S 1) c2870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2870tl c2870tr (by decide +kernel) c2870tl_closed c2870tr_closed
noncomputable def c2870 : VerifiedNonhalting4 := ⟨c2870M,
  GhostNGram.check_neverHalts c2870M c2870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2870t_closed)⟩
noncomputable def c2871M : Machine 4 := unpackMachine4 2561839437
noncomputable def c2871t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0f3fcbccd0fcbff2c3c7cfc03c7c3c00c3c3033f0ccd
noncomputable def c2871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2871t⟩
theorem c2871t_closed : every (GhostNGram.checkLocal c2871M c2871S 1) c2871t.values = true := by
  decide +kernel
noncomputable def c2871 : VerifiedNonhalting4 := ⟨c2871M,
  GhostNGram.check_neverHalts c2871M c2871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2871t_closed)⟩
noncomputable def c2872M : Machine 4 := unpackMachine4 3841839437
noncomputable def c2872tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340f1c3c4ccdf0f0cfc00c3c3030f3cfc
noncomputable def c2872tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0c3f30f3c3cff2c3c83f2cfcbff2
noncomputable def c2872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2872tl c2872tr
noncomputable def c2872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2872t⟩
theorem c2872tl_closed : every (GhostNGram.checkLocal c2872M c2872S 1) c2872tl.values = true := by
  decide +kernel
theorem c2872tr_closed : every (GhostNGram.checkLocal c2872M c2872S 1) c2872tr.values = true := by
  decide +kernel
theorem c2872t_closed : every (GhostNGram.checkLocal c2872M c2872S 1) c2872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2872tl c2872tr (by decide +kernel) c2872tl_closed c2872tr_closed
noncomputable def c2872 : VerifiedNonhalting4 := ⟨c2872M,
  GhostNGram.check_neverHalts c2872M c2872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2872t_closed)⟩
noncomputable def c2873M : Machine 4 := unpackMachine4 5185839437
noncomputable def c2873tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3f3f0fcfc0f030fccc3f300f0c00f3f030000c03030003c0f03c
noncomputable def c2873tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcdc033703f130fc7c3f1003c700f1ccff0f3fcfcff003f1
noncomputable def c2873tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13308) c2873tll c2873tlr
noncomputable def c2873trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff2cffcb0ff233fcbcff230fcbc3f2fc33403f2c0fc80ff2
noncomputable def c2873trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30ffcc3fc0c30cc3f330f30c0fc303fffc80303c0c0cc0c3
noncomputable def c2873tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65522) c2873trl c2873trr
noncomputable def c2873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c2873tl c2873tr
noncomputable def c2873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2873t⟩
theorem c2873tll_closed : every (GhostNGram.checkLocal c2873M c2873S 2) c2873tll.values = true := by
  decide +kernel
theorem c2873tlr_closed : every (GhostNGram.checkLocal c2873M c2873S 2) c2873tlr.values = true := by
  decide +kernel
theorem c2873tl_closed : every (GhostNGram.checkLocal c2873M c2873S 2) c2873tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13308) c2873tll c2873tlr (by decide +kernel) c2873tll_closed c2873tlr_closed
theorem c2873trl_closed : every (GhostNGram.checkLocal c2873M c2873S 2) c2873trl.values = true := by
  decide +kernel
theorem c2873trr_closed : every (GhostNGram.checkLocal c2873M c2873S 2) c2873trr.values = true := by
  decide +kernel
theorem c2873tr_closed : every (GhostNGram.checkLocal c2873M c2873S 2) c2873tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65522) c2873trl c2873trr (by decide +kernel) c2873trl_closed c2873trr_closed
theorem c2873t_closed : every (GhostNGram.checkLocal c2873M c2873S 2) c2873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c2873tl c2873tr (by decide +kernel) c2873tl_closed c2873tr_closed
noncomputable def c2873 : VerifiedNonhalting4 := ⟨c2873M,
  GhostNGram.check_neverHalts c2873M c2873S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2873t_closed)⟩
noncomputable def c2874M : Machine 4 := unpackMachine4 5505839437
noncomputable def c2874tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff00f1f3f3f3c33f0ffcffc3f30f3c033000c3c303cc3c3c
noncomputable def c2874tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3f3c3c30c3c30c3c3f20c0cfcd3337ccdff340c3
noncomputable def c2874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2874tl c2874tr
noncomputable def c2874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2874t⟩
theorem c2874tl_closed : every (GhostNGram.checkLocal c2874M c2874S 1) c2874tl.values = true := by
  decide +kernel
theorem c2874tr_closed : every (GhostNGram.checkLocal c2874M c2874S 1) c2874tr.values = true := by
  decide +kernel
theorem c2874t_closed : every (GhostNGram.checkLocal c2874M c2874S 1) c2874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2874tl c2874tr (by decide +kernel) c2874tl_closed c2874tr_closed
noncomputable def c2874 : VerifiedNonhalting4 := ⟨c2874M,
  GhostNGram.check_neverHalts c2874M c2874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2874t_closed)⟩
noncomputable def c2875M : Machine 4 := unpackMachine4 5633839437
noncomputable def c2875tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0cf0f3c0f3000c0c30f0c3f30
noncomputable def c2875tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x337ffc03c7cfcf0f3f3c33f0ffc
noncomputable def c2875tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c2875tll c2875tlr
noncomputable def c2875trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc83323ccbfcdf3343cd3f34032
noncomputable def c2875trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3c3c30c0c0c3c30f3c3
noncomputable def c2875tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2875trl c2875trr
noncomputable def c2875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2875tl c2875tr
noncomputable def c2875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2875t⟩
theorem c2875tll_closed : every (GhostNGram.checkLocal c2875M c2875S 1) c2875tll.values = true := by
  decide +kernel
theorem c2875tlr_closed : every (GhostNGram.checkLocal c2875M c2875S 1) c2875tlr.values = true := by
  decide +kernel
theorem c2875tl_closed : every (GhostNGram.checkLocal c2875M c2875S 1) c2875tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c2875tll c2875tlr (by decide +kernel) c2875tll_closed c2875tlr_closed
theorem c2875trl_closed : every (GhostNGram.checkLocal c2875M c2875S 1) c2875trl.values = true := by
  decide +kernel
theorem c2875trr_closed : every (GhostNGram.checkLocal c2875M c2875S 1) c2875trr.values = true := by
  decide +kernel
theorem c2875tr_closed : every (GhostNGram.checkLocal c2875M c2875S 1) c2875tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2875trl c2875trr (by decide +kernel) c2875trl_closed c2875trr_closed
theorem c2875t_closed : every (GhostNGram.checkLocal c2875M c2875S 1) c2875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2875tl c2875tr (by decide +kernel) c2875tl_closed c2875tr_closed
noncomputable def c2875 : VerifiedNonhalting4 := ⟨c2875M,
  GhostNGram.check_neverHalts c2875M c2875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2875t_closed)⟩
noncomputable def c2876M : Machine 4 := unpackMachine4 6145839437
noncomputable def c2876tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf13ff3ffc33f3c3cfcf3cfc3fc3cf00fc3f3000c3c3003c3ff0
noncomputable def c2876tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0fcfcf0f30fcc30f0ccffcd0fc83cd3337ccd3f340f3
noncomputable def c2876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2876tl c2876tr
noncomputable def c2876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2876t⟩
theorem c2876tl_closed : every (GhostNGram.checkLocal c2876M c2876S 1) c2876tl.values = true := by
  decide +kernel
theorem c2876tr_closed : every (GhostNGram.checkLocal c2876M c2876S 1) c2876tr.values = true := by
  decide +kernel
theorem c2876t_closed : every (GhostNGram.checkLocal c2876M c2876S 1) c2876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2876tl c2876tr (by decide +kernel) c2876tl_closed c2876tr_closed
noncomputable def c2876 : VerifiedNonhalting4 := ⟨c2876M,
  GhostNGram.check_neverHalts c2876M c2876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2876t_closed)⟩
noncomputable def c2877M : Machine 4 := unpackMachine4 6273839437
noncomputable def c2877t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3c30f3c3c0f33fcbff2c3cfccd03c4ccd33f0030f0c3c3cf3f03f2
noncomputable def c2877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2877t⟩
theorem c2877t_closed : every (GhostNGram.checkLocal c2877M c2877S 1) c2877t.values = true := by
  decide +kernel
noncomputable def c2877 : VerifiedNonhalting4 := ⟨c2877M,
  GhostNGram.check_neverHalts c2877M c2877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2877t_closed)⟩
noncomputable def c2878M : Machine 4 := unpackMachine4 7745839437
noncomputable def c2878tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf0cfc30f3ff000f3c3cf3c3f3003c3c3000c0c303cc03f0
noncomputable def c2878tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f0c0ffcd0fc830ff3340cd33340f13ff3ffc0fc4fcd
noncomputable def c2878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2878tl c2878tr
noncomputable def c2878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2878t⟩
theorem c2878tl_closed : every (GhostNGram.checkLocal c2878M c2878S 1) c2878tl.values = true := by
  decide +kernel
theorem c2878tr_closed : every (GhostNGram.checkLocal c2878M c2878S 1) c2878tr.values = true := by
  decide +kernel
theorem c2878t_closed : every (GhostNGram.checkLocal c2878M c2878S 1) c2878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2878tl c2878tr (by decide +kernel) c2878tl_closed c2878tr_closed
noncomputable def c2878 : VerifiedNonhalting4 := ⟨c2878M,
  GhostNGram.check_neverHalts c2878M c2878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2878t_closed)⟩
noncomputable def c2879M : Machine 4 := unpackMachine4 7809839437
noncomputable def c2879tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfcf3f3c3c00f0c3cfcf3f30f3c3c3000c0c303cc3ff0
noncomputable def c2879tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3c303ff343f20c3cccdf3343f1fff00f10334fcd
noncomputable def c2879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2879tl c2879tr
noncomputable def c2879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2879t⟩
theorem c2879tl_closed : every (GhostNGram.checkLocal c2879M c2879S 1) c2879tl.values = true := by
  decide +kernel
theorem c2879tr_closed : every (GhostNGram.checkLocal c2879M c2879S 1) c2879tr.values = true := by
  decide +kernel
theorem c2879t_closed : every (GhostNGram.checkLocal c2879M c2879S 1) c2879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2879tl c2879tr (by decide +kernel) c2879tl_closed c2879tr_closed
noncomputable def c2879 : VerifiedNonhalting4 := ⟨c2879M,
  GhostNGram.check_neverHalts c2879M c2879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2879t_closed)⟩
noncomputable def c2880M : Machine 4 := unpackMachine4 7873839437
noncomputable def c2880tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f3cfc3cf0c3cf0f3f3cffc3f30f3c3c3000c0c303cc003c
noncomputable def c2880tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3c30303c83f20c3fccd3f340cdfff00f13337fcd
noncomputable def c2880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2880tl c2880tr
noncomputable def c2880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2880t⟩
theorem c2880tl_closed : every (GhostNGram.checkLocal c2880M c2880S 1) c2880tl.values = true := by
  decide +kernel
theorem c2880tr_closed : every (GhostNGram.checkLocal c2880M c2880S 1) c2880tr.values = true := by
  decide +kernel
theorem c2880t_closed : every (GhostNGram.checkLocal c2880M c2880S 1) c2880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2880tl c2880tr (by decide +kernel) c2880tl_closed c2880tr_closed
noncomputable def c2880 : VerifiedNonhalting4 := ⟨c2880M,
  GhostNGram.check_neverHalts c2880M c2880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2880t_closed)⟩
noncomputable def c2881M : Machine 4 := unpackMachine4 7937839437
noncomputable def c2881tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff3cfc3ff3f3c30f3c3c33f3ff0fcc3cf00cc003030c3c303cc003c
noncomputable def c2881tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cffc3c0cf0c3c3c3003cf0f0c0ffcd0fcbccd0334ccd3f340c3
noncomputable def c2881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2881tl c2881tr
noncomputable def c2881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2881t⟩
theorem c2881tl_closed : every (GhostNGram.checkLocal c2881M c2881S 1) c2881tl.values = true := by
  decide +kernel
theorem c2881tr_closed : every (GhostNGram.checkLocal c2881M c2881S 1) c2881tr.values = true := by
  decide +kernel
theorem c2881t_closed : every (GhostNGram.checkLocal c2881M c2881S 1) c2881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2881tl c2881tr (by decide +kernel) c2881tl_closed c2881tr_closed
noncomputable def c2881 : VerifiedNonhalting4 := ⟨c2881M,
  GhostNGram.check_neverHalts c2881M c2881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2881t_closed)⟩
noncomputable def c2882M : Machine 4 := unpackMachine4 8065839437
noncomputable def c2882tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfcf3f3c3c00f0c3cfcf3f30f3c3c3000c0c303cc3ff0
noncomputable def c2882tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0f0fc83030c3fccd3f340cdfff00f13337fcd
noncomputable def c2882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2882tl c2882tr
noncomputable def c2882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2882t⟩
theorem c2882tl_closed : every (GhostNGram.checkLocal c2882M c2882S 1) c2882tl.values = true := by
  decide +kernel
theorem c2882tr_closed : every (GhostNGram.checkLocal c2882M c2882S 1) c2882tr.values = true := by
  decide +kernel
theorem c2882t_closed : every (GhostNGram.checkLocal c2882M c2882S 1) c2882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2882tl c2882tr (by decide +kernel) c2882tl_closed c2882tr_closed
noncomputable def c2882 : VerifiedNonhalting4 := ⟨c2882M,
  GhostNGram.check_neverHalts c2882M c2882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2882t_closed)⟩
noncomputable def c2883M : Machine 4 := unpackMachine4 8129839437
noncomputable def c2883tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f3cfc3cf0c3cf0f3f3cffc3f30f3c3c3000c0c303cc003c
noncomputable def c2883tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f0c0c0f20fc830f3f34ccdf3340f1fff00310337fcd
noncomputable def c2883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2883tl c2883tr
noncomputable def c2883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2883t⟩
theorem c2883tl_closed : every (GhostNGram.checkLocal c2883M c2883S 1) c2883tl.values = true := by
  decide +kernel
theorem c2883tr_closed : every (GhostNGram.checkLocal c2883M c2883S 1) c2883tr.values = true := by
  decide +kernel
theorem c2883t_closed : every (GhostNGram.checkLocal c2883M c2883S 1) c2883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2883tl c2883tr (by decide +kernel) c2883tl_closed c2883tr_closed
noncomputable def c2883 : VerifiedNonhalting4 := ⟨c2883M,
  GhostNGram.check_neverHalts c2883M c2883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2883t_closed)⟩
noncomputable def c2884M : Machine 4 := unpackMachine4 8193839437
noncomputable def c2884tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfcf3f3c3c00f0c3cfcf3f30f3c3c3000c0c303cc3ff0
noncomputable def c2884tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3c30300c83f20c3fccd3f340cdfff00f13337fcd
noncomputable def c2884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2884tl c2884tr
noncomputable def c2884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2884t⟩
theorem c2884tl_closed : every (GhostNGram.checkLocal c2884M c2884S 1) c2884tl.values = true := by
  decide +kernel
theorem c2884tr_closed : every (GhostNGram.checkLocal c2884M c2884S 1) c2884tr.values = true := by
  decide +kernel
theorem c2884t_closed : every (GhostNGram.checkLocal c2884M c2884S 1) c2884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2884tl c2884tr (by decide +kernel) c2884tl_closed c2884tr_closed
noncomputable def c2884 : VerifiedNonhalting4 := ⟨c2884M,
  GhostNGram.check_neverHalts c2884M c2884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2884t_closed)⟩
noncomputable def c2885M : Machine 4 := unpackMachine4 8257839437
noncomputable def c2885tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfcf3f3c3c00f0c3cfcf3f30f3c3c3000c0c303cc3ff0
noncomputable def c2885tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3c3030fc80030c3fccd3f340cdfff00f13337fcd
noncomputable def c2885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2885tl c2885tr
noncomputable def c2885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2885t⟩
theorem c2885tl_closed : every (GhostNGram.checkLocal c2885M c2885S 1) c2885tl.values = true := by
  decide +kernel
theorem c2885tr_closed : every (GhostNGram.checkLocal c2885M c2885S 1) c2885tr.values = true := by
  decide +kernel
theorem c2885t_closed : every (GhostNGram.checkLocal c2885M c2885S 1) c2885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2885tl c2885tr (by decide +kernel) c2885tl_closed c2885tr_closed
noncomputable def c2885 : VerifiedNonhalting4 := ⟨c2885M,
  GhostNGram.check_neverHalts c2885M c2885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2885t_closed)⟩
noncomputable def c2886M : Machine 4 := unpackMachine4 8385839437
noncomputable def c2886tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf0cfc30f3ff000f3c3cf3c3f3033c3c3000c0c303cc0ff0
noncomputable def c2886tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f0ccffcd0fc830f0f34ccdf3340f13ff3ffc0334fcd
noncomputable def c2886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2886tl c2886tr
noncomputable def c2886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2886t⟩
theorem c2886tl_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886tl.values = true := by
  decide +kernel
theorem c2886tr_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886tr.values = true := by
  decide +kernel
theorem c2886t_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2886tl c2886tr (by decide +kernel) c2886tl_closed c2886tr_closed
noncomputable def c2886 : VerifiedNonhalting4 := ⟨c2886M,
  GhostNGram.check_neverHalts c2886M c2886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2886t_closed)⟩
noncomputable def c2887M : Machine 4 := unpackMachine4 8513839437
noncomputable def c2887tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f0ffcfcf0c3cf0f0cfcffc3f30f3c3c3000c0c303cc003c
noncomputable def c2887tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3c3330fc8ff20c3cfcdff34ccd03c40cdf334cf2
noncomputable def c2887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2887tl c2887tr
noncomputable def c2887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2887t⟩
theorem c2887tl_closed : every (GhostNGram.checkLocal c2887M c2887S 1) c2887tl.values = true := by
  decide +kernel
theorem c2887tr_closed : every (GhostNGram.checkLocal c2887M c2887S 1) c2887tr.values = true := by
  decide +kernel
theorem c2887t_closed : every (GhostNGram.checkLocal c2887M c2887S 1) c2887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2887tl c2887tr (by decide +kernel) c2887tl_closed c2887tr_closed
noncomputable def c2887 : VerifiedNonhalting4 := ⟨c2887M,
  GhostNGram.check_neverHalts c2887M c2887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2887t_closed)⟩
noncomputable def c2888M : Machine 4 := unpackMachine4 8577839437
noncomputable def c2888tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff3cfc3ff3f3cf0f0f3c33f003cf3c3ff03cc003030c3c30fcc0c3c
noncomputable def c2888tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccf0c3cff3f03cf0f0ccffcd0fcbccd0334ccd3f34cf3
noncomputable def c2888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2888tl c2888tr
noncomputable def c2888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2888t⟩
theorem c2888tl_closed : every (GhostNGram.checkLocal c2888M c2888S 1) c2888tl.values = true := by
  decide +kernel
theorem c2888tr_closed : every (GhostNGram.checkLocal c2888M c2888S 1) c2888tr.values = true := by
  decide +kernel
theorem c2888t_closed : every (GhostNGram.checkLocal c2888M c2888S 1) c2888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2888tl c2888tr (by decide +kernel) c2888tl_closed c2888tr_closed
noncomputable def c2888 : VerifiedNonhalting4 := ⟨c2888M,
  GhostNGram.check_neverHalts c2888M c2888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2888t_closed)⟩
noncomputable def c2889M : Machine 4 := unpackMachine4 8705839437
noncomputable def c2889tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f3cfcf0f003c30f3f3cf3c3f3003c3c3000c0c303cc3ff0
noncomputable def c2889tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3c333ff343f20c3cccdf3343f1fff00f10334fcd
noncomputable def c2889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2889tl c2889tr
noncomputable def c2889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2889t⟩
theorem c2889tl_closed : every (GhostNGram.checkLocal c2889M c2889S 1) c2889tl.values = true := by
  decide +kernel
theorem c2889tr_closed : every (GhostNGram.checkLocal c2889M c2889S 1) c2889tr.values = true := by
  decide +kernel
theorem c2889t_closed : every (GhostNGram.checkLocal c2889M c2889S 1) c2889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2889tl c2889tr (by decide +kernel) c2889tl_closed c2889tr_closed
noncomputable def c2889 : VerifiedNonhalting4 := ⟨c2889M,
  GhostNGram.check_neverHalts c2889M c2889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2889t_closed)⟩
noncomputable def c2890M : Machine 4 := unpackMachine4 8769839437
noncomputable def c2890tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfcf3f3c3c00f0c3cfcf3f30f3c3c3000c0c303cc3ff0
noncomputable def c2890tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0f0fc83330c3fccd3f340cdfff00f13337fcd
noncomputable def c2890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2890tl c2890tr
noncomputable def c2890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2890t⟩
theorem c2890tl_closed : every (GhostNGram.checkLocal c2890M c2890S 1) c2890tl.values = true := by
  decide +kernel
theorem c2890tr_closed : every (GhostNGram.checkLocal c2890M c2890S 1) c2890tr.values = true := by
  decide +kernel
theorem c2890t_closed : every (GhostNGram.checkLocal c2890M c2890S 1) c2890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2890tl c2890tr (by decide +kernel) c2890tl_closed c2890tr_closed
noncomputable def c2890 : VerifiedNonhalting4 := ⟨c2890M,
  GhostNGram.check_neverHalts c2890M c2890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2890t_closed)⟩
noncomputable def c2891M : Machine 4 := unpackMachine4 8833839437
noncomputable def c2891tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f3cfc3cf0c3cf0f3f3cffc3f30f3c3c3000c0c303cc003c
noncomputable def c2891tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3c33303c83f20c3fccd3f340cdfff00f13337fcd
noncomputable def c2891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2891tl c2891tr
noncomputable def c2891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2891t⟩
theorem c2891tl_closed : every (GhostNGram.checkLocal c2891M c2891S 1) c2891tl.values = true := by
  decide +kernel
theorem c2891tr_closed : every (GhostNGram.checkLocal c2891M c2891S 1) c2891tr.values = true := by
  decide +kernel
theorem c2891t_closed : every (GhostNGram.checkLocal c2891M c2891S 1) c2891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2891tl c2891tr (by decide +kernel) c2891tl_closed c2891tr_closed
noncomputable def c2891 : VerifiedNonhalting4 := ⟨c2891M,
  GhostNGram.check_neverHalts c2891M c2891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2891t_closed)⟩
noncomputable def c2892M : Machine 4 := unpackMachine4 8897839437
noncomputable def c2892tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f0ffcfcf0c3cf0f0cfcffc3f30f3c3c3000c0c303cc003c
noncomputable def c2892tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3c3f30ccc0f30c3cfcdff34ccd03c40cdf3343f2
noncomputable def c2892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2892tl c2892tr
noncomputable def c2892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2892t⟩
theorem c2892tl_closed : every (GhostNGram.checkLocal c2892M c2892S 1) c2892tl.values = true := by
  decide +kernel
theorem c2892tr_closed : every (GhostNGram.checkLocal c2892M c2892S 1) c2892tr.values = true := by
  decide +kernel
theorem c2892t_closed : every (GhostNGram.checkLocal c2892M c2892S 1) c2892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2892tl c2892tr (by decide +kernel) c2892tl_closed c2892tr_closed
noncomputable def c2892 : VerifiedNonhalting4 := ⟨c2892M,
  GhostNGram.check_neverHalts c2892M c2892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2892t_closed)⟩
noncomputable def c2893M : Machine 4 := unpackMachine4 9025839437
noncomputable def c2893tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c7ffc00c7cfcfcf0cfc3ff3c3cffc0c3cfcc0030f0c0330f3c0f3c
noncomputable def c2893tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0f303c003003fc0f03c8fcdff34ccd3037c0df3343f2
noncomputable def c2893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c2893tl c2893tr
noncomputable def c2893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2893t⟩
theorem c2893tl_closed : every (GhostNGram.checkLocal c2893M c2893S 1) c2893tl.values = true := by
  decide +kernel
theorem c2893tr_closed : every (GhostNGram.checkLocal c2893M c2893S 1) c2893tr.values = true := by
  decide +kernel
theorem c2893t_closed : every (GhostNGram.checkLocal c2893M c2893S 1) c2893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c2893tl c2893tr (by decide +kernel) c2893tl_closed c2893tr_closed
noncomputable def c2893 : VerifiedNonhalting4 := ⟨c2893M,
  GhostNGram.check_neverHalts c2893M c2893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2893t_closed)⟩
noncomputable def c2894M : Machine 4 := unpackMachine4 9089839437
noncomputable def c2894tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c40310cc4ffc33f3cfcfff0f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c2894tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0f303c003003fc0f03c8fcdff34ccd3037c0df3343f2
noncomputable def c2894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c2894tl c2894tr
noncomputable def c2894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2894t⟩
theorem c2894tl_closed : every (GhostNGram.checkLocal c2894M c2894S 1) c2894tl.values = true := by
  decide +kernel
theorem c2894tr_closed : every (GhostNGram.checkLocal c2894M c2894S 1) c2894tr.values = true := by
  decide +kernel
theorem c2894t_closed : every (GhostNGram.checkLocal c2894M c2894S 1) c2894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c2894tl c2894tr (by decide +kernel) c2894tl_closed c2894tr_closed
noncomputable def c2894 : VerifiedNonhalting4 := ⟨c2894M,
  GhostNGram.check_neverHalts c2894M c2894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2894t_closed)⟩
noncomputable def c2895M : Machine 4 := unpackMachine4 9153839437
noncomputable def c2895tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c2895tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xdfff003103c7cfc3cf3f3c33f0ffc
noncomputable def c2895tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c2895tll c2895tlr
noncomputable def c2895trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3323f37fcd00cbccdf0340cd33343cd
noncomputable def c2895trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3c00f0fc80030c0cc0f
noncomputable def c2895tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2895trl c2895trr
noncomputable def c2895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2895tl c2895tr
noncomputable def c2895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2895t⟩
theorem c2895tll_closed : every (GhostNGram.checkLocal c2895M c2895S 1) c2895tll.values = true := by
  decide +kernel
theorem c2895tlr_closed : every (GhostNGram.checkLocal c2895M c2895S 1) c2895tlr.values = true := by
  decide +kernel
theorem c2895tl_closed : every (GhostNGram.checkLocal c2895M c2895S 1) c2895tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c2895tll c2895tlr (by decide +kernel) c2895tll_closed c2895tlr_closed
theorem c2895trl_closed : every (GhostNGram.checkLocal c2895M c2895S 1) c2895trl.values = true := by
  decide +kernel
theorem c2895trr_closed : every (GhostNGram.checkLocal c2895M c2895S 1) c2895trr.values = true := by
  decide +kernel
theorem c2895tr_closed : every (GhostNGram.checkLocal c2895M c2895S 1) c2895tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2895trl c2895trr (by decide +kernel) c2895trl_closed c2895trr_closed
theorem c2895t_closed : every (GhostNGram.checkLocal c2895M c2895S 1) c2895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2895tl c2895tr (by decide +kernel) c2895tl_closed c2895tr_closed
noncomputable def c2895 : VerifiedNonhalting4 := ⟨c2895M,
  GhostNGram.check_neverHalts c2895M c2895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2895t_closed)⟩
noncomputable def c2896M : Machine 4 := unpackMachine4 9217839437
noncomputable def c2896tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c2896tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30340f10034031f3f0ffcfff0331
noncomputable def c2896tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c2896tll c2896tlr
noncomputable def c2896trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30fc80030c0ffcd3337ccd3f340f2
noncomputable def c2896trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff0f033c30f003cc0ff03cf0f
noncomputable def c2896tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c2896trl c2896trr
noncomputable def c2896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2896tl c2896tr
noncomputable def c2896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2896t⟩
theorem c2896tll_closed : every (GhostNGram.checkLocal c2896M c2896S 1) c2896tll.values = true := by
  decide +kernel
theorem c2896tlr_closed : every (GhostNGram.checkLocal c2896M c2896S 1) c2896tlr.values = true := by
  decide +kernel
theorem c2896tl_closed : every (GhostNGram.checkLocal c2896M c2896S 1) c2896tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c2896tll c2896tlr (by decide +kernel) c2896tll_closed c2896tlr_closed
theorem c2896trl_closed : every (GhostNGram.checkLocal c2896M c2896S 1) c2896trl.values = true := by
  decide +kernel
theorem c2896trr_closed : every (GhostNGram.checkLocal c2896M c2896S 1) c2896trr.values = true := by
  decide +kernel
theorem c2896tr_closed : every (GhostNGram.checkLocal c2896M c2896S 1) c2896tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c2896trl c2896trr (by decide +kernel) c2896trl_closed c2896trr_closed
theorem c2896t_closed : every (GhostNGram.checkLocal c2896M c2896S 1) c2896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2896tl c2896tr (by decide +kernel) c2896tl_closed c2896tr_closed
noncomputable def c2896 : VerifiedNonhalting4 := ⟨c2896M,
  GhostNGram.check_neverHalts c2896M c2896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2896t_closed)⟩
noncomputable def c2897M : Machine 4 := unpackMachine4 9345839437
noncomputable def c2897tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf1fff0031f3f3f3c33f0ffcf0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c2897tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0f303c003003fc0f03c8fcdff34ccd3037c0df3343f2
noncomputable def c2897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c2897tl c2897tr
noncomputable def c2897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2897t⟩
theorem c2897tl_closed : every (GhostNGram.checkLocal c2897M c2897S 1) c2897tl.values = true := by
  decide +kernel
theorem c2897tr_closed : every (GhostNGram.checkLocal c2897M c2897S 1) c2897tr.values = true := by
  decide +kernel
theorem c2897t_closed : every (GhostNGram.checkLocal c2897M c2897S 1) c2897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c2897tl c2897tr (by decide +kernel) c2897tl_closed c2897tr_closed
noncomputable def c2897 : VerifiedNonhalting4 := ⟨c2897M,
  GhostNGram.check_neverHalts c2897M c2897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2897t_closed)⟩
noncomputable def c2898M : Machine 4 := unpackMachine4 9409839437
noncomputable def c2898tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf1fff0031f3f3f3c33f0ffcf0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c2898tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0f303c003003fc0f03c8fcdff34ccd3037c0df3343f2
noncomputable def c2898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c2898tl c2898tr
noncomputable def c2898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2898t⟩
theorem c2898tl_closed : every (GhostNGram.checkLocal c2898M c2898S 1) c2898tl.values = true := by
  decide +kernel
theorem c2898tr_closed : every (GhostNGram.checkLocal c2898M c2898S 1) c2898tr.values = true := by
  decide +kernel
theorem c2898t_closed : every (GhostNGram.checkLocal c2898M c2898S 1) c2898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c2898tl c2898tr (by decide +kernel) c2898tl_closed c2898tr_closed
noncomputable def c2898 : VerifiedNonhalting4 := ⟨c2898M,
  GhostNGram.check_neverHalts c2898M c2898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2898t_closed)⟩
noncomputable def c2899M : Machine 4 := unpackMachine4 9473839437
noncomputable def c2899tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cf3c3ff030f0f3000c0c30f0c3f30
noncomputable def c2899tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3403103c4ffcfcf0cfcf3f3ffc
noncomputable def c2899tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c2899tll c2899tlr
noncomputable def c2899trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cbfcd00cbccdf0340cd3334fcd
noncomputable def c2899trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3cc0f000c303003fc0f
noncomputable def c2899tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2899trl c2899trr
noncomputable def c2899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2899tl c2899tr
noncomputable def c2899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2899t⟩
theorem c2899tll_closed : every (GhostNGram.checkLocal c2899M c2899S 1) c2899tll.values = true := by
  decide +kernel
theorem c2899tlr_closed : every (GhostNGram.checkLocal c2899M c2899S 1) c2899tlr.values = true := by
  decide +kernel
theorem c2899tl_closed : every (GhostNGram.checkLocal c2899M c2899S 1) c2899tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c2899tll c2899tlr (by decide +kernel) c2899tll_closed c2899tlr_closed
theorem c2899trl_closed : every (GhostNGram.checkLocal c2899M c2899S 1) c2899trl.values = true := by
  decide +kernel
theorem c2899trr_closed : every (GhostNGram.checkLocal c2899M c2899S 1) c2899trr.values = true := by
  decide +kernel
theorem c2899tr_closed : every (GhostNGram.checkLocal c2899M c2899S 1) c2899tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2899trl c2899trr (by decide +kernel) c2899trl_closed c2899trr_closed
theorem c2899t_closed : every (GhostNGram.checkLocal c2899M c2899S 1) c2899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2899tl c2899tr (by decide +kernel) c2899tl_closed c2899tr_closed
noncomputable def c2899 : VerifiedNonhalting4 := ⟨c2899M,
  GhostNGram.check_neverHalts c2899M c2899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2899t_closed)⟩
noncomputable def c2900M : Machine 4 := unpackMachine4 9537839437
noncomputable def c2900tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf1fff0031f3f3f3c33f0ffcf0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c2900tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0f303c003003fc0f03c8fcdff34ccd3037c0df3343f2
noncomputable def c2900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c2900tl c2900tr
noncomputable def c2900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2900t⟩
theorem c2900tl_closed : every (GhostNGram.checkLocal c2900M c2900S 1) c2900tl.values = true := by
  decide +kernel
theorem c2900tr_closed : every (GhostNGram.checkLocal c2900M c2900S 1) c2900tr.values = true := by
  decide +kernel
theorem c2900t_closed : every (GhostNGram.checkLocal c2900M c2900S 1) c2900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c2900tl c2900tr (by decide +kernel) c2900tl_closed c2900tr_closed
noncomputable def c2900 : VerifiedNonhalting4 := ⟨c2900M,
  GhostNGram.check_neverHalts c2900M c2900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2900t_closed)⟩
noncomputable def c2901M : Machine 4 := unpackMachine4 9665839437
noncomputable def c2901tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff033c3cf03fc0f3000c0c30f0c3f30
noncomputable def c2901tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13ff3ffc00c4cfcf0f0f3cfcf3cfc
noncomputable def c2901tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c2901tll c2901tlr
noncomputable def c2901trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf20f34fcdff34ccd3037c0d0337ccd
noncomputable def c2901trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3cc0f00cc333003fc0f
noncomputable def c2901tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2901trl c2901trr
noncomputable def c2901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c2901tl c2901tr
noncomputable def c2901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2901t⟩
theorem c2901tll_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901tll.values = true := by
  decide +kernel
theorem c2901tlr_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901tlr.values = true := by
  decide +kernel
theorem c2901tl_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c2901tll c2901tlr (by decide +kernel) c2901tll_closed c2901tlr_closed
theorem c2901trl_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901trl.values = true := by
  decide +kernel
theorem c2901trr_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901trr.values = true := by
  decide +kernel
theorem c2901tr_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2901trl c2901trr (by decide +kernel) c2901trl_closed c2901trr_closed
theorem c2901t_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c2901tl c2901tr (by decide +kernel) c2901tl_closed c2901tr_closed
noncomputable def c2901 : VerifiedNonhalting4 := ⟨c2901M,
  GhostNGram.check_neverHalts c2901M c2901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2901t_closed)⟩
noncomputable def c2902M : Machine 4 := unpackMachine4 9793839437
noncomputable def c2902tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3403103c4ffc33f3cfcfff0f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c2902tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3c30f3c3cc0f00cc00ff03c0f230c8f323f37c0d3337ccdff343f2
noncomputable def c2902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2902tl c2902tr
noncomputable def c2902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2902t⟩
theorem c2902tl_closed : every (GhostNGram.checkLocal c2902M c2902S 1) c2902tl.values = true := by
  decide +kernel
theorem c2902tr_closed : every (GhostNGram.checkLocal c2902M c2902S 1) c2902tr.values = true := by
  decide +kernel
theorem c2902t_closed : every (GhostNGram.checkLocal c2902M c2902S 1) c2902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2902tl c2902tr (by decide +kernel) c2902tl_closed c2902tr_closed
noncomputable def c2902 : VerifiedNonhalting4 := ⟨c2902M,
  GhostNGram.check_neverHalts c2902M c2902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2902t_closed)⟩
noncomputable def c2903M : Machine 4 := unpackMachine4 9857839437
noncomputable def c2903tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c2903tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0d3037c0d3c340f13ff3ffc00c400d
noncomputable def c2903tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2903tll c2903tlr
noncomputable def c2903trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccc33f0ccf3303c83f2f334fcdff34033
noncomputable def c2903trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33fc0fffcc00f303c30f
noncomputable def c2903tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2903trl c2903trr
noncomputable def c2903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2903tl c2903tr
noncomputable def c2903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2903t⟩
theorem c2903tll_closed : every (GhostNGram.checkLocal c2903M c2903S 1) c2903tll.values = true := by
  decide +kernel
theorem c2903tlr_closed : every (GhostNGram.checkLocal c2903M c2903S 1) c2903tlr.values = true := by
  decide +kernel
theorem c2903tl_closed : every (GhostNGram.checkLocal c2903M c2903S 1) c2903tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2903tll c2903tlr (by decide +kernel) c2903tll_closed c2903tlr_closed
theorem c2903trl_closed : every (GhostNGram.checkLocal c2903M c2903S 1) c2903trl.values = true := by
  decide +kernel
theorem c2903trr_closed : every (GhostNGram.checkLocal c2903M c2903S 1) c2903trr.values = true := by
  decide +kernel
theorem c2903tr_closed : every (GhostNGram.checkLocal c2903M c2903S 1) c2903tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2903trl c2903trr (by decide +kernel) c2903trl_closed c2903trr_closed
theorem c2903t_closed : every (GhostNGram.checkLocal c2903M c2903S 1) c2903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2903tl c2903tr (by decide +kernel) c2903tl_closed c2903tr_closed
noncomputable def c2903 : VerifiedNonhalting4 := ⟨c2903M,
  GhostNGram.check_neverHalts c2903M c2903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2903t_closed)⟩
noncomputable def c2904M : Machine 4 := unpackMachine4 9985839437
noncomputable def c2904tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c7ffc00c7cfcfcf0cfc3ff3c3cffc0c3c03c0030f0c3f30f3c0f3c
noncomputable def c2904tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3c30f3c3cc0f00cc00ff03c0f23f37fcd333400d3037c0df3343f2
noncomputable def c2904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2904tl c2904tr
noncomputable def c2904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2904t⟩
theorem c2904tl_closed : every (GhostNGram.checkLocal c2904M c2904S 1) c2904tl.values = true := by
  decide +kernel
theorem c2904tr_closed : every (GhostNGram.checkLocal c2904M c2904S 1) c2904tr.values = true := by
  decide +kernel
theorem c2904t_closed : every (GhostNGram.checkLocal c2904M c2904S 1) c2904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2904tl c2904tr (by decide +kernel) c2904tl_closed c2904tr_closed
noncomputable def c2904 : VerifiedNonhalting4 := ⟨c2904M,
  GhostNGram.check_neverHalts c2904M c2904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2904t_closed)⟩
noncomputable def c2905M : Machine 4 := unpackMachine4 10049839437
noncomputable def c2905tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf1fff0031f3f3f3c33f0ffcf0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c2905tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0f303c033003fc0f03c8fcdff34ccd3037c0df3343f2
noncomputable def c2905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c2905tl c2905tr
noncomputable def c2905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2905t⟩
theorem c2905tl_closed : every (GhostNGram.checkLocal c2905M c2905S 1) c2905tl.values = true := by
  decide +kernel
theorem c2905tr_closed : every (GhostNGram.checkLocal c2905M c2905S 1) c2905tr.values = true := by
  decide +kernel
theorem c2905t_closed : every (GhostNGram.checkLocal c2905M c2905S 1) c2905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c2905tl c2905tr (by decide +kernel) c2905tl_closed c2905tr_closed
noncomputable def c2905 : VerifiedNonhalting4 := ⟨c2905M,
  GhostNGram.check_neverHalts c2905M c2905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2905t_closed)⟩
noncomputable def c2906M : Machine 4 := unpackMachine4 10113839437
noncomputable def c2906tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf1fff0031f3f3f3c33f0ffcf0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c2906tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0f303c033003fc0f03c8fcdff34ccd3037c0df3343f2
noncomputable def c2906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c2906tl c2906tr
noncomputable def c2906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2906t⟩
theorem c2906tl_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906tl.values = true := by
  decide +kernel
theorem c2906tr_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906tr.values = true := by
  decide +kernel
theorem c2906t_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c2906tl c2906tr (by decide +kernel) c2906tl_closed c2906tr_closed
noncomputable def c2906 : VerifiedNonhalting4 := ⟨c2906M,
  GhostNGram.check_neverHalts c2906M c2906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2906t_closed)⟩
noncomputable def c2907M : Machine 4 := unpackMachine4 10177839437
noncomputable def c2907tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3403103c4ffc33f3cfcfff0f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c2907tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3c30f3c3cc0f0fcc00ff03c03303c83f23f37c0d3337ccdff340f3
noncomputable def c2907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2907tl c2907tr
noncomputable def c2907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2907t⟩
theorem c2907tl_closed : every (GhostNGram.checkLocal c2907M c2907S 1) c2907tl.values = true := by
  decide +kernel
theorem c2907tr_closed : every (GhostNGram.checkLocal c2907M c2907S 1) c2907tr.values = true := by
  decide +kernel
theorem c2907t_closed : every (GhostNGram.checkLocal c2907M c2907S 1) c2907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2907tl c2907tr (by decide +kernel) c2907tl_closed c2907tr_closed
noncomputable def c2907 : VerifiedNonhalting4 := ⟨c2907M,
  GhostNGram.check_neverHalts c2907M c2907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2907t_closed)⟩
noncomputable def c2908M : Machine 4 := unpackMachine4 10245039437
noncomputable def c2908tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33c3fcf3f3f0fffc0f03c03cc3f0f0000c3f03000cc3fcf0
noncomputable def c2908tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c03f203038330f3c334f3cd0f3f000f1033c4ffcd
noncomputable def c2908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c2908tl c2908tr
noncomputable def c2908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2908t⟩
theorem c2908tl_closed : every (GhostNGram.checkLocal c2908M c2908S 2) c2908tl.values = true := by
  decide +kernel
theorem c2908tr_closed : every (GhostNGram.checkLocal c2908M c2908S 2) c2908tr.values = true := by
  decide +kernel
theorem c2908t_closed : every (GhostNGram.checkLocal c2908M c2908S 2) c2908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c2908tl c2908tr (by decide +kernel) c2908tl_closed c2908tr_closed
noncomputable def c2908 : VerifiedNonhalting4 := ⟨c2908M,
  GhostNGram.check_neverHalts c2908M c2908S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2908t_closed)⟩
noncomputable def c2909M : Machine 4 := unpackMachine4 10261039437
noncomputable def c2909tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f0f0f33cfcfc3fff03c0f3ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c2909tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f0fc3cffcd00fc80c0e3c334fccd0c3f03cfc003c4f3cd
noncomputable def c2909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65340) c2909tl c2909tr
noncomputable def c2909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2909t⟩
theorem c2909tl_closed : every (GhostNGram.checkLocal c2909M c2909S 2) c2909tl.values = true := by
  decide +kernel
theorem c2909tr_closed : every (GhostNGram.checkLocal c2909M c2909S 2) c2909tr.values = true := by
  decide +kernel
theorem c2909t_closed : every (GhostNGram.checkLocal c2909M c2909S 2) c2909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65340) c2909tl c2909tr (by decide +kernel) c2909tl_closed c2909tr_closed
noncomputable def c2909 : VerifiedNonhalting4 := ⟨c2909M,
  GhostNGram.check_neverHalts c2909M c2909S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2909t_closed)⟩
noncomputable def c2910M : Machine 4 := unpackMachine4 10296239437
noncomputable def c2910tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f0f0f33cfcfc3fff03c0f3ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c2910tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f0fc3cffcd00fc80c3e3c334fccd0c3f03cfc003c4f3cd
noncomputable def c2910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65340) c2910tl c2910tr
noncomputable def c2910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2910t⟩
theorem c2910tl_closed : every (GhostNGram.checkLocal c2910M c2910S 2) c2910tl.values = true := by
  decide +kernel
theorem c2910tr_closed : every (GhostNGram.checkLocal c2910M c2910S 2) c2910tr.values = true := by
  decide +kernel
theorem c2910t_closed : every (GhostNGram.checkLocal c2910M c2910S 2) c2910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65340) c2910tl c2910tr (by decide +kernel) c2910tl_closed c2910tr_closed
noncomputable def c2910 : VerifiedNonhalting4 := ⟨c2910M,
  GhostNGram.check_neverHalts c2910M c2910S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2910t_closed)⟩
noncomputable def c2911M : Machine 4 := unpackMachine4 11585839437
noncomputable def c2911tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff3ffcfcf0cfcf3f3cf0ffc033000c3c30fcc3c3c
noncomputable def c2911tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0f303fc0f0c3c3f2000cfcd3337ccdff3400f
noncomputable def c2911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2911tl c2911tr
noncomputable def c2911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2911t⟩
theorem c2911tl_closed : every (GhostNGram.checkLocal c2911M c2911S 1) c2911tl.values = true := by
  decide +kernel
theorem c2911tr_closed : every (GhostNGram.checkLocal c2911M c2911S 1) c2911tr.values = true := by
  decide +kernel
theorem c2911t_closed : every (GhostNGram.checkLocal c2911M c2911S 1) c2911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2911tl c2911tr (by decide +kernel) c2911tl_closed c2911tr_closed
noncomputable def c2911 : VerifiedNonhalting4 := ⟨c2911M,
  GhostNGram.check_neverHalts c2911M c2911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2911t_closed)⟩
noncomputable def c2912M : Machine 4 := unpackMachine4 11905839437
noncomputable def c2912tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff00f133f3cfc3ff3ff0f0f3f3000c3c30f3c3f3c
noncomputable def c2912tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cc0ff03c30f0fc8003f334fcdff3400f
noncomputable def c2912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2912tl c2912tr
noncomputable def c2912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2912t⟩
theorem c2912tl_closed : every (GhostNGram.checkLocal c2912M c2912S 1) c2912tl.values = true := by
  decide +kernel
theorem c2912tr_closed : every (GhostNGram.checkLocal c2912M c2912S 1) c2912tr.values = true := by
  decide +kernel
theorem c2912t_closed : every (GhostNGram.checkLocal c2912M c2912S 1) c2912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2912tl c2912tr (by decide +kernel) c2912tl_closed c2912tr_closed
noncomputable def c2912 : VerifiedNonhalting4 := ⟨c2912M,
  GhostNGram.check_neverHalts c2912M c2912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2912t_closed)⟩
noncomputable def c2913M : Machine 4 := unpackMachine4 11969839437
noncomputable def c2913tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff0031f3f3f3c33f0ffcf0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c2913tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3fc0f003cc0f0c3c0f20fc8fcd3337ccdff34003
noncomputable def c2913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2913tl c2913tr
noncomputable def c2913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2913t⟩
theorem c2913tl_closed : every (GhostNGram.checkLocal c2913M c2913S 1) c2913tl.values = true := by
  decide +kernel
theorem c2913tr_closed : every (GhostNGram.checkLocal c2913M c2913S 1) c2913tr.values = true := by
  decide +kernel
theorem c2913t_closed : every (GhostNGram.checkLocal c2913M c2913S 1) c2913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2913tl c2913tr (by decide +kernel) c2913tl_closed c2913tr_closed
noncomputable def c2913 : VerifiedNonhalting4 := ⟨c2913M,
  GhostNGram.check_neverHalts c2913M c2913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2913t_closed)⟩
noncomputable def c2914M : Machine 4 := unpackMachine4 12033839437
noncomputable def c2914tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff00f1f3f3f3c33f0ffcffc3f30f3c3c3000c0c303cc3c3c
noncomputable def c2914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0ff03c00f303c30f000c0320fc8fcd3337ccdff34303
noncomputable def c2914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2914tl c2914tr
noncomputable def c2914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2914t⟩
theorem c2914tl_closed : every (GhostNGram.checkLocal c2914M c2914S 1) c2914tl.values = true := by
  decide +kernel
theorem c2914tr_closed : every (GhostNGram.checkLocal c2914M c2914S 1) c2914tr.values = true := by
  decide +kernel
theorem c2914t_closed : every (GhostNGram.checkLocal c2914M c2914S 1) c2914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2914tl c2914tr (by decide +kernel) c2914tl_closed c2914tr_closed
noncomputable def c2914 : VerifiedNonhalting4 := ⟨c2914M,
  GhostNGram.check_neverHalts c2914M c2914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2914t_closed)⟩
noncomputable def c2915M : Machine 4 := unpackMachine4 12545839437
noncomputable def c2915tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffc03c7cfcfcf0cfc3ff3cf0ffc3f3000c3c3003c3c3c
noncomputable def c2915tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0f303fc0f0c3c3f200ccfcd3337ccdff3400f
noncomputable def c2915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2915tl c2915tr
noncomputable def c2915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2915t⟩
theorem c2915tl_closed : every (GhostNGram.checkLocal c2915M c2915S 1) c2915tl.values = true := by
  decide +kernel
theorem c2915tr_closed : every (GhostNGram.checkLocal c2915M c2915S 1) c2915tr.values = true := by
  decide +kernel
theorem c2915t_closed : every (GhostNGram.checkLocal c2915M c2915S 1) c2915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2915tl c2915tr (by decide +kernel) c2915tl_closed c2915tr_closed
noncomputable def c2915 : VerifiedNonhalting4 := ⟨c2915M,
  GhostNGram.check_neverHalts c2915M c2915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2915t_closed)⟩
noncomputable def c2916M : Machine 4 := unpackMachine4 12609839437
noncomputable def c2916tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff00f133f3cfc3ff3ff0f0f3f3000c3c30f3c3f3c
noncomputable def c2916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cc0ff03c30f0fc8033f334fcdff3400f
noncomputable def c2916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2916tl c2916tr
noncomputable def c2916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2916t⟩
theorem c2916tl_closed : every (GhostNGram.checkLocal c2916M c2916S 1) c2916tl.values = true := by
  decide +kernel
theorem c2916tr_closed : every (GhostNGram.checkLocal c2916M c2916S 1) c2916tr.values = true := by
  decide +kernel
theorem c2916t_closed : every (GhostNGram.checkLocal c2916M c2916S 1) c2916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2916tl c2916tr (by decide +kernel) c2916tl_closed c2916tr_closed
noncomputable def c2916 : VerifiedNonhalting4 := ⟨c2916M,
  GhostNGram.check_neverHalts c2916M c2916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2916t_closed)⟩
noncomputable def c2917M : Machine 4 := unpackMachine4 12673839437
noncomputable def c2917tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffcfff0cfc3cf3f3cf3f3ff030f3f3000c3c30f3c3c3c
noncomputable def c2917tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3fc0f003cc0f0c3c0f20fc8fcd3337ccdff34033
noncomputable def c2917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2917tl c2917tr
noncomputable def c2917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2917t⟩
theorem c2917tl_closed : every (GhostNGram.checkLocal c2917M c2917S 1) c2917tl.values = true := by
  decide +kernel
theorem c2917tr_closed : every (GhostNGram.checkLocal c2917M c2917S 1) c2917tr.values = true := by
  decide +kernel
theorem c2917t_closed : every (GhostNGram.checkLocal c2917M c2917S 1) c2917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2917tl c2917tr (by decide +kernel) c2917tl_closed c2917tr_closed
noncomputable def c2917 : VerifiedNonhalting4 := ⟨c2917M,
  GhostNGram.check_neverHalts c2917M c2917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2917t_closed)⟩
noncomputable def c2918M : Machine 4 := unpackMachine4 14145839437
noncomputable def c2918tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f0ffcffc3c3c33f3cf00fc00f000c3c3033c0ff0
noncomputable def c2918tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f0fc83030cfc3cd3f34ccd03c43f1f337fcd
noncomputable def c2918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2918tl c2918tr
noncomputable def c2918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2918t⟩
theorem c2918tl_closed : every (GhostNGram.checkLocal c2918M c2918S 1) c2918tl.values = true := by
  decide +kernel
theorem c2918tr_closed : every (GhostNGram.checkLocal c2918M c2918S 1) c2918tr.values = true := by
  decide +kernel
theorem c2918t_closed : every (GhostNGram.checkLocal c2918M c2918S 1) c2918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2918tl c2918tr (by decide +kernel) c2918tl_closed c2918tr_closed
noncomputable def c2918 : VerifiedNonhalting4 := ⟨c2918M,
  GhostNGram.check_neverHalts c2918M c2918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2918t_closed)⟩
noncomputable def c2919M : Machine 4 := unpackMachine4 14465839437
noncomputable def c2919tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f0ffcf0f3f3c33f3cf03fc3f3000c3c3033c3ff0
noncomputable def c2919tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfc3f20c0c33f0f34fcd03c4ccdf337fcd
noncomputable def c2919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2919tl c2919tr
noncomputable def c2919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2919t⟩
theorem c2919tl_closed : every (GhostNGram.checkLocal c2919M c2919S 1) c2919tl.values = true := by
  decide +kernel
theorem c2919tr_closed : every (GhostNGram.checkLocal c2919M c2919S 1) c2919tr.values = true := by
  decide +kernel
theorem c2919t_closed : every (GhostNGram.checkLocal c2919M c2919S 1) c2919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2919tl c2919tr (by decide +kernel) c2919tl_closed c2919tr_closed
noncomputable def c2919 : VerifiedNonhalting4 := ⟨c2919M,
  GhostNGram.check_neverHalts c2919M c2919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2919t_closed)⟩
noncomputable def c2920M : Machine 4 := unpackMachine4 14529839437
noncomputable def c2920tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f0ffcfcf3c3c3cf0cfcffc3cf03fc3f3000c3c3033c0c3c
noncomputable def c2920tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc30303c83f20cfc3cd3f34ccd00c40f1f337fcd
noncomputable def c2920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2920tl c2920tr
noncomputable def c2920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2920t⟩
theorem c2920tl_closed : every (GhostNGram.checkLocal c2920M c2920S 1) c2920tl.values = true := by
  decide +kernel
theorem c2920tr_closed : every (GhostNGram.checkLocal c2920M c2920S 1) c2920tr.values = true := by
  decide +kernel
theorem c2920t_closed : every (GhostNGram.checkLocal c2920M c2920S 1) c2920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2920tl c2920tr (by decide +kernel) c2920tl_closed c2920tr_closed
noncomputable def c2920 : VerifiedNonhalting4 := ⟨c2920M,
  GhostNGram.check_neverHalts c2920M c2920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2920t_closed)⟩
noncomputable def c2921M : Machine 4 := unpackMachine4 14593839437
noncomputable def c2921tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f0ffcfcf3ff0f0f0cfcf3c3f3033c3c3000c0c303cc0ff0
noncomputable def c2921tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc30300c83f20cfc3cd3f34ccd03c40cdf337fcd
noncomputable def c2921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2921tl c2921tr
noncomputable def c2921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2921t⟩
theorem c2921tl_closed : every (GhostNGram.checkLocal c2921M c2921S 1) c2921tl.values = true := by
  decide +kernel
theorem c2921tr_closed : every (GhostNGram.checkLocal c2921M c2921S 1) c2921tr.values = true := by
  decide +kernel
theorem c2921t_closed : every (GhostNGram.checkLocal c2921M c2921S 1) c2921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2921tl c2921tr (by decide +kernel) c2921tl_closed c2921tr_closed
noncomputable def c2921 : VerifiedNonhalting4 := ⟨c2921M,
  GhostNGram.check_neverHalts c2921M c2921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2921t_closed)⟩
noncomputable def c2922M : Machine 4 := unpackMachine4 15105839437
noncomputable def c2922tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfc3ff3f3cffc3c3c33f0cf0f3c3f3000c3c3003c0ff0
noncomputable def c2922tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f0fc83330cfc3cd3f34ccd03c43f1f337fcd
noncomputable def c2922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2922tl c2922tr
noncomputable def c2922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2922t⟩
theorem c2922tl_closed : every (GhostNGram.checkLocal c2922M c2922S 1) c2922tl.values = true := by
  decide +kernel
theorem c2922tr_closed : every (GhostNGram.checkLocal c2922M c2922S 1) c2922tr.values = true := by
  decide +kernel
theorem c2922t_closed : every (GhostNGram.checkLocal c2922M c2922S 1) c2922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2922tl c2922tr (by decide +kernel) c2922tl_closed c2922tr_closed
noncomputable def c2922 : VerifiedNonhalting4 := ⟨c2922M,
  GhostNGram.check_neverHalts c2922M c2922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2922t_closed)⟩
noncomputable def c2923M : Machine 4 := unpackMachine4 15169839437
noncomputable def c2923tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f0ffcf0f3f3c33f3cf03fc3f3000c3c3033c3ff0
noncomputable def c2923tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfc3f20ccc33f0f34fcd03c4ccdf337fcd
noncomputable def c2923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2923tl c2923tr
noncomputable def c2923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2923t⟩
theorem c2923tl_closed : every (GhostNGram.checkLocal c2923M c2923S 1) c2923tl.values = true := by
  decide +kernel
theorem c2923tr_closed : every (GhostNGram.checkLocal c2923M c2923S 1) c2923tr.values = true := by
  decide +kernel
theorem c2923t_closed : every (GhostNGram.checkLocal c2923M c2923S 1) c2923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2923tl c2923tr (by decide +kernel) c2923tl_closed c2923tr_closed
noncomputable def c2923 : VerifiedNonhalting4 := ⟨c2923M,
  GhostNGram.check_neverHalts c2923M c2923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2923t_closed)⟩
noncomputable def c2924M : Machine 4 := unpackMachine4 15233839437
noncomputable def c2924tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfcf3f0f3c30f3c3cfcf3cf03fc3f3000c3c3033c3ff0
noncomputable def c2924tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc33303c83f20cfc3cd3f34ccdfff00f1f337fcd
noncomputable def c2924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2924tl c2924tr
noncomputable def c2924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2924t⟩
theorem c2924tl_closed : every (GhostNGram.checkLocal c2924M c2924S 1) c2924tl.values = true := by
  decide +kernel
theorem c2924tr_closed : every (GhostNGram.checkLocal c2924M c2924S 1) c2924tr.values = true := by
  decide +kernel
theorem c2924t_closed : every (GhostNGram.checkLocal c2924M c2924S 1) c2924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2924tl c2924tr (by decide +kernel) c2924tl_closed c2924tr_closed
noncomputable def c2924 : VerifiedNonhalting4 := ⟨c2924M,
  GhostNGram.check_neverHalts c2924M c2924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2924t_closed)⟩
noncomputable def c2925M : Machine 4 := unpackMachine4 15365039437
noncomputable def c2925tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf133370f1f3f00f133c40fcc3f0c3c00c3c30f0f0cfc
noncomputable def c2925tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3fff3833fccfc3cecf38ff20fcb3f2ffc8fce
noncomputable def c2925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2925tl c2925tr
noncomputable def c2925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2925t⟩
theorem c2925tl_closed : every (GhostNGram.checkLocal c2925M c2925S 1) c2925tl.values = true := by
  decide +kernel
theorem c2925tr_closed : every (GhostNGram.checkLocal c2925M c2925S 1) c2925tr.values = true := by
  decide +kernel
theorem c2925t_closed : every (GhostNGram.checkLocal c2925M c2925S 1) c2925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2925tl c2925tr (by decide +kernel) c2925tl_closed c2925tr_closed
noncomputable def c2925 : VerifiedNonhalting4 := ⟨c2925M,
  GhostNGram.check_neverHalts c2925M c2925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2925t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part193
