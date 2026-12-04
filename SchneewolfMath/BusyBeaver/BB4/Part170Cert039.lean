import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c2841M : Machine 4 := unpackMachine4 18956837357
noncomputable def c2841tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c7c3f00c33330cc00fc303f0000c030f0cc3c0c3f0
noncomputable def c2841tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c34fff1fffc4030df3fc43ff103fc70ff133fc73ff1
noncomputable def c2841tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c2841tll c2841tlr
noncomputable def c2841trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3833ceccf38f3ce30f37c3cdf0c3403cdc0f34300e
noncomputable def c2841trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0ff003ff00ff303fc303f3c0cc00f3c03cf303f
noncomputable def c2841tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c2841trl c2841trr
noncomputable def c2841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c2841tl c2841tr
noncomputable def c2841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2841t⟩
theorem c2841tll_closed : every (GhostNGram.checkLocal c2841M c2841S 2) c2841tll.values = true := by
  decide +kernel
theorem c2841tlr_closed : every (GhostNGram.checkLocal c2841M c2841S 2) c2841tlr.values = true := by
  decide +kernel
theorem c2841tl_closed : every (GhostNGram.checkLocal c2841M c2841S 2) c2841tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c2841tll c2841tlr (by decide +kernel) c2841tll_closed c2841tlr_closed
theorem c2841trl_closed : every (GhostNGram.checkLocal c2841M c2841S 2) c2841trl.values = true := by
  decide +kernel
theorem c2841trr_closed : every (GhostNGram.checkLocal c2841M c2841S 2) c2841trr.values = true := by
  decide +kernel
theorem c2841tr_closed : every (GhostNGram.checkLocal c2841M c2841S 2) c2841tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c2841trl c2841trr (by decide +kernel) c2841trl_closed c2841trr_closed
theorem c2841t_closed : every (GhostNGram.checkLocal c2841M c2841S 2) c2841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c2841tl c2841tr (by decide +kernel) c2841tl_closed c2841tr_closed
noncomputable def c2841 : VerifiedNonhalting4 := ⟨c2841M,
  GhostNGram.check_neverHalts c2841M c2841S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2841t_closed)⟩
noncomputable def c2842M : Machine 4 := unpackMachine4 18956837377
noncomputable def c2842tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c7c3f00c33330cc00fc303f0000c030f0cc3c0c3f0
noncomputable def c2842tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f34fff1fffc403cdf3fc43ff103fc70ff133fc73ff1
noncomputable def c2842tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c2842tll c2842tlr
noncomputable def c2842trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3833ceccf38f3cec0c38c30ef0f34300e00c3bc30e
noncomputable def c2842trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0ff003ff00ff303fc303f3c0cc00f3c03cf303f
noncomputable def c2842tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c2842trl c2842trr
noncomputable def c2842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c2842tl c2842tr
noncomputable def c2842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2842t⟩
theorem c2842tll_closed : every (GhostNGram.checkLocal c2842M c2842S 2) c2842tll.values = true := by
  decide +kernel
theorem c2842tlr_closed : every (GhostNGram.checkLocal c2842M c2842S 2) c2842tlr.values = true := by
  decide +kernel
theorem c2842tl_closed : every (GhostNGram.checkLocal c2842M c2842S 2) c2842tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c2842tll c2842tlr (by decide +kernel) c2842tll_closed c2842tlr_closed
theorem c2842trl_closed : every (GhostNGram.checkLocal c2842M c2842S 2) c2842trl.values = true := by
  decide +kernel
theorem c2842trr_closed : every (GhostNGram.checkLocal c2842M c2842S 2) c2842trr.values = true := by
  decide +kernel
theorem c2842tr_closed : every (GhostNGram.checkLocal c2842M c2842S 2) c2842tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c2842trl c2842trr (by decide +kernel) c2842trl_closed c2842trr_closed
theorem c2842t_closed : every (GhostNGram.checkLocal c2842M c2842S 2) c2842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c2842tl c2842tr (by decide +kernel) c2842tl_closed c2842tr_closed
noncomputable def c2842 : VerifiedNonhalting4 := ⟨c2842M,
  GhostNGram.check_neverHalts c2842M c2842S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2842t_closed)⟩
noncomputable def c2843M : Machine 4 := unpackMachine4 18956837577
noncomputable def c2843t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f03fc3cec0cfc3303c43cd00c0cf033f0c0e
noncomputable def c2843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2843t⟩
theorem c2843t_closed : every (GhostNGram.checkLocal c2843M c2843S 1) c2843t.values = true := by
  decide +kernel
noncomputable def c2843 : VerifiedNonhalting4 := ⟨c2843M,
  GhostNGram.check_neverHalts c2843M c2843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2843t_closed)⟩
noncomputable def c2844M : Machine 4 := unpackMachine4 24077797217
noncomputable def c2844t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffcfcc0ffccccf0ec0cf0f30f080f10f34cf000c03303fc0c0e
noncomputable def c2844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2844t⟩
theorem c2844t_closed : every (GhostNGram.checkLocal c2844M c2844S 1) c2844t.values = true := by
  decide +kernel
noncomputable def c2844 : VerifiedNonhalting4 := ⟨c2844M,
  GhostNGram.check_neverHalts c2844M c2844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2844t_closed)⟩
noncomputable def c2845M : Machine 4 := unpackMachine4 24078277217
noncomputable def c2845tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e3c383c20308cc23f080f10fc4cf000c00f03fc03cd
noncomputable def c2845tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ff0cff33fc3ff0f3cfcc3333f3b033cccf03f
noncomputable def c2845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2845tl c2845tr
noncomputable def c2845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2845t⟩
theorem c2845tl_closed : every (GhostNGram.checkLocal c2845M c2845S 1) c2845tl.values = true := by
  decide +kernel
theorem c2845tr_closed : every (GhostNGram.checkLocal c2845M c2845S 1) c2845tr.values = true := by
  decide +kernel
theorem c2845t_closed : every (GhostNGram.checkLocal c2845M c2845S 1) c2845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2845tl c2845tr (by decide +kernel) c2845tl_closed c2845tr_closed
noncomputable def c2845 : VerifiedNonhalting4 := ⟨c2845M,
  GhostNGram.check_neverHalts c2845M c2845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2845t_closed)⟩
noncomputable def c2846M : Machine 4 := unpackMachine4 24079877217
noncomputable def c2846tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff20f34cf20fc80f100c0cf00fc03f1
noncomputable def c2846tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc3f33338fcec0cf03f
noncomputable def c2846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2846tl c2846tr
noncomputable def c2846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2846t⟩
theorem c2846tl_closed : every (GhostNGram.checkLocal c2846M c2846S 1) c2846tl.values = true := by
  decide +kernel
theorem c2846tr_closed : every (GhostNGram.checkLocal c2846M c2846S 1) c2846tr.values = true := by
  decide +kernel
theorem c2846t_closed : every (GhostNGram.checkLocal c2846M c2846S 1) c2846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2846tl c2846tr (by decide +kernel) c2846tl_closed c2846tr_closed
noncomputable def c2846 : VerifiedNonhalting4 := ⟨c2846M,
  GhostNGram.check_neverHalts c2846M c2846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2846t_closed)⟩
noncomputable def c2847M : Machine 4 := unpackMachine4 1036853217
noncomputable def c2847t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cf3f33c3b033cccc0f10f34cf000c03303fc0c0e
noncomputable def c2847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2847t⟩
theorem c2847t_closed : every (GhostNGram.checkLocal c2847M c2847S 1) c2847t.values = true := by
  decide +kernel
noncomputable def c2847 : VerifiedNonhalting4 := ⟨c2847M,
  GhostNGram.check_neverHalts c2847M c2847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2847t_closed)⟩
noncomputable def c2848M : Machine 4 := unpackMachine4 1037021237
noncomputable def c2848tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f313fcc7cf31c3cc4cf310fcc4c0ccf033330f0000c030f0c00300f31
noncomputable def c2848tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc038c033ccf08f3c2fcf08c3cdf0f3403cd003c700f1c0f3433c2
noncomputable def c2848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261937) c2848tl c2848tr
noncomputable def c2848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2848t⟩
theorem c2848tl_closed : every (GhostNGram.checkLocal c2848M c2848S 2) c2848tl.values = true := by
  decide +kernel
theorem c2848tr_closed : every (GhostNGram.checkLocal c2848M c2848S 2) c2848tr.values = true := by
  decide +kernel
theorem c2848t_closed : every (GhostNGram.checkLocal c2848M c2848S 2) c2848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261937) c2848tl c2848tr (by decide +kernel) c2848tl_closed c2848tr_closed
noncomputable def c2848 : VerifiedNonhalting4 := ⟨c2848M,
  GhostNGram.check_neverHalts c2848M c2848S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2848t_closed)⟩
noncomputable def c2849M : Machine 4 := unpackMachine4 1037021337
noncomputable def c2849tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc730cc3333cc33c0ff000c0c303cc300c
noncomputable def c2849tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcf033cccf0f33f08c0e03343cd3308f0e
noncomputable def c2849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2849tl c2849tr
noncomputable def c2849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2849t⟩
theorem c2849tl_closed : every (GhostNGram.checkLocal c2849M c2849S 1) c2849tl.values = true := by
  decide +kernel
theorem c2849tr_closed : every (GhostNGram.checkLocal c2849M c2849S 1) c2849tr.values = true := by
  decide +kernel
theorem c2849t_closed : every (GhostNGram.checkLocal c2849M c2849S 1) c2849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2849tl c2849tr (by decide +kernel) c2849tl_closed c2849tr_closed
noncomputable def c2849 : VerifiedNonhalting4 := ⟨c2849M,
  GhostNGram.check_neverHalts c2849M c2849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2849t_closed)⟩
noncomputable def c2850M : Machine 4 := unpackMachine4 1037021477
noncomputable def c2850tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcc43f31cfcc4ff31303f3c0fc000c030f0cc3c00f31
noncomputable def c2850tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc033fcf08300ecc03833c200f34c3cdf0f34f3c2
noncomputable def c2850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2850tl c2850tr
noncomputable def c2850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2850t⟩
theorem c2850tl_closed : every (GhostNGram.checkLocal c2850M c2850S 2) c2850tl.values = true := by
  decide +kernel
theorem c2850tr_closed : every (GhostNGram.checkLocal c2850M c2850S 2) c2850tr.values = true := by
  decide +kernel
theorem c2850t_closed : every (GhostNGram.checkLocal c2850M c2850S 2) c2850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2850tl c2850tr (by decide +kernel) c2850tl_closed c2850tr_closed
noncomputable def c2850 : VerifiedNonhalting4 := ⟨c2850M,
  GhostNGram.check_neverHalts c2850M c2850S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2850t_closed)⟩
noncomputable def c2851M : Machine 4 := unpackMachine4 1037021537
noncomputable def c2851t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ec0cccc203c43cd3f0b0fccff0ff000c0cf0c0f0331
noncomputable def c2851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2851t⟩
theorem c2851t_closed : every (GhostNGram.checkLocal c2851M c2851S 1) c2851t.values = true := by
  decide +kernel
noncomputable def c2851 : VerifiedNonhalting4 := ⟨c2851M,
  GhostNGram.check_neverHalts c2851M c2851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2851t_closed)⟩
noncomputable def c2852M : Machine 4 := unpackMachine4 1037021577
noncomputable def c2852t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303b0330f34cc23f0b3fc0cc703c00c0cf0c3f00f1
noncomputable def c2852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2852t⟩
theorem c2852t_closed : every (GhostNGram.checkLocal c2852M c2852S 1) c2852t.values = true := by
  decide +kernel
noncomputable def c2852 : VerifiedNonhalting4 := ⟨c2852M,
  GhostNGram.check_neverHalts c2852M c2852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2852t_closed)⟩
noncomputable def c2853M : Machine 4 := unpackMachine4 1037181217
noncomputable def c2853tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffcc73f313fcc40f313ccc7f3310fcc433313c0c7f031300c400300c3c330f0f00c73331
noncomputable def c2853tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc033fcf08300e0cf08f0c2fc308f3c2cc008c3cdf0f37c0cdf0034c0cd00f37f002
noncomputable def c2853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2853tl c2853tr
noncomputable def c2853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2853t⟩
theorem c2853tl_closed : every (GhostNGram.checkLocal c2853M c2853S 2) c2853tl.values = true := by
  decide +kernel
theorem c2853tr_closed : every (GhostNGram.checkLocal c2853M c2853S 2) c2853tr.values = true := by
  decide +kernel
theorem c2853t_closed : every (GhostNGram.checkLocal c2853M c2853S 2) c2853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2853tl c2853tr (by decide +kernel) c2853tl_closed c2853tr_closed
noncomputable def c2853 : VerifiedNonhalting4 := ⟨c2853M,
  GhostNGram.check_neverHalts c2853M c2853S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2853t_closed)⟩
noncomputable def c2854M : Machine 4 := unpackMachine4 2317341217
noncomputable def c2854tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf1c03c4ff310fcc73f31ffcc70f3133cc730f0000c030f003cc7cf31
noncomputable def c2854tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300cf000f0c038c0cef033b33c23cf0bc3cdc0f34c3cd0cf0bf3c2
noncomputable def c2854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c2854tl c2854tr
noncomputable def c2854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2854t⟩
theorem c2854tl_closed : every (GhostNGram.checkLocal c2854M c2854S 2) c2854tl.values = true := by
  decide +kernel
theorem c2854tr_closed : every (GhostNGram.checkLocal c2854M c2854S 2) c2854tr.values = true := by
  decide +kernel
theorem c2854t_closed : every (GhostNGram.checkLocal c2854M c2854S 2) c2854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c2854tl c2854tr (by decide +kernel) c2854tl_closed c2854tr_closed
noncomputable def c2854 : VerifiedNonhalting4 := ⟨c2854M,
  GhostNGram.check_neverHalts c2854M c2854S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2854t_closed)⟩
noncomputable def c2855M : Machine 4 := unpackMachine4 12557341217
noncomputable def c2855t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc003c300e30338c033003c403cd000c030f003cc433c2
noncomputable def c2855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2855t⟩
theorem c2855t_closed : every (GhostNGram.checkLocal c2855M c2855S 2) c2855t.values = true := by
  decide +kernel
noncomputable def c2855 : VerifiedNonhalting4 := ⟨c2855M,
  GhostNGram.check_neverHalts c2855M c2855S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2855t_closed)⟩
noncomputable def c2856M : Machine 4 := unpackMachine4 15117341217
noncomputable def c2856tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcccc4f331f0cc7033130cc43331cc3c3c0f00c3c33030000c03030303c00331
noncomputable def c2856tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333f13cfc700f1ffcc400f10cfc43f31cfcc4cf3103cc70f31f3cc4ff31
noncomputable def c2856tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258865) c2856tll c2856tlr
noncomputable def c2856trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0c20cf0b30c2f0f3430c23c30803cdc0f34c0cd0033700cdf0334c3cd
noncomputable def c2856trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3003ff00ff00333c33bf0ce300cc300e30338c00e3cf0bf3c2f003bc0ce
noncomputable def c2856tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209858) c2856trl c2856trr
noncomputable def c2856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c2856tl c2856tr
noncomputable def c2856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2856t⟩
theorem c2856tll_closed : every (GhostNGram.checkLocal c2856M c2856S 2) c2856tll.values = true := by
  decide +kernel
theorem c2856tlr_closed : every (GhostNGram.checkLocal c2856M c2856S 2) c2856tlr.values = true := by
  decide +kernel
theorem c2856tl_closed : every (GhostNGram.checkLocal c2856M c2856S 2) c2856tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258865) c2856tll c2856tlr (by decide +kernel) c2856tll_closed c2856tlr_closed
theorem c2856trl_closed : every (GhostNGram.checkLocal c2856M c2856S 2) c2856trl.values = true := by
  decide +kernel
theorem c2856trr_closed : every (GhostNGram.checkLocal c2856M c2856S 2) c2856trr.values = true := by
  decide +kernel
theorem c2856tr_closed : every (GhostNGram.checkLocal c2856M c2856S 2) c2856tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209858) c2856trl c2856trr (by decide +kernel) c2856trl_closed c2856trr_closed
theorem c2856t_closed : every (GhostNGram.checkLocal c2856M c2856S 2) c2856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c2856tl c2856tr (by decide +kernel) c2856tl_closed c2856tr_closed
noncomputable def c2856 : VerifiedNonhalting4 := ⟨c2856M,
  GhostNGram.check_neverHalts c2856M c2856S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2856t_closed)⟩
noncomputable def c2857M : Machine 4 := unpackMachine4 25357341217
noncomputable def c2857tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fc20c03803cd03f3433c20ffc00f31000c030f00cfc000f1
noncomputable def c2857tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fff003fc03ff03ff303ccc3f330f38cfce300cccff3
noncomputable def c2857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c2857tl c2857tr
noncomputable def c2857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2857t⟩
theorem c2857tl_closed : every (GhostNGram.checkLocal c2857M c2857S 2) c2857tl.values = true := by
  decide +kernel
theorem c2857tr_closed : every (GhostNGram.checkLocal c2857M c2857S 2) c2857tr.values = true := by
  decide +kernel
theorem c2857t_closed : every (GhostNGram.checkLocal c2857M c2857S 2) c2857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c2857tl c2857tr (by decide +kernel) c2857tl_closed c2857tr_closed
noncomputable def c2857 : VerifiedNonhalting4 := ⟨c2857M,
  GhostNGram.check_neverHalts c2857M c2857S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2857t_closed)⟩
noncomputable def c2858M : Machine 4 := unpackMachine4 1037821277
noncomputable def c2858tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc20cc40f10f34ff000c033033c030c
noncomputable def c2858tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf333c3ccf0e0f08fc2303b033
noncomputable def c2858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2858tl c2858tr
noncomputable def c2858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2858t⟩
theorem c2858tl_closed : every (GhostNGram.checkLocal c2858M c2858S 1) c2858tl.values = true := by
  decide +kernel
theorem c2858tr_closed : every (GhostNGram.checkLocal c2858M c2858S 1) c2858tr.values = true := by
  decide +kernel
theorem c2858t_closed : every (GhostNGram.checkLocal c2858M c2858S 1) c2858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2858tl c2858tr (by decide +kernel) c2858tl_closed c2858tr_closed
noncomputable def c2858 : VerifiedNonhalting4 := ⟨c2858M,
  GhostNGram.check_neverHalts c2858M c2858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2858t_closed)⟩
noncomputable def c2859M : Machine 4 := unpackMachine4 1037821337
noncomputable def c2859t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cccf0f33c38fc2303b0330f3433103c4ff000c0cf00c30cc2
noncomputable def c2859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2859t⟩
theorem c2859t_closed : every (GhostNGram.checkLocal c2859M c2859S 1) c2859t.values = true := by
  decide +kernel
noncomputable def c2859 : VerifiedNonhalting4 := ⟨c2859M,
  GhostNGram.check_neverHalts c2859M c2859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2859t_closed)⟩
noncomputable def c2860M : Machine 4 := unpackMachine4 1037821357
noncomputable def c2860tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd00c433103c400c00c0cf03fc030c
noncomputable def c2860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3c0cf333c3ccc0e3c08cc23f08f0e
noncomputable def c2860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c2860tl c2860tr
noncomputable def c2860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2860t⟩
theorem c2860tl_closed : every (GhostNGram.checkLocal c2860M c2860S 1) c2860tl.values = true := by
  decide +kernel
theorem c2860tr_closed : every (GhostNGram.checkLocal c2860M c2860S 1) c2860tr.values = true := by
  decide +kernel
theorem c2860t_closed : every (GhostNGram.checkLocal c2860M c2860S 1) c2860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c2860tl c2860tr (by decide +kernel) c2860tl_closed c2860tr_closed
noncomputable def c2860 : VerifiedNonhalting4 := ⟨c2860M,
  GhostNGram.check_neverHalts c2860M c2860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2860t_closed)⟩
noncomputable def c2861M : Machine 4 := unpackMachine4 1037821377
noncomputable def c2861t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf333c3ccf0e3f08c0ec0cc00203c43cd0c3003033c0ff00cc4cc2
noncomputable def c2861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2861t⟩
theorem c2861t_closed : every (GhostNGram.checkLocal c2861M c2861S 1) c2861t.values = true := by
  decide +kernel
noncomputable def c2861 : VerifiedNonhalting4 := ⟨c2861M,
  GhostNGram.check_neverHalts c2861M c2861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2861t_closed)⟩
noncomputable def c2862M : Machine 4 := unpackMachine4 1037821437
noncomputable def c2862t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec0cc3cd3308fc20cf033100c0cf03fc00f1
noncomputable def c2862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2862t⟩
theorem c2862t_closed : every (GhostNGram.checkLocal c2862M c2862S 1) c2862t.values = true := by
  decide +kernel
noncomputable def c2862 : VerifiedNonhalting4 := ⟨c2862M,
  GhostNGram.check_neverHalts c2862M c2862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2862t_closed)⟩
noncomputable def c2863M : Machine 4 := unpackMachine4 1037821477
noncomputable def c2863t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cccc23f08c0e0cc40f100c0cf00cf03cd
noncomputable def c2863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2863t⟩
theorem c2863t_closed : every (GhostNGram.checkLocal c2863M c2863S 1) c2863t.values = true := by
  decide +kernel
noncomputable def c2863 : VerifiedNonhalting4 := ⟨c2863M,
  GhostNGram.check_neverHalts c2863M c2863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2863t_closed)⟩
noncomputable def c2864M : Machine 4 := unpackMachine4 1037821557
noncomputable def c2864t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cccf0f33c38fc2303b0330f3433103c4ff000c0cf00cf0cc2
noncomputable def c2864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2864t⟩
theorem c2864t_closed : every (GhostNGram.checkLocal c2864M c2864S 1) c2864t.values = true := by
  decide +kernel
noncomputable def c2864 : VerifiedNonhalting4 := ⟨c2864M,
  GhostNGram.check_neverHalts c2864M c2864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2864t_closed)⟩
noncomputable def c2865M : Machine 4 := unpackMachine4 1037821577
noncomputable def c2865tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3433103c4ff000c033033c033c
noncomputable def c2865tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf333c3ccf0e3308fc2303b033
noncomputable def c2865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c2865tl c2865tr
noncomputable def c2865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2865t⟩
theorem c2865tl_closed : every (GhostNGram.checkLocal c2865M c2865S 1) c2865tl.values = true := by
  decide +kernel
theorem c2865tr_closed : every (GhostNGram.checkLocal c2865M c2865S 1) c2865tr.values = true := by
  decide +kernel
theorem c2865t_closed : every (GhostNGram.checkLocal c2865M c2865S 1) c2865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c2865tl c2865tr (by decide +kernel) c2865tl_closed c2865tr_closed
noncomputable def c2865 : VerifiedNonhalting4 := ⟨c2865M,
  GhostNGram.check_neverHalts c2865M c2865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2865t_closed)⟩
noncomputable def c2866M : Machine 4 := unpackMachine4 1037981217
noncomputable def c2866tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd03c400d0c3403100c0cf03fc0331
noncomputable def c2866tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3c0cf333c3ccc0e3c08cc23f08f0e
noncomputable def c2866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c2866tl c2866tr
noncomputable def c2866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2866t⟩
theorem c2866tl_closed : every (GhostNGram.checkLocal c2866M c2866S 1) c2866tl.values = true := by
  decide +kernel
theorem c2866tr_closed : every (GhostNGram.checkLocal c2866M c2866S 1) c2866tr.values = true := by
  decide +kernel
theorem c2866t_closed : every (GhostNGram.checkLocal c2866M c2866S 1) c2866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c2866tl c2866tr (by decide +kernel) c2866tl_closed c2866tr_closed
noncomputable def c2866 : VerifiedNonhalting4 := ⟨c2866M,
  GhostNGram.check_neverHalts c2866M c2866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2866t_closed)⟩
noncomputable def c2867M : Machine 4 := unpackMachine4 4878301217
noncomputable def c2867tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0803f100f3700020f3c00f31000c030f0033c000f1
noncomputable def c2867tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c3ccf333003c0f0f0f338c0330cf08300e0c3380f33
noncomputable def c2867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197570) c2867tl c2867tr
noncomputable def c2867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c2867t⟩
theorem c2867tl_closed : every (GhostNGram.checkLocal c2867M c2867S 2) c2867tl.values = true := by
  decide +kernel
theorem c2867tr_closed : every (GhostNGram.checkLocal c2867M c2867S 2) c2867tr.values = true := by
  decide +kernel
theorem c2867t_closed : every (GhostNGram.checkLocal c2867M c2867S 2) c2867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197570) c2867tl c2867tr (by decide +kernel) c2867tl_closed c2867tr_closed
noncomputable def c2867 : VerifiedNonhalting4 := ⟨c2867M,
  GhostNGram.check_neverHalts c2867M c2867S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2867t_closed)⟩
noncomputable def c2868M : Machine 4 := unpackMachine4 8718301217
noncomputable def c2868t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30fc3cf3f3c0ccc0e3c3b33333080f10f34ff000c0cf00cc4fc2
noncomputable def c2868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2868t⟩
theorem c2868t_closed : every (GhostNGram.checkLocal c2868M c2868S 1) c2868t.values = true := by
  decide +kernel
noncomputable def c2868 : VerifiedNonhalting4 := ⟨c2868M,
  GhostNGram.check_neverHalts c2868M c2868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2868t_closed)⟩
noncomputable def c2869M : Machine 4 := unpackMachine4 11278301217
noncomputable def c2869tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f08c0e3c080023008cc20fc433103c4cf000c00f03fc03cd
noncomputable def c2869tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3c30f003f00fcc3f333c3cc0333338fcec0cf3f3
noncomputable def c2869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c2869tl c2869tr
noncomputable def c2869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2869t⟩
theorem c2869tl_closed : every (GhostNGram.checkLocal c2869M c2869S 1) c2869tl.values = true := by
  decide +kernel
theorem c2869tr_closed : every (GhostNGram.checkLocal c2869M c2869S 1) c2869tr.values = true := by
  decide +kernel
theorem c2869t_closed : every (GhostNGram.checkLocal c2869M c2869S 1) c2869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c2869tl c2869tr (by decide +kernel) c2869tl_closed c2869tr_closed
noncomputable def c2869 : VerifiedNonhalting4 := ⟨c2869M,
  GhostNGram.check_neverHalts c2869M c2869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2869t_closed)⟩
noncomputable def c2870M : Machine 4 := unpackMachine4 15118301217
noncomputable def c2870t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30330cfccc23f08c0e0cc40f100c0cf03fc03cd
noncomputable def c2870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2870t⟩
theorem c2870t_closed : every (GhostNGram.checkLocal c2870M c2870S 1) c2870t.values = true := by
  decide +kernel
noncomputable def c2870 : VerifiedNonhalting4 := ⟨c2870M,
  GhostNGram.check_neverHalts c2870M c2870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2870t_closed)⟩
noncomputable def c2871M : Machine 4 := unpackMachine4 21518301217
noncomputable def c2871tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc230383f10f34cc23fc033100c00f033c00f1
noncomputable def c2871tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcfff03f0cff33fcccf0f33338fcec0cf3f3
noncomputable def c2871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c2871tl c2871tr
noncomputable def c2871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2871t⟩
theorem c2871tl_closed : every (GhostNGram.checkLocal c2871M c2871S 1) c2871tl.values = true := by
  decide +kernel
theorem c2871tr_closed : every (GhostNGram.checkLocal c2871M c2871S 1) c2871tr.values = true := by
  decide +kernel
theorem c2871t_closed : every (GhostNGram.checkLocal c2871M c2871S 1) c2871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c2871tl c2871tr (by decide +kernel) c2871tl_closed c2871tr_closed
noncomputable def c2871 : VerifiedNonhalting4 := ⟨c2871M,
  GhostNGram.check_neverHalts c2871M c2871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2871t_closed)⟩
noncomputable def c2872M : Machine 4 := unpackMachine4 24078301217
noncomputable def c2872tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f08c0e0f340c2330833103c4cf000c00f03fc03f1
noncomputable def c2872tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ffc0fc33fccff333c3cf0333338fce0ccf3f3
noncomputable def c2872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c2872tl c2872tr
noncomputable def c2872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2872t⟩
theorem c2872tl_closed : every (GhostNGram.checkLocal c2872M c2872S 1) c2872tl.values = true := by
  decide +kernel
theorem c2872tr_closed : every (GhostNGram.checkLocal c2872M c2872S 1) c2872tr.values = true := by
  decide +kernel
theorem c2872t_closed : every (GhostNGram.checkLocal c2872M c2872S 1) c2872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c2872tl c2872tr (by decide +kernel) c2872tl_closed c2872tr_closed
noncomputable def c2872 : VerifiedNonhalting4 := ⟨c2872M,
  GhostNGram.check_neverHalts c2872M c2872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2872t_closed)⟩
noncomputable def c2873M : Machine 4 := unpackMachine4 1038621237
noncomputable def c2873tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff313c333f0cc03cc730f0000c300300c3c3c00c
noncomputable def c2873tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc033fcfc8300ecc03bc3cd003c7c0f100f3433f2
noncomputable def c2873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261937) c2873tl c2873tr
noncomputable def c2873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c2873t⟩
theorem c2873tl_closed : every (GhostNGram.checkLocal c2873M c2873S 2) c2873tl.values = true := by
  decide +kernel
theorem c2873tr_closed : every (GhostNGram.checkLocal c2873M c2873S 2) c2873tr.values = true := by
  decide +kernel
theorem c2873t_closed : every (GhostNGram.checkLocal c2873M c2873S 2) c2873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261937) c2873tl c2873tr (by decide +kernel) c2873tl_closed c2873tr_closed
noncomputable def c2873 : VerifiedNonhalting4 := ⟨c2873M,
  GhostNGram.check_neverHalts c2873M c2873S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2873t_closed)⟩
noncomputable def c2874M : Machine 4 := unpackMachine4 1038621257
noncomputable def c2874tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x463471500014751c540003a3471500011a38a0400000032810000ea38a040001eee281016718c6340059d1d18d00166e8c63400028007ba8000000006026d9800018001663a3a340059800745c
noncomputable def c2874tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x550000383000a03de6e8b3680009e2000ae8d26e8002800050e000b47526e8002c6349ba000ae8c69340028e8ea4d000b474693405980747352cd0000307405980186a12cda000e934002c631a4d
noncomputable def c2874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1013525) c2874tl c2874tr
noncomputable def c2874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x1ef18d1d1a51d400e918c5d18d1d11d1c001c0018000), (unpackWindows 4 3 5 0x16659b40028000), c2874t⟩
theorem c2874tl_closed : every (GhostNGram.checkLocal c2874M c2874S 2) c2874tl.values = true := by
  decide +kernel
theorem c2874tr_closed : every (GhostNGram.checkLocal c2874M c2874S 2) c2874tr.values = true := by
  decide +kernel
theorem c2874t_closed : every (GhostNGram.checkLocal c2874M c2874S 2) c2874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1013525) c2874tl c2874tr (by decide +kernel) c2874tl_closed c2874tr_closed
noncomputable def c2874 : VerifiedNonhalting4 := ⟨c2874M,
  GhostNGram.check_neverHalts c2874M c2874S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2874t_closed)⟩
noncomputable def c2875M : Machine 4 := unpackMachine4 1038621337
noncomputable def c2875tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff30f0cfc33ccc0030c0c00c0cf03fc3c0c
noncomputable def c2875tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcf033cccf0f33fc8c0e03c43cd33c8f0e
noncomputable def c2875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2875tl c2875tr
noncomputable def c2875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2875t⟩
theorem c2875tl_closed : every (GhostNGram.checkLocal c2875M c2875S 1) c2875tl.values = true := by
  decide +kernel
theorem c2875tr_closed : every (GhostNGram.checkLocal c2875M c2875S 1) c2875tr.values = true := by
  decide +kernel
theorem c2875t_closed : every (GhostNGram.checkLocal c2875M c2875S 1) c2875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2875tl c2875tr (by decide +kernel) c2875tl_closed c2875tr_closed
noncomputable def c2875 : VerifiedNonhalting4 := ⟨c2875M,
  GhostNGram.check_neverHalts c2875M c2875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2875t_closed)⟩
noncomputable def c2876M : Machine 4 := unpackMachine4 1038621357
noncomputable def c2876tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xd0cc40f1ff33f0cf330031ffc3cf03fc3f3000c3c3033c3c0c
noncomputable def c2876tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cccf0f33c38ff2303b0333cc8fcd30c8ccd0c34f0d0f34cf2
noncomputable def c2876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2876tl c2876tr
noncomputable def c2876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2876t⟩
theorem c2876tl_closed : every (GhostNGram.checkLocal c2876M c2876S 1) c2876tl.values = true := by
  decide +kernel
theorem c2876tr_closed : every (GhostNGram.checkLocal c2876M c2876S 1) c2876tr.values = true := by
  decide +kernel
theorem c2876t_closed : every (GhostNGram.checkLocal c2876M c2876S 1) c2876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2876tl c2876tr (by decide +kernel) c2876tl_closed c2876tr_closed
noncomputable def c2876 : VerifiedNonhalting4 := ⟨c2876M,
  GhostNGram.check_neverHalts c2876M c2876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2876t_closed)⟩
noncomputable def c2877M : Machine 4 := unpackMachine4 1038621377
noncomputable def c2877t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf033c3ccc0e33c8ff23c380f1ff30331f03003033c0ff0f3303cd
noncomputable def c2877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2877t⟩
theorem c2877t_closed : every (GhostNGram.checkLocal c2877M c2877S 1) c2877t.values = true := by
  decide +kernel
noncomputable def c2877 : VerifiedNonhalting4 := ⟨c2877M,
  GhostNGram.check_neverHalts c2877M c2877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2877t_closed)⟩
noncomputable def c2878M : Machine 4 := unpackMachine4 1038621437
noncomputable def c2878tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f0ff0ffc0cf000c3c30fcc3cf0
noncomputable def c2878tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03400d3034331f3f3ffc00c40f1
noncomputable def c2878tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c2878tll c2878tlr
noncomputable def c2878trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8fcdff37ccd3c37f0d33343cd
noncomputable def c2878trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf333c3ccf0e33c8ff2303b033
noncomputable def c2878tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2878trl c2878trr
noncomputable def c2878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c2878tl c2878tr
noncomputable def c2878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2878t⟩
theorem c2878tll_closed : every (GhostNGram.checkLocal c2878M c2878S 1) c2878tll.values = true := by
  decide +kernel
theorem c2878tlr_closed : every (GhostNGram.checkLocal c2878M c2878S 1) c2878tlr.values = true := by
  decide +kernel
theorem c2878tl_closed : every (GhostNGram.checkLocal c2878M c2878S 1) c2878tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c2878tll c2878tlr (by decide +kernel) c2878tll_closed c2878tlr_closed
theorem c2878trl_closed : every (GhostNGram.checkLocal c2878M c2878S 1) c2878trl.values = true := by
  decide +kernel
theorem c2878trr_closed : every (GhostNGram.checkLocal c2878M c2878S 1) c2878trr.values = true := by
  decide +kernel
theorem c2878tr_closed : every (GhostNGram.checkLocal c2878M c2878S 1) c2878tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2878trl c2878trr (by decide +kernel) c2878trl_closed c2878trr_closed
theorem c2878t_closed : every (GhostNGram.checkLocal c2878M c2878S 1) c2878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c2878tl c2878tr (by decide +kernel) c2878tl_closed c2878tr_closed
noncomputable def c2878 : VerifiedNonhalting4 := ⟨c2878M,
  GhostNGram.check_neverHalts c2878M c2878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2878t_closed)⟩
noncomputable def c2879M : Machine 4 := unpackMachine4 1038621457
noncomputable def c2879tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fc3f3f0f3f00f3c0fcf03ffc0ff300c3c0fc30000c0f0303ccc0f0f0
noncomputable def c2879tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f037fc0d3c037f00d0f03400f1000340c313fff0003103cc4300d
noncomputable def c2879tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62460) c2879tll c2879tlr
noncomputable def c2879trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3cd0ff3403cd0f337fccd0cf37ff0d0c3340f0d3cc37f30d3fc37f0cd
noncomputable def c2879trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ccccf330f038c033330cc33f20ffc833320c0c83c320fcc8300e
noncomputable def c2879tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262093) c2879trl c2879trr
noncomputable def c2879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c2879tl c2879tr
noncomputable def c2879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2879t⟩
theorem c2879tll_closed : every (GhostNGram.checkLocal c2879M c2879S 2) c2879tll.values = true := by
  decide +kernel
theorem c2879tlr_closed : every (GhostNGram.checkLocal c2879M c2879S 2) c2879tlr.values = true := by
  decide +kernel
theorem c2879tl_closed : every (GhostNGram.checkLocal c2879M c2879S 2) c2879tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62460) c2879tll c2879tlr (by decide +kernel) c2879tll_closed c2879tlr_closed
theorem c2879trl_closed : every (GhostNGram.checkLocal c2879M c2879S 2) c2879trl.values = true := by
  decide +kernel
theorem c2879trr_closed : every (GhostNGram.checkLocal c2879M c2879S 2) c2879trr.values = true := by
  decide +kernel
theorem c2879tr_closed : every (GhostNGram.checkLocal c2879M c2879S 2) c2879tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262093) c2879trl c2879trr (by decide +kernel) c2879trl_closed c2879trr_closed
theorem c2879t_closed : every (GhostNGram.checkLocal c2879M c2879S 2) c2879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c2879tl c2879tr (by decide +kernel) c2879tl_closed c2879tr_closed
noncomputable def c2879 : VerifiedNonhalting4 := ⟨c2879M,
  GhostNGram.check_neverHalts c2879M c2879S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2879t_closed)⟩
noncomputable def c2880M : Machine 4 := unpackMachine4 1038621477
noncomputable def c2880tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x17651c54000323471500011a38a0400000032810000ca38a040001eee2810166001d370059b2318d0016718c63400599eec8d0000000006000028007ba801677646340b348007be0
noncomputable def c2880tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1540000e0e69c0000383000b18d26e8002dd949ba000ac8d26e800280f79ba000a0001438002b231a4d000b18c69340029eeca4d000003ddc5405980f7625000b7646934b348000c1e
noncomputable def c2880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73615125) c2880tl c2880tr
noncomputable def c2880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x7bc63464697652318b231bb227bb00038000), (unpackWindows 4 3 5 0x16659a40028000), c2880t⟩
theorem c2880tl_closed : every (GhostNGram.checkLocal c2880M c2880S 2) c2880tl.values = true := by
  decide +kernel
theorem c2880tr_closed : every (GhostNGram.checkLocal c2880M c2880S 2) c2880tr.values = true := by
  decide +kernel
theorem c2880t_closed : every (GhostNGram.checkLocal c2880M c2880S 2) c2880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73615125) c2880tl c2880tr (by decide +kernel) c2880tl_closed c2880tr_closed
noncomputable def c2880 : VerifiedNonhalting4 := ⟨c2880M,
  GhostNGram.check_neverHalts c2880M c2880S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2880t_closed)⟩
noncomputable def c2881M : Machine 4 := unpackMachine4 1038621557
noncomputable def c2881tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc40f1fff3f3cf3f0031ffc3cf03fc3f3000c3c3033c3c3c
noncomputable def c2881tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f3cfcf0333038f0eccccf3233c8fcd33343cd30c8ff2
noncomputable def c2881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c2881tl c2881tr
noncomputable def c2881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2881t⟩
theorem c2881tl_closed : every (GhostNGram.checkLocal c2881M c2881S 1) c2881tl.values = true := by
  decide +kernel
theorem c2881tr_closed : every (GhostNGram.checkLocal c2881M c2881S 1) c2881tr.values = true := by
  decide +kernel
theorem c2881t_closed : every (GhostNGram.checkLocal c2881M c2881S 1) c2881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c2881tl c2881tr (by decide +kernel) c2881tl_closed c2881tr_closed
noncomputable def c2881 : VerifiedNonhalting4 := ⟨c2881M,
  GhostNGram.check_neverHalts c2881M c2881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2881t_closed)⟩
noncomputable def c2882M : Machine 4 := unpackMachine4 1038781217
noncomputable def c2882tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x255471500014751c540002a8e2810000ea38a0400026ee281994e0000a067198000281000000006000028009bb0394e0000a040000003281
noncomputable def c2882tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2e28ea4d2ce38a3a934002ba8ea4d2ce2ea3a936338ba8ea4d01660c51d1671983147459c660003094059d1d47459c674751d14002812aa4d
noncomputable def c2882tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1275669) c2882tll c2882tlr
noncomputable def c2882trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa7280003828cca0000e0a719e28e8d19c660062344059800955d0166ea3a346719ba8e8d12ce200629363388018a4d016604aa344059e28e8d1
noncomputable def c2882trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x158000120e33883149ba000a04de6ea33880009e22ce347526ea338d1d49ba2ce200266a8002a5549ba000b47526e8b3883149ba
noncomputable def c2882tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090190) c2882trl c2882trr
noncomputable def c2882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2420451633741) c2882tl c2882tr
noncomputable def c2882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xc0137062947512aa628e751c04a80048000), (unpackWindows 10 3 5 0x271980b38ce259c66539ca78cca53940028000), c2882t⟩
theorem c2882tll_closed : every (GhostNGram.checkLocal c2882M c2882S 2) c2882tll.values = true := by
  decide +kernel
theorem c2882tlr_closed : every (GhostNGram.checkLocal c2882M c2882S 2) c2882tlr.values = true := by
  decide +kernel
theorem c2882tl_closed : every (GhostNGram.checkLocal c2882M c2882S 2) c2882tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1275669) c2882tll c2882tlr (by decide +kernel) c2882tll_closed c2882tlr_closed
theorem c2882trl_closed : every (GhostNGram.checkLocal c2882M c2882S 2) c2882trl.values = true := by
  decide +kernel
theorem c2882trr_closed : every (GhostNGram.checkLocal c2882M c2882S 2) c2882trr.values = true := by
  decide +kernel
theorem c2882tr_closed : every (GhostNGram.checkLocal c2882M c2882S 2) c2882tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090190) c2882trl c2882trr (by decide +kernel) c2882trl_closed c2882trr_closed
theorem c2882t_closed : every (GhostNGram.checkLocal c2882M c2882S 2) c2882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2420451633741) c2882tl c2882tr (by decide +kernel) c2882tl_closed c2882tr_closed
noncomputable def c2882 : VerifiedNonhalting4 := ⟨c2882M,
  GhostNGram.check_neverHalts c2882M c2882S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2882t_closed)⟩
noncomputable def c2883M : Machine 4 := unpackMachine4 2318941217
noncomputable def c2883tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0f13fcc7ff31003c730f0000c300300c3c00f31
noncomputable def c2883tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c00f3c33bf0ce300cc300ef0f3433f2fcfcb300e
noncomputable def c2883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c2883tl c2883tr
noncomputable def c2883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c2883t⟩
theorem c2883tl_closed : every (GhostNGram.checkLocal c2883M c2883S 2) c2883tl.values = true := by
  decide +kernel
theorem c2883tr_closed : every (GhostNGram.checkLocal c2883M c2883S 2) c2883tr.values = true := by
  decide +kernel
theorem c2883t_closed : every (GhostNGram.checkLocal c2883M c2883S 2) c2883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c2883tl c2883tr (by decide +kernel) c2883tl_closed c2883tr_closed
noncomputable def c2883 : VerifiedNonhalting4 := ⟨c2883M,
  GhostNGram.check_neverHalts c2883M c2883S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2883t_closed)⟩
noncomputable def c2884M : Machine 4 := unpackMachine4 15118941217
noncomputable def c2884tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xb1729cd4ad680769a16b5a01da68400000f15150000a73945400039ce515015a01da6840001e2a2810000a728a0400039ca2816cda001e28000000001806a2a000060000280078a00000000ca04000394e515
noncomputable def c2884tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x6b6603c5cd5ad6b9ce7352b6603c5cd4056b9ce7356b5aa739cd4002b9ce7352b5ae739cd4056a9ce7356b5ae539cd4002a9ce735015ae539cd4ad6c5ca7356b5b1729cd4002b94e7352b5ae539cd4ad6a9ce735
noncomputable def c2884tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23292847925) c2884tll c2884tlr
noncomputable def c2884trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x15ae539ae8ad6c5ca6ba6b5b1729ae800280f16aa2b5a78b9aa9ad69e2e6aa015b1729ae8002a9ce6aa6cda0001038002b94e6aa6b50000ed54ad69e2e54d6b5a78b9534ad40003b55000a0001038002b9ce6aa
noncomputable def c2884trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x6b500002a7e6d400003832b500002a7dad980036da6b5a001d118ad980036da01500000e0dad680f16ba2b5ae739ae9ad6b9ce6ba6b5aa739ae9ad6b94e6ba015aa739ae8ad6a9ce6ba015ae739ae80568007446
noncomputable def c2884tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 744834262714) c2884trl c2884trr
noncomputable def c2884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23251313997) c2884tl c2884tr
noncomputable def c2884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0xf13c5ce7394e7394e8b94001c0018000), (unpackWindows 10 3 5 0x1ad995b36cdad6b4ad680ad6b5056a00028000), c2884t⟩
theorem c2884tll_closed : every (GhostNGram.checkLocal c2884M c2884S 2) c2884tll.values = true := by
  decide +kernel
theorem c2884tlr_closed : every (GhostNGram.checkLocal c2884M c2884S 2) c2884tlr.values = true := by
  decide +kernel
theorem c2884tl_closed : every (GhostNGram.checkLocal c2884M c2884S 2) c2884tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23292847925) c2884tll c2884tlr (by decide +kernel) c2884tll_closed c2884tlr_closed
theorem c2884trl_closed : every (GhostNGram.checkLocal c2884M c2884S 2) c2884trl.values = true := by
  decide +kernel
theorem c2884trr_closed : every (GhostNGram.checkLocal c2884M c2884S 2) c2884trr.values = true := by
  decide +kernel
theorem c2884tr_closed : every (GhostNGram.checkLocal c2884M c2884S 2) c2884tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 744834262714) c2884trl c2884trr (by decide +kernel) c2884trl_closed c2884trr_closed
theorem c2884t_closed : every (GhostNGram.checkLocal c2884M c2884S 2) c2884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23251313997) c2884tl c2884tr (by decide +kernel) c2884tl_closed c2884tr_closed
noncomputable def c2884 : VerifiedNonhalting4 := ⟨c2884M,
  GhostNGram.check_neverHalts c2884M c2884S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2884t_closed)⟩
noncomputable def c2885M : Machine 4 := unpackMachine4 6159101217
noncomputable def c2885t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0cf300cfc00ffc33833f20c03b0033fcfc400f13cfc430f0000c3c0f003cc403cd
noncomputable def c2885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c2885t⟩
theorem c2885t_closed : every (GhostNGram.checkLocal c2885M c2885S 2) c2885t.values = true := by
  decide +kernel
noncomputable def c2885 : VerifiedNonhalting4 := ⟨c2885M,
  GhostNGram.check_neverHalts c2885M c2885S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2885t_closed)⟩
noncomputable def c2886M : Machine 4 := unpackMachine4 11279101217
noncomputable def c2886t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fc0ff33f0f33c3b033cfccff20f34cf20cc403033c0ff003c4c0e
noncomputable def c2886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2886t⟩
theorem c2886t_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886t.values = true := by
  decide +kernel
noncomputable def c2886 : VerifiedNonhalting4 := ⟨c2886M,
  GhostNGram.check_neverHalts c2886M c2886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2886t_closed)⟩
noncomputable def c2887M : Machine 4 := unpackMachine4 24079101217
noncomputable def c2887tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3038cf23fc80f100c0cf00cc43cd
noncomputable def c2887tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcffcfffc3f3f3b033c0ff0ff
noncomputable def c2887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2887tl c2887tr
noncomputable def c2887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2887t⟩
theorem c2887tl_closed : every (GhostNGram.checkLocal c2887M c2887S 1) c2887tl.values = true := by
  decide +kernel
theorem c2887tr_closed : every (GhostNGram.checkLocal c2887M c2887S 1) c2887tr.values = true := by
  decide +kernel
theorem c2887t_closed : every (GhostNGram.checkLocal c2887M c2887S 1) c2887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2887tl c2887tr (by decide +kernel) c2887tl_closed c2887tr_closed
noncomputable def c2887 : VerifiedNonhalting4 := ⟨c2887M,
  GhostNGram.check_neverHalts c2887M c2887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2887t_closed)⟩
noncomputable def c2888M : Machine 4 := unpackMachine4 1039421237
noncomputable def c2888t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303b0330f34cf23fc83cc0cc400c00c0cf003300f1
noncomputable def c2888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2888t⟩
theorem c2888t_closed : every (GhostNGram.checkLocal c2888M c2888S 1) c2888t.values = true := by
  decide +kernel
noncomputable def c2888 : VerifiedNonhalting4 := ⟨c2888M,
  GhostNGram.check_neverHalts c2888M c2888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2888t_closed)⟩
noncomputable def c2889M : Machine 4 := unpackMachine4 1039421257
noncomputable def c2889t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec0cc3cd33c8ff20cc40f100c0cf00f300cd
noncomputable def c2889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2889t⟩
theorem c2889t_closed : every (GhostNGram.checkLocal c2889M c2889S 1) c2889t.values = true := by
  decide +kernel
noncomputable def c2889 : VerifiedNonhalting4 := ⟨c2889M,
  GhostNGram.check_neverHalts c2889M c2889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2889t_closed)⟩
noncomputable def c2890M : Machine 4 := unpackMachine4 1039421337
noncomputable def c2890t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf333c3ccf0e3fc8c0ec0cc3cd0cc40f13fc00300cc0cf00f30cf2
noncomputable def c2890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2890t⟩
theorem c2890t_closed : every (GhostNGram.checkLocal c2890M c2890S 1) c2890t.values = true := by
  decide +kernel
noncomputable def c2890 : VerifiedNonhalting4 := ⟨c2890M,
  GhostNGram.check_neverHalts c2890M c2890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2890t_closed)⟩
noncomputable def c2891M : Machine 4 := unpackMachine4 1039421357
noncomputable def c2891t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cccf23fc8c0e0cc40f100c0cf00f303cd
noncomputable def c2891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2891t⟩
theorem c2891t_closed : every (GhostNGram.checkLocal c2891M c2891S 1) c2891t.values = true := by
  decide +kernel
noncomputable def c2891 : VerifiedNonhalting4 := ⟨c2891M,
  GhostNGram.check_neverHalts c2891M c2891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2891t_closed)⟩
noncomputable def c2892M : Machine 4 := unpackMachine4 1039421437
noncomputable def c2892tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf3ff030f3c3c33c3cf000c3c30fcc0ff0
noncomputable def c2892tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1fff00310cc43fc03f0cfcf3f0ffc
noncomputable def c2892tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c2892tll c2892tlr
noncomputable def c2892trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff37ccd0f34fcd3c37f0d3037c0d0c34ccd
noncomputable def c2892trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3c0cf333c3ccc0e3cc8cf23fc8f0e
noncomputable def c2892tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2892trl c2892trr
noncomputable def c2892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c2892tl c2892tr
noncomputable def c2892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2892t⟩
theorem c2892tll_closed : every (GhostNGram.checkLocal c2892M c2892S 1) c2892tll.values = true := by
  decide +kernel
theorem c2892tlr_closed : every (GhostNGram.checkLocal c2892M c2892S 1) c2892tlr.values = true := by
  decide +kernel
theorem c2892tl_closed : every (GhostNGram.checkLocal c2892M c2892S 1) c2892tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c2892tll c2892tlr (by decide +kernel) c2892tll_closed c2892tlr_closed
theorem c2892trl_closed : every (GhostNGram.checkLocal c2892M c2892S 1) c2892trl.values = true := by
  decide +kernel
theorem c2892trr_closed : every (GhostNGram.checkLocal c2892M c2892S 1) c2892trr.values = true := by
  decide +kernel
theorem c2892tr_closed : every (GhostNGram.checkLocal c2892M c2892S 1) c2892tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2892trl c2892trr (by decide +kernel) c2892trl_closed c2892trr_closed
theorem c2892t_closed : every (GhostNGram.checkLocal c2892M c2892S 1) c2892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c2892tl c2892tr (by decide +kernel) c2892tl_closed c2892tr_closed
noncomputable def c2892 : VerifiedNonhalting4 := ⟨c2892M,
  GhostNGram.check_neverHalts c2892M c2892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2892t_closed)⟩
noncomputable def c2893M : Machine 4 := unpackMachine4 1039421457
noncomputable def c2893tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc34f0d03c400d30343fc00c4ff000c0cf003f0331
noncomputable def c2893tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cf3f33c3b033cccccf23fc8c320f34fcd3cc8c0e
noncomputable def c2893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2893tl c2893tr
noncomputable def c2893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2893t⟩
theorem c2893tl_closed : every (GhostNGram.checkLocal c2893M c2893S 1) c2893tl.values = true := by
  decide +kernel
theorem c2893tr_closed : every (GhostNGram.checkLocal c2893M c2893S 1) c2893tr.values = true := by
  decide +kernel
theorem c2893t_closed : every (GhostNGram.checkLocal c2893M c2893S 1) c2893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2893tl c2893tr (by decide +kernel) c2893tl_closed c2893tr_closed
noncomputable def c2893 : VerifiedNonhalting4 := ⟨c2893M,
  GhostNGram.check_neverHalts c2893M c2893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2893t_closed)⟩
noncomputable def c2894M : Machine 4 := unpackMachine4 1039581217
noncomputable def c2894t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303333c8ff230380f100c0cf00cc43cd
noncomputable def c2894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2894t⟩
theorem c2894t_closed : every (GhostNGram.checkLocal c2894M c2894S 1) c2894t.values = true := by
  decide +kernel
noncomputable def c2894 : VerifiedNonhalting4 := ⟨c2894M,
  GhostNGram.check_neverHalts c2894M c2894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2894t_closed)⟩
noncomputable def c2895M : Machine 4 := unpackMachine4 4879901217
noncomputable def c2895tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc73f03fc3ff033c3cf000c00f0c3c03f0
noncomputable def c2895tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1fcc40f1c3c733130c7c310cc4f31
noncomputable def c2895tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c2895tlll c2895tllr
noncomputable def c2895tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0df03430dcc3700d3fc7ff10034c0d
noncomputable def c2895tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3230cbc320ccbfcd0f373cd3f34032
noncomputable def c2895tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c2895tlrl c2895tlrr
noncomputable def c2895tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2895tll c2895tlr
noncomputable def c2895trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3800ec038c0e0fc8ff203c8cf2f3cbff2
noncomputable def c2895trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fce0f3b3ce3f38cce3c380cec33bcce
noncomputable def c2895trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c2895trll c2895trlr
noncomputable def c2895trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f0fcf3f3003c0f3c0cc333cccf0f3
noncomputable def c2895trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cccfcc3c0cfc33fccf
noncomputable def c2895trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 783) c2895trrl c2895trrr
noncomputable def c2895tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c2895trl c2895trr
noncomputable def c2895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2895tl c2895tr
noncomputable def c2895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2895t⟩
theorem c2895tlll_closed : every (GhostNGram.checkLocal c2895M c2895S 1) c2895tlll.values = true := by
  decide +kernel
theorem c2895tllr_closed : every (GhostNGram.checkLocal c2895M c2895S 1) c2895tllr.values = true := by
  decide +kernel
theorem c2895tll_closed : every (GhostNGram.checkLocal c2895M c2895S 1) c2895tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c2895tlll c2895tllr (by decide +kernel) c2895tlll_closed c2895tllr_closed
theorem c2895tlrl_closed : every (GhostNGram.checkLocal c2895M c2895S 1) c2895tlrl.values = true := by
  decide +kernel
theorem c2895tlrr_closed : every (GhostNGram.checkLocal c2895M c2895S 1) c2895tlrr.values = true := by
  decide +kernel
theorem c2895tlr_closed : every (GhostNGram.checkLocal c2895M c2895S 1) c2895tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c2895tlrl c2895tlrr (by decide +kernel) c2895tlrl_closed c2895tlrr_closed
theorem c2895tl_closed : every (GhostNGram.checkLocal c2895M c2895S 1) c2895tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2895tll c2895tlr (by decide +kernel) c2895tll_closed c2895tlr_closed
theorem c2895trll_closed : every (GhostNGram.checkLocal c2895M c2895S 1) c2895trll.values = true := by
  decide +kernel
theorem c2895trlr_closed : every (GhostNGram.checkLocal c2895M c2895S 1) c2895trlr.values = true := by
  decide +kernel
theorem c2895trl_closed : every (GhostNGram.checkLocal c2895M c2895S 1) c2895trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c2895trll c2895trlr (by decide +kernel) c2895trll_closed c2895trlr_closed
theorem c2895trrl_closed : every (GhostNGram.checkLocal c2895M c2895S 1) c2895trrl.values = true := by
  decide +kernel
theorem c2895trrr_closed : every (GhostNGram.checkLocal c2895M c2895S 1) c2895trrr.values = true := by
  decide +kernel
theorem c2895trr_closed : every (GhostNGram.checkLocal c2895M c2895S 1) c2895trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 783) c2895trrl c2895trrr (by decide +kernel) c2895trrl_closed c2895trrr_closed
theorem c2895tr_closed : every (GhostNGram.checkLocal c2895M c2895S 1) c2895tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c2895trl c2895trr (by decide +kernel) c2895trl_closed c2895trr_closed
theorem c2895t_closed : every (GhostNGram.checkLocal c2895M c2895S 1) c2895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2895tl c2895tr (by decide +kernel) c2895tl_closed c2895tr_closed
noncomputable def c2895 : VerifiedNonhalting4 := ⟨c2895M,
  GhostNGram.check_neverHalts c2895M c2895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2895t_closed)⟩
noncomputable def c2896M : Machine 4 := unpackMachine4 8719901217
noncomputable def c2896t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f0f3cfcf0333038f0ecccccf203c43cd3fc00300cc0cf00cc4ff2
noncomputable def c2896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2896t⟩
theorem c2896t_closed : every (GhostNGram.checkLocal c2896M c2896S 1) c2896t.values = true := by
  decide +kernel
noncomputable def c2896 : VerifiedNonhalting4 := ⟨c2896M,
  GhostNGram.check_neverHalts c2896M c2896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2896t_closed)⟩
noncomputable def c2897M : Machine 4 := unpackMachine4 11279901217
noncomputable def c2897tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc8c0e3cc8c320cc8cf20fc433103c43f000c0cf03fc03cd
noncomputable def c2897tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c0cfc03f30fc33c0f3c3cf0333338fcecccf3f3
noncomputable def c2897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c2897tl c2897tr
noncomputable def c2897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2897t⟩
theorem c2897tl_closed : every (GhostNGram.checkLocal c2897M c2897S 1) c2897tl.values = true := by
  decide +kernel
theorem c2897tr_closed : every (GhostNGram.checkLocal c2897M c2897S 1) c2897tr.values = true := by
  decide +kernel
theorem c2897t_closed : every (GhostNGram.checkLocal c2897M c2897S 1) c2897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c2897tl c2897tr (by decide +kernel) c2897tl_closed c2897tr_closed
noncomputable def c2897 : VerifiedNonhalting4 := ⟨c2897M,
  GhostNGram.check_neverHalts c2897M c2897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2897t_closed)⟩
noncomputable def c2898M : Machine 4 := unpackMachine4 21519901217
noncomputable def c2898tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf203c43f10f34ff000c0cf00fc0331
noncomputable def c2898tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff0333038cce3f3b03f
noncomputable def c2898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2898tl c2898tr
noncomputable def c2898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2898t⟩
theorem c2898tl_closed : every (GhostNGram.checkLocal c2898M c2898S 1) c2898tl.values = true := by
  decide +kernel
theorem c2898tr_closed : every (GhostNGram.checkLocal c2898M c2898S 1) c2898tr.values = true := by
  decide +kernel
theorem c2898t_closed : every (GhostNGram.checkLocal c2898M c2898S 1) c2898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2898tl c2898tr (by decide +kernel) c2898tl_closed c2898tr_closed
noncomputable def c2898 : VerifiedNonhalting4 := ⟨c2898M,
  GhostNGram.check_neverHalts c2898M c2898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2898t_closed)⟩
noncomputable def c2899M : Machine 4 := unpackMachine4 24079901217
noncomputable def c2899tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f20fc43cd33c833100c0cf00fc00f1
noncomputable def c2899tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff0ff0fff0333038cce3f383f3
noncomputable def c2899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2899tl c2899tr
noncomputable def c2899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2899t⟩
theorem c2899tl_closed : every (GhostNGram.checkLocal c2899M c2899S 1) c2899tl.values = true := by
  decide +kernel
theorem c2899tr_closed : every (GhostNGram.checkLocal c2899M c2899S 1) c2899tr.values = true := by
  decide +kernel
theorem c2899t_closed : every (GhostNGram.checkLocal c2899M c2899S 1) c2899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2899tl c2899tr (by decide +kernel) c2899tl_closed c2899tr_closed
noncomputable def c2899 : VerifiedNonhalting4 := ⟨c2899M,
  GhostNGram.check_neverHalts c2899M c2899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2899t_closed)⟩
noncomputable def c2900M : Machine 4 := unpackMachine4 3597029217
noncomputable def c2900tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc40f1cfc0ff0ffc0cf0f3c00f000c3030c3c03f0
noncomputable def c2900tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f37fcd03343cdcf34ff1ffc43f133c7cf1cfc400d
noncomputable def c2900tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2900tll c2900tlr
noncomputable def c2900trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3bf0ef03830ecc38f02fc08302c008c02cc08c0e
noncomputable def c2900trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3c3f3cfcf00fc0cc0f3f338fceff3b0f3
noncomputable def c2900tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2900trl c2900trr
noncomputable def c2900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c2900tl c2900tr
noncomputable def c2900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2900t⟩
theorem c2900tll_closed : every (GhostNGram.checkLocal c2900M c2900S 1) c2900tll.values = true := by
  decide +kernel
theorem c2900tlr_closed : every (GhostNGram.checkLocal c2900M c2900S 1) c2900tlr.values = true := by
  decide +kernel
theorem c2900tl_closed : every (GhostNGram.checkLocal c2900M c2900S 1) c2900tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2900tll c2900tlr (by decide +kernel) c2900tll_closed c2900tlr_closed
theorem c2900trl_closed : every (GhostNGram.checkLocal c2900M c2900S 1) c2900trl.values = true := by
  decide +kernel
theorem c2900trr_closed : every (GhostNGram.checkLocal c2900M c2900S 1) c2900trr.values = true := by
  decide +kernel
theorem c2900tr_closed : every (GhostNGram.checkLocal c2900M c2900S 1) c2900tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2900trl c2900trr (by decide +kernel) c2900trl_closed c2900trr_closed
theorem c2900t_closed : every (GhostNGram.checkLocal c2900M c2900S 1) c2900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c2900tl c2900tr (by decide +kernel) c2900tl_closed c2900tr_closed
noncomputable def c2900 : VerifiedNonhalting4 := ⟨c2900M,
  GhostNGram.check_neverHalts c2900M c2900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2900t_closed)⟩
noncomputable def c2901M : Machine 4 := unpackMachine4 4877029217
noncomputable def c2901tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c43f13fc3ff003c7cf00fc30f000c00f033c33f0
noncomputable def c2901tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf02fc080020c0b302cf34fcd3fc7ff10f37fcd
noncomputable def c2901tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2901tll c2901tlr
noncomputable def c2901trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfceff38ccef3383ce3c3bf0e303830ecc380ce
noncomputable def c2901trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f00f033f0cf0fcf3f3c0cc0f3c3cc00f
noncomputable def c2901tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c2901trl c2901trr
noncomputable def c2901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c2901tl c2901tr
noncomputable def c2901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2901t⟩
theorem c2901tll_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901tll.values = true := by
  decide +kernel
theorem c2901tlr_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901tlr.values = true := by
  decide +kernel
theorem c2901tl_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2901tll c2901tlr (by decide +kernel) c2901tll_closed c2901tlr_closed
theorem c2901trl_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901trl.values = true := by
  decide +kernel
theorem c2901trr_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901trr.values = true := by
  decide +kernel
theorem c2901tr_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c2901trl c2901trr (by decide +kernel) c2901trl_closed c2901trr_closed
theorem c2901t_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c2901tl c2901tr (by decide +kernel) c2901tl_closed c2901tr_closed
noncomputable def c2901 : VerifiedNonhalting4 := ⟨c2901M,
  GhostNGram.check_neverHalts c2901M c2901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2901t_closed)⟩
noncomputable def c2902M : Machine 4 := unpackMachine4 16397029217
noncomputable def c2902tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c40f1cfc0ff0ffc0cf0f3c00f000c3030c3c03f0
noncomputable def c2902tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f37fcd33343cdcf34ff1ffc43f133c7cf1cfc4c0d
noncomputable def c2902tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2902tll c2902tlr
noncomputable def c2902trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3bf0ef03830ecc3800ec038f020c0b302fc08c0e
noncomputable def c2902trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff0fcf3f3c0ff03303cffcef338fce00cf0f3
noncomputable def c2902tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2902trl c2902trr
noncomputable def c2902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2902tl c2902tr
noncomputable def c2902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2902t⟩
theorem c2902tll_closed : every (GhostNGram.checkLocal c2902M c2902S 1) c2902tll.values = true := by
  decide +kernel
theorem c2902tlr_closed : every (GhostNGram.checkLocal c2902M c2902S 1) c2902tlr.values = true := by
  decide +kernel
theorem c2902tl_closed : every (GhostNGram.checkLocal c2902M c2902S 1) c2902tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2902tll c2902tlr (by decide +kernel) c2902tll_closed c2902tlr_closed
theorem c2902trl_closed : every (GhostNGram.checkLocal c2902M c2902S 1) c2902trl.values = true := by
  decide +kernel
theorem c2902trr_closed : every (GhostNGram.checkLocal c2902M c2902S 1) c2902trr.values = true := by
  decide +kernel
theorem c2902tr_closed : every (GhostNGram.checkLocal c2902M c2902S 1) c2902tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2902trl c2902trr (by decide +kernel) c2902trl_closed c2902trr_closed
theorem c2902t_closed : every (GhostNGram.checkLocal c2902M c2902S 1) c2902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2902tl c2902tr (by decide +kernel) c2902tl_closed c2902tr_closed
noncomputable def c2902 : VerifiedNonhalting4 := ⟨c2902M,
  GhostNGram.check_neverHalts c2902M c2902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2902t_closed)⟩
noncomputable def c2903M : Machine 4 := unpackMachine4 17677029217
noncomputable def c2903tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff003c43f0cfc0ff0c3c0cf000c303003c3cf0
noncomputable def c2903tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff343cdcf34fcdcfc4ff133c7cf10fc7ff1
noncomputable def c2903tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2903tll c2903tlr
noncomputable def c2903trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0e333830ecc38f0efc08c0e0c0b3023c0bc0e
noncomputable def c2903trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff3f3c0ff0ff03cf0f33f3bfcec0cc3f3
noncomputable def c2903tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c2903trl c2903trr
noncomputable def c2903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c2903tl c2903tr
noncomputable def c2903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2903t⟩
theorem c2903tll_closed : every (GhostNGram.checkLocal c2903M c2903S 1) c2903tll.values = true := by
  decide +kernel
theorem c2903tlr_closed : every (GhostNGram.checkLocal c2903M c2903S 1) c2903tlr.values = true := by
  decide +kernel
theorem c2903tl_closed : every (GhostNGram.checkLocal c2903M c2903S 1) c2903tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2903tll c2903tlr (by decide +kernel) c2903tll_closed c2903tlr_closed
theorem c2903trl_closed : every (GhostNGram.checkLocal c2903M c2903S 1) c2903trl.values = true := by
  decide +kernel
theorem c2903trr_closed : every (GhostNGram.checkLocal c2903M c2903S 1) c2903trr.values = true := by
  decide +kernel
theorem c2903tr_closed : every (GhostNGram.checkLocal c2903M c2903S 1) c2903tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c2903trl c2903trr (by decide +kernel) c2903trl_closed c2903trr_closed
theorem c2903t_closed : every (GhostNGram.checkLocal c2903M c2903S 1) c2903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c2903tl c2903tr (by decide +kernel) c2903tl_closed c2903tr_closed
noncomputable def c2903 : VerifiedNonhalting4 := ⟨c2903M,
  GhostNGram.check_neverHalts c2903M c2903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2903t_closed)⟩
noncomputable def c2904M : Machine 4 := unpackMachine4 2317189217
noncomputable def c2904tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cd303c403f130fc730f0000c300300c3c000f1
noncomputable def c2904tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00f0c33b30ce300cc300e03c083f02cfc0b300e
noncomputable def c2904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c2904tl c2904tr
noncomputable def c2904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c2904t⟩
theorem c2904tl_closed : every (GhostNGram.checkLocal c2904M c2904S 2) c2904tl.values = true := by
  decide +kernel
theorem c2904tr_closed : every (GhostNGram.checkLocal c2904M c2904S 2) c2904tr.values = true := by
  decide +kernel
theorem c2904t_closed : every (GhostNGram.checkLocal c2904M c2904S 2) c2904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c2904tl c2904tr (by decide +kernel) c2904tl_closed c2904tr_closed
noncomputable def c2904 : VerifiedNonhalting4 := ⟨c2904M,
  GhostNGram.check_neverHalts c2904M c2904S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2904t_closed)⟩
noncomputable def c2905M : Machine 4 := unpackMachine4 15117189217
noncomputable def c2905tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cd30f3403f130fc4c0cdcc3c000f1000c330300c3c0c0f1
noncomputable def c2905tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300fc30cecc338c033cfc08300eccc080f020fc0b300e
noncomputable def c2905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13058) c2905tl c2905tr
noncomputable def c2905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c2905t⟩
theorem c2905tl_closed : every (GhostNGram.checkLocal c2905M c2905S 2) c2905tl.values = true := by
  decide +kernel
theorem c2905tr_closed : every (GhostNGram.checkLocal c2905M c2905S 2) c2905tr.values = true := by
  decide +kernel
theorem c2905t_closed : every (GhostNGram.checkLocal c2905M c2905S 2) c2905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13058) c2905tl c2905tr (by decide +kernel) c2905tl_closed c2905tr_closed
noncomputable def c2905 : VerifiedNonhalting4 := ⟨c2905M,
  GhostNGram.check_neverHalts c2905M c2905S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2905t_closed)⟩
noncomputable def c2906M : Machine 4 := unpackMachine4 2317349217
noncomputable def c2906t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c300e00338c03300f340f02000c030f0003c403c2
noncomputable def c2906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c2906t⟩
theorem c2906t_closed : every (GhostNGram.checkLocal c2906M c2906S 2) c2906t.values = true := by
  decide +kernel
noncomputable def c2906 : VerifiedNonhalting4 := ⟨c2906M,
  GhostNGram.check_neverHalts c2906M c2906S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2906t_closed)⟩
noncomputable def c2907M : Machine 4 := unpackMachine4 15117349217
noncomputable def c2907tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f1c0fc730f0003c700f1003c300f0000c03030cc0c030f0
noncomputable def c2907tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc080302c0c08c30200f3703cd0033700cd30334c3cd
noncomputable def c2907tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c2907tll c2907tlr
noncomputable def c2907trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303c230f0b00c23030803c20fc0b3f0203c0b0f0233c0800c2
noncomputable def c2907trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300fc0033300cc003fc033830cec0038300e0033b30ce
noncomputable def c2907tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c2907trl c2907trr
noncomputable def c2907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209666) c2907tl c2907tr
noncomputable def c2907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c2907t⟩
theorem c2907tll_closed : every (GhostNGram.checkLocal c2907M c2907S 2) c2907tll.values = true := by
  decide +kernel
theorem c2907tlr_closed : every (GhostNGram.checkLocal c2907M c2907S 2) c2907tlr.values = true := by
  decide +kernel
theorem c2907tl_closed : every (GhostNGram.checkLocal c2907M c2907S 2) c2907tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c2907tll c2907tlr (by decide +kernel) c2907tll_closed c2907tlr_closed
theorem c2907trl_closed : every (GhostNGram.checkLocal c2907M c2907S 2) c2907trl.values = true := by
  decide +kernel
theorem c2907trr_closed : every (GhostNGram.checkLocal c2907M c2907S 2) c2907trr.values = true := by
  decide +kernel
theorem c2907tr_closed : every (GhostNGram.checkLocal c2907M c2907S 2) c2907tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c2907trl c2907trr (by decide +kernel) c2907trl_closed c2907trr_closed
theorem c2907t_closed : every (GhostNGram.checkLocal c2907M c2907S 2) c2907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209666) c2907tl c2907tr (by decide +kernel) c2907tl_closed c2907tr_closed
noncomputable def c2907 : VerifiedNonhalting4 := ⟨c2907M,
  GhostNGram.check_neverHalts c2907M c2907S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2907t_closed)⟩
noncomputable def c2908M : Machine 4 := unpackMachine4 1037829217
noncomputable def c2908t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cf3f33c3b033cccc3cd0c08ff000c0cf003c4c0e
noncomputable def c2908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2908t⟩
theorem c2908t_closed : every (GhostNGram.checkLocal c2908M c2908S 1) c2908t.values = true := by
  decide +kernel
noncomputable def c2908 : VerifiedNonhalting4 := ⟨c2908M,
  GhostNGram.check_neverHalts c2908M c2908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2908t_closed)⟩
noncomputable def c2909M : Machine 4 := unpackMachine4 1037989217
noncomputable def c2909tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x800d0f3403100c0cf03fc00f1
noncomputable def c2909tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf333c3ccf0e0c08f02303b033
noncomputable def c2909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c2909tl c2909tr
noncomputable def c2909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2909t⟩
theorem c2909tl_closed : every (GhostNGram.checkLocal c2909M c2909S 1) c2909tl.values = true := by
  decide +kernel
theorem c2909tr_closed : every (GhostNGram.checkLocal c2909M c2909S 1) c2909tr.values = true := by
  decide +kernel
theorem c2909t_closed : every (GhostNGram.checkLocal c2909M c2909S 1) c2909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c2909tl c2909tr (by decide +kernel) c2909tl_closed c2909tr_closed
noncomputable def c2909 : VerifiedNonhalting4 := ⟨c2909M,
  GhostNGram.check_neverHalts c2909M c2909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2909t_closed)⟩
noncomputable def c2910M : Machine 4 := unpackMachine4 1038149217
noncomputable def c2910t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f3cfcf0333038f0ecccc3cd0008ff000c0cf003c4302
noncomputable def c2910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2910t⟩
theorem c2910t_closed : every (GhostNGram.checkLocal c2910M c2910S 1) c2910t.values = true := by
  decide +kernel
noncomputable def c2910 : VerifiedNonhalting4 := ⟨c2910M,
  GhostNGram.check_neverHalts c2910M c2910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2910t_closed)⟩
noncomputable def c2911M : Machine 4 := unpackMachine4 2318309217
noncomputable def c2911tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x371ac6aa000da6b1aa82ab69ac6aa0aac46ac9980000000060000030c91802ab09ab26600028009aa8
noncomputable def c2911tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x158d59b40005593db90155564f7840001923281001c9ab276000746ac9d80000000ca040000135615
noncomputable def c2911tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733842447016) c2911tll c2911tlr
noncomputable def c2911trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x371ab153800da6ac54e2ab69ab1538002b0c950e00009ab0c0800046ac302000a0001438002c6acb2a
noncomputable def c2911trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x56d558d62cd5b501358b306d558d62cc0555586c270154000120c000558648300015659c5c1b501358b3
noncomputable def c2911tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733842425166) c2911trl c2911trr
noncomputable def c2911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22907410029) c2911tl c2911tr
noncomputable def c2911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2b1a81358d629ac635626ac61920026ac30000), (unpackWindows 5 3 5 0x155b003602a80028000), c2911t⟩
theorem c2911tll_closed : every (GhostNGram.checkLocal c2911M c2911S 2) c2911tll.values = true := by
  decide +kernel
theorem c2911tlr_closed : every (GhostNGram.checkLocal c2911M c2911S 2) c2911tlr.values = true := by
  decide +kernel
theorem c2911tl_closed : every (GhostNGram.checkLocal c2911M c2911S 2) c2911tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733842447016) c2911tll c2911tlr (by decide +kernel) c2911tll_closed c2911tlr_closed
theorem c2911trl_closed : every (GhostNGram.checkLocal c2911M c2911S 2) c2911trl.values = true := by
  decide +kernel
theorem c2911trr_closed : every (GhostNGram.checkLocal c2911M c2911S 2) c2911trr.values = true := by
  decide +kernel
theorem c2911tr_closed : every (GhostNGram.checkLocal c2911M c2911S 2) c2911tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733842425166) c2911trl c2911trr (by decide +kernel) c2911trl_closed c2911trr_closed
theorem c2911t_closed : every (GhostNGram.checkLocal c2911M c2911S 2) c2911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22907410029) c2911tl c2911tr (by decide +kernel) c2911tl_closed c2911tr_closed
noncomputable def c2911 : VerifiedNonhalting4 := ⟨c2911M,
  GhostNGram.check_neverHalts c2911M c2911S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2911t_closed)⟩
noncomputable def c2912M : Machine 4 := unpackMachine4 3598309217
noncomputable def c2912tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2ce98000302558a0000c09ce980003022aac9ab2666ce70000999559c000266556701359c1000004d585400000032810000648ca040028009aa80000000060000030c91809aac0000a05ce70000999
noncomputable def c2912tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x26ab26b074f559c0019d3caab26b074f739c0019d3dd350000b270155561ac9ece7000674f2aac0019c5c05500004830001561920d5698135832000a0001438002b0c950eb3a6002555a6ab0006717
noncomputable def c2912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40551170) c2912tl c2912tr
noncomputable def c2912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x9aa6ac61920026ac30000), (unpackWindows 10 3 5 0x26ab1556b3a6ab3ace739ce74d402a80028000), c2912t⟩
theorem c2912tl_closed : every (GhostNGram.checkLocal c2912M c2912S 2) c2912tl.values = true := by
  decide +kernel
theorem c2912tr_closed : every (GhostNGram.checkLocal c2912M c2912S 2) c2912tr.values = true := by
  decide +kernel
theorem c2912t_closed : every (GhostNGram.checkLocal c2912M c2912S 2) c2912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40551170) c2912tl c2912tr (by decide +kernel) c2912tl_closed c2912tr_closed
noncomputable def c2912 : VerifiedNonhalting4 := ⟨c2912M,
  GhostNGram.check_neverHalts c2912M c2912S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2912t_closed)⟩
noncomputable def c2913M : Machine 4 := unpackMachine4 4878309217
noncomputable def c2913tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf02c3c0803cdc000b0c020f3c000f1000c000f00c3c003f1
noncomputable def c2913tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc0f33c3ccc3333cccc00f0f338c0330c0383c0e0c3380c33
noncomputable def c2913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197570) c2913tl c2913tr
noncomputable def c2913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c2913t⟩
theorem c2913tl_closed : every (GhostNGram.checkLocal c2913M c2913S 2) c2913tl.values = true := by
  decide +kernel
theorem c2913tr_closed : every (GhostNGram.checkLocal c2913M c2913S 2) c2913tr.values = true := by
  decide +kernel
theorem c2913t_closed : every (GhostNGram.checkLocal c2913M c2913S 2) c2913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197570) c2913tl c2913tr (by decide +kernel) c2913tl_closed c2913tr_closed
noncomputable def c2913 : VerifiedNonhalting4 := ⟨c2913M,
  GhostNGram.check_neverHalts c2913M c2913S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2913t_closed)⟩
noncomputable def c2914M : Machine 4 := unpackMachine4 6158309217
noncomputable def c2914tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5555d3de00000000ca06f7526b1de056180027780b7526b1de0edd49ac7782f750009de0edd400277800028009aa80000000060000038c91802dd400277831d50009de0
noncomputable def c2914tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x31dbd63bba9000ae9eeea6f7bd63bba9016f58eeea4b7bd63bba9edef58eeea7b7b813bba9c76e04eeea4b7b813bba9000004d5c5405b813bba9bdee04eeea558e813bba9
noncomputable def c2914tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 26358401) c2914tll c2914tlr
noncomputable def c2914trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5bd5d356e0154000120ef7ba6b156e563a00255b8b7ba6b156eedee9ac55baf7b800956eedee00255b8002b8c950e00009ab8c08002800050e2dee00255bb1db800956e
noncomputable def c2914trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb7526aec4fbab0002595eeac01358bb5618000309c05555c6c27bdd404d711ef750000c27edd4000309c00055c6483eab0000120f0cc00004832ab09aba66f1d50000c27
noncomputable def c2914tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3207266829443) c2914trl c2914trr
noncomputable def c2914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3207268122289) c2914tl c2914tr
noncomputable def c2914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x26b574d358a6ae71920026ae30000), (unpackWindows 15 3 5 0xac76eac63b7edef7bdcb7b80b756198eabb755eea2dd402a80028000), c2914t⟩
theorem c2914tll_closed : every (GhostNGram.checkLocal c2914M c2914S 2) c2914tll.values = true := by
  decide +kernel
theorem c2914tlr_closed : every (GhostNGram.checkLocal c2914M c2914S 2) c2914tlr.values = true := by
  decide +kernel
theorem c2914tl_closed : every (GhostNGram.checkLocal c2914M c2914S 2) c2914tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 26358401) c2914tll c2914tlr (by decide +kernel) c2914tll_closed c2914tlr_closed
theorem c2914trl_closed : every (GhostNGram.checkLocal c2914M c2914S 2) c2914trl.values = true := by
  decide +kernel
theorem c2914trr_closed : every (GhostNGram.checkLocal c2914M c2914S 2) c2914trr.values = true := by
  decide +kernel
theorem c2914tr_closed : every (GhostNGram.checkLocal c2914M c2914S 2) c2914tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3207266829443) c2914trl c2914trr (by decide +kernel) c2914trl_closed c2914trr_closed
theorem c2914t_closed : every (GhostNGram.checkLocal c2914M c2914S 2) c2914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3207268122289) c2914tl c2914tr (by decide +kernel) c2914tl_closed c2914tr_closed
noncomputable def c2914 : VerifiedNonhalting4 := ⟨c2914M,
  GhostNGram.check_neverHalts c2914M c2914S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2914t_closed)⟩
noncomputable def c2915M : Machine 4 := unpackMachine4 8718309217
noncomputable def c2915tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc08c0e0fc40cd0f34cf03fc0f3000c0c3003c00f1
noncomputable def c2915tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3f3f3c03f30fc0cf3333338fce00cf0f3
noncomputable def c2915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c2915tl c2915tr
noncomputable def c2915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2915t⟩
theorem c2915tl_closed : every (GhostNGram.checkLocal c2915M c2915S 1) c2915tl.values = true := by
  decide +kernel
theorem c2915tr_closed : every (GhostNGram.checkLocal c2915M c2915S 1) c2915tr.values = true := by
  decide +kernel
theorem c2915t_closed : every (GhostNGram.checkLocal c2915M c2915S 1) c2915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c2915tl c2915tr (by decide +kernel) c2915tl_closed c2915tr_closed
noncomputable def c2915 : VerifiedNonhalting4 := ⟨c2915M,
  GhostNGram.check_neverHalts c2915M c2915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2915t_closed)⟩
noncomputable def c2916M : Machine 4 := unpackMachine4 9998309217
noncomputable def c2916tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc20c0bf02000800d0f37c0203c4c313cc4cf000c00f03fc03f1
noncomputable def c2916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cf3c3f0cf303f3f3c03f30fcccc033c0cccce3038f0e3f3b0f3
noncomputable def c2916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c2916tl c2916tr
noncomputable def c2916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2916t⟩
theorem c2916tl_closed : every (GhostNGram.checkLocal c2916M c2916S 1) c2916tl.values = true := by
  decide +kernel
theorem c2916tr_closed : every (GhostNGram.checkLocal c2916M c2916S 1) c2916tr.values = true := by
  decide +kernel
theorem c2916t_closed : every (GhostNGram.checkLocal c2916M c2916S 1) c2916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c2916tl c2916tr (by decide +kernel) c2916tl_closed c2916tr_closed
noncomputable def c2916 : VerifiedNonhalting4 := ⟨c2916M,
  GhostNGram.check_neverHalts c2916M c2916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2916t_closed)⟩
noncomputable def c2917M : Machine 4 := unpackMachine4 11278309217
noncomputable def c2917tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c08c0e0008c020c080f10fc4cf000c00f03fc03cd
noncomputable def c2917tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cf003f00fcc3f333c3cc0333338fcec0cf3f3
noncomputable def c2917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c2917tl c2917tr
noncomputable def c2917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2917t⟩
theorem c2917tl_closed : every (GhostNGram.checkLocal c2917M c2917S 1) c2917tl.values = true := by
  decide +kernel
theorem c2917tr_closed : every (GhostNGram.checkLocal c2917M c2917S 1) c2917tr.values = true := by
  decide +kernel
theorem c2917t_closed : every (GhostNGram.checkLocal c2917M c2917S 1) c2917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c2917tl c2917tr (by decide +kernel) c2917tl_closed c2917tr_closed
noncomputable def c2917 : VerifiedNonhalting4 := ⟨c2917M,
  GhostNGram.check_neverHalts c2917M c2917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2917t_closed)⟩
noncomputable def c2918M : Machine 4 := unpackMachine4 15118309217
noncomputable def c2918tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3c33f30003c030f00ccc33330000c33030cf0c03f30
noncomputable def c2918tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cd303340ccd3333400f1cf3c333f0cffc003f1
noncomputable def c2918tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15600) c2918tll c2918tlr
noncomputable def c2918trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cce0c0383c0e0c3380f0233f3403020cc083f02
noncomputable def c2918trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3f030fccc3f30cfccf33030cccc3330cccc03f
noncomputable def c2918tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c2918trl c2918trr
noncomputable def c2918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c2918tl c2918tr
noncomputable def c2918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2918t⟩
theorem c2918tll_closed : every (GhostNGram.checkLocal c2918M c2918S 2) c2918tll.values = true := by
  decide +kernel
theorem c2918tlr_closed : every (GhostNGram.checkLocal c2918M c2918S 2) c2918tlr.values = true := by
  decide +kernel
theorem c2918tl_closed : every (GhostNGram.checkLocal c2918M c2918S 2) c2918tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15600) c2918tll c2918tlr (by decide +kernel) c2918tll_closed c2918tlr_closed
theorem c2918trl_closed : every (GhostNGram.checkLocal c2918M c2918S 2) c2918trl.values = true := by
  decide +kernel
theorem c2918trr_closed : every (GhostNGram.checkLocal c2918M c2918S 2) c2918trr.values = true := by
  decide +kernel
theorem c2918tr_closed : every (GhostNGram.checkLocal c2918M c2918S 2) c2918tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c2918trl c2918trr (by decide +kernel) c2918trl_closed c2918trr_closed
theorem c2918t_closed : every (GhostNGram.checkLocal c2918M c2918S 2) c2918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c2918tl c2918tr (by decide +kernel) c2918tl_closed c2918tr_closed
noncomputable def c2918 : VerifiedNonhalting4 := ⟨c2918M,
  GhostNGram.check_neverHalts c2918M c2918S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2918t_closed)⟩
noncomputable def c2919M : Machine 4 := unpackMachine4 16398309217
noncomputable def c2919tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffcc73f313fcc7fc31cf0c4fc310fcc4f031cf3c33031cc3c00030003c030f00f3c3f031
noncomputable def c2919tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffc0b3f023fc080f023f00bfc020fc08f00230f37c3cdfcfc403f1ccfc4f3f100f37f002
noncomputable def c2919tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2919tll c2919tlr
noncomputable def c2919trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0fcc03ff00fccc33300cc0c3333cccfccefc3383cce0c33bf3c20c0383c0e3c33bfcce
noncomputable def c2919trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff3fcfcfcff3ff3cfffc3f33cfc3f3fcf0ffcc3f0f0fc0c3f3c0fff03f330fcfc3f
noncomputable def c2919tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208959) c2919trl c2919trr
noncomputable def c2919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62402) c2919tl c2919tr
noncomputable def c2919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 7 3 2 0x3f3f30fc300), c2919t⟩
theorem c2919tll_closed : every (GhostNGram.checkLocal c2919M c2919S 2) c2919tll.values = true := by
  decide +kernel
theorem c2919tlr_closed : every (GhostNGram.checkLocal c2919M c2919S 2) c2919tlr.values = true := by
  decide +kernel
theorem c2919tl_closed : every (GhostNGram.checkLocal c2919M c2919S 2) c2919tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2919tll c2919tlr (by decide +kernel) c2919tll_closed c2919tlr_closed
theorem c2919trl_closed : every (GhostNGram.checkLocal c2919M c2919S 2) c2919trl.values = true := by
  decide +kernel
theorem c2919trr_closed : every (GhostNGram.checkLocal c2919M c2919S 2) c2919trr.values = true := by
  decide +kernel
theorem c2919tr_closed : every (GhostNGram.checkLocal c2919M c2919S 2) c2919tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208959) c2919trl c2919trr (by decide +kernel) c2919trl_closed c2919trr_closed
theorem c2919t_closed : every (GhostNGram.checkLocal c2919M c2919S 2) c2919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62402) c2919tl c2919tr (by decide +kernel) c2919tl_closed c2919tr_closed
noncomputable def c2919 : VerifiedNonhalting4 := ⟨c2919M,
  GhostNGram.check_neverHalts c2919M c2919S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2919t_closed)⟩
noncomputable def c2920M : Machine 4 := unpackMachine4 17678309217
noncomputable def c2920tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf02cfc0803cdcc00b3c020f3c000f1000c000f00c3c003f1
noncomputable def c2920tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc3f33cfccc3333cccc03f0f338c0330c0383c0e0c3380c33
noncomputable def c2920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209858) c2920tl c2920tr
noncomputable def c2920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c2920t⟩
theorem c2920tl_closed : every (GhostNGram.checkLocal c2920M c2920S 2) c2920tl.values = true := by
  decide +kernel
theorem c2920tr_closed : every (GhostNGram.checkLocal c2920M c2920S 2) c2920tr.values = true := by
  decide +kernel
theorem c2920t_closed : every (GhostNGram.checkLocal c2920M c2920S 2) c2920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209858) c2920tl c2920tr (by decide +kernel) c2920tl_closed c2920tr_closed
noncomputable def c2920 : VerifiedNonhalting4 := ⟨c2920M,
  GhostNGram.check_neverHalts c2920M c2920S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2920t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170
