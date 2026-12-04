import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c3351M : Machine 4 := unpackMachine4 9998077217
noncomputable def c3351tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c43313cc4ff000c0cf00fc0c31
noncomputable def c3351tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30bf0233083fd30f433d3cf7c02
noncomputable def c3351tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3351tll c3351tlr
noncomputable def c3351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3c0cfc33f00f0fcf3f3cc3c0f3c0cf333333bfc23038f0e3f3b0f3
noncomputable def c3351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c3351tl c3351tr
noncomputable def c3351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3351t⟩
theorem c3351tll_closed : every (GhostNGram.checkLocal c3351M c3351S 1) c3351tll.values = true := by
  decide +kernel
theorem c3351tlr_closed : every (GhostNGram.checkLocal c3351M c3351S 1) c3351tlr.values = true := by
  decide +kernel
theorem c3351tl_closed : every (GhostNGram.checkLocal c3351M c3351S 1) c3351tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3351tll c3351tlr (by decide +kernel) c3351tll_closed c3351tlr_closed
theorem c3351tr_closed : every (GhostNGram.checkLocal c3351M c3351S 1) c3351tr.values = true := by
  decide +kernel
theorem c3351t_closed : every (GhostNGram.checkLocal c3351M c3351S 1) c3351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c3351tl c3351tr (by decide +kernel) c3351tl_closed c3351tr_closed
noncomputable def c3351 : VerifiedNonhalting4 := ⟨c3351M,
  GhostNGram.check_neverHalts c3351M c3351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3351t_closed)⟩
noncomputable def c3352M : Machine 4 := unpackMachine4 9998237217
noncomputable def c3352tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c02f3080f10fc43fd3fc0c3100c0cf00fc0f31
noncomputable def c3352tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3c3f3cfcf00f3f3b0333038f0e333b0f3
noncomputable def c3352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c3352tl c3352tr
noncomputable def c3352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3352t⟩
theorem c3352tl_closed : every (GhostNGram.checkLocal c3352M c3352S 1) c3352tl.values = true := by
  decide +kernel
theorem c3352tr_closed : every (GhostNGram.checkLocal c3352M c3352S 1) c3352tr.values = true := by
  decide +kernel
theorem c3352t_closed : every (GhostNGram.checkLocal c3352M c3352S 1) c3352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c3352tl c3352tr (by decide +kernel) c3352tl_closed c3352tr_closed
noncomputable def c3352 : VerifiedNonhalting4 := ⟨c3352M,
  GhostNGram.check_neverHalts c3352M c3352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3352t_closed)⟩
noncomputable def c3353M : Machine 4 := unpackMachine4 9998397217
noncomputable def c3353tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0ef30bfc2f00803d0ff7f0203c4c313cc43f000c0cf03fc03f1
noncomputable def c3353tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfcc3f00f303cf0f0fcc0f3c3cf0333338fcecccf3f3
noncomputable def c3353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3353tl c3353tr
noncomputable def c3353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3353t⟩
theorem c3353tl_closed : every (GhostNGram.checkLocal c3353M c3353S 1) c3353tl.values = true := by
  decide +kernel
theorem c3353tr_closed : every (GhostNGram.checkLocal c3353M c3353S 1) c3353tr.values = true := by
  decide +kernel
theorem c3353t_closed : every (GhostNGram.checkLocal c3353M c3353S 1) c3353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3353tl c3353tr (by decide +kernel) c3353tl_closed c3353tr_closed
noncomputable def c3353 : VerifiedNonhalting4 := ⟨c3353M,
  GhostNGram.check_neverHalts c3353M c3353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3353t_closed)⟩
noncomputable def c3354M : Machine 4 := unpackMachine4 9998877217
noncomputable def c3354tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf1f3c4f31f0c4331fcc4ff0ffc3cf000c0cf00fc0c31
noncomputable def c3354tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc8cf23ff7ffdf0cbf3df3f433dffc7c3d3cf43fd
noncomputable def c3354tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3354tll c3354tlr
noncomputable def c3354trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x333303cffcef338fcec0ccf0efc38c0e3fcbff2f038cce
noncomputable def c3354trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff33c3cfcf3c0cfc33f00f0fcf3f3cc3cccf
noncomputable def c3354tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c3354trl c3354trr
noncomputable def c3354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3354tl c3354tr
noncomputable def c3354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3354t⟩
theorem c3354tll_closed : every (GhostNGram.checkLocal c3354M c3354S 1) c3354tll.values = true := by
  decide +kernel
theorem c3354tlr_closed : every (GhostNGram.checkLocal c3354M c3354S 1) c3354tlr.values = true := by
  decide +kernel
theorem c3354tl_closed : every (GhostNGram.checkLocal c3354M c3354S 1) c3354tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3354tll c3354tlr (by decide +kernel) c3354tll_closed c3354tlr_closed
theorem c3354trl_closed : every (GhostNGram.checkLocal c3354M c3354S 1) c3354trl.values = true := by
  decide +kernel
theorem c3354trr_closed : every (GhostNGram.checkLocal c3354M c3354S 1) c3354trr.values = true := by
  decide +kernel
theorem c3354tr_closed : every (GhostNGram.checkLocal c3354M c3354S 1) c3354tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c3354trl c3354trr (by decide +kernel) c3354trl_closed c3354trr_closed
theorem c3354t_closed : every (GhostNGram.checkLocal c3354M c3354S 1) c3354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3354tl c3354tr (by decide +kernel) c3354tl_closed c3354tr_closed
noncomputable def c3354 : VerifiedNonhalting4 := ⟨c3354M,
  GhostNGram.check_neverHalts c3354M c3354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3354t_closed)⟩
noncomputable def c3355M : Machine 4 := unpackMachine4 9999037217
noncomputable def c3355tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc40f1f0c43313cc4ff0ffc3cf000c0cf00fc0c31
noncomputable def c3355tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf23fcbc32fcc8cf20ff4ffd0cf4f3dfcf7ffd
noncomputable def c3355tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3355tll c3355tlr
noncomputable def c3355trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f3ff3b033ccccccef338f0e303bc0efc38fce
noncomputable def c3355trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fccf0f3f3cf033f0cfcfcf00fcc3cccf
noncomputable def c3355tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c3355trl c3355trr
noncomputable def c3355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3355tl c3355tr
noncomputable def c3355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3355t⟩
theorem c3355tll_closed : every (GhostNGram.checkLocal c3355M c3355S 1) c3355tll.values = true := by
  decide +kernel
theorem c3355tlr_closed : every (GhostNGram.checkLocal c3355M c3355S 1) c3355tlr.values = true := by
  decide +kernel
theorem c3355tl_closed : every (GhostNGram.checkLocal c3355M c3355S 1) c3355tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3355tll c3355tlr (by decide +kernel) c3355tll_closed c3355tlr_closed
theorem c3355trl_closed : every (GhostNGram.checkLocal c3355M c3355S 1) c3355trl.values = true := by
  decide +kernel
theorem c3355trr_closed : every (GhostNGram.checkLocal c3355M c3355S 1) c3355trr.values = true := by
  decide +kernel
theorem c3355tr_closed : every (GhostNGram.checkLocal c3355M c3355S 1) c3355tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c3355trl c3355trr (by decide +kernel) c3355trl_closed c3355trr_closed
theorem c3355t_closed : every (GhostNGram.checkLocal c3355M c3355S 1) c3355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3355tl c3355tr (by decide +kernel) c3355tl_closed c3355tr_closed
noncomputable def c3355 : VerifiedNonhalting4 := ⟨c3355M,
  GhostNGram.check_neverHalts c3355M c3355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3355t_closed)⟩
noncomputable def c3356M : Machine 4 := unpackMachine4 9999197217
noncomputable def c3356tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0f43f31003c40ff100fc00ff0000c030f00f3c03331
noncomputable def c3356tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf038f3f23ffc8300e00ff4f0f200cf4f33d3fcf4fcf2
noncomputable def c3356tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64573) c3356tll c3356tlr
noncomputable def c3356trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc3c0ff3fc03ffc0f30ccccf330ff38c033330cc0cf3
noncomputable def c3356trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff3cc3cffcf3ccfcf3333c3ccf3033c30cffc33ffccf
noncomputable def c3356tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261903) c3356trl c3356trr
noncomputable def c3356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c3356tl c3356tr
noncomputable def c3356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3356t⟩
theorem c3356tll_closed : every (GhostNGram.checkLocal c3356M c3356S 2) c3356tll.values = true := by
  decide +kernel
theorem c3356tlr_closed : every (GhostNGram.checkLocal c3356M c3356S 2) c3356tlr.values = true := by
  decide +kernel
theorem c3356tl_closed : every (GhostNGram.checkLocal c3356M c3356S 2) c3356tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64573) c3356tll c3356tlr (by decide +kernel) c3356tll_closed c3356tlr_closed
theorem c3356trl_closed : every (GhostNGram.checkLocal c3356M c3356S 2) c3356trl.values = true := by
  decide +kernel
theorem c3356trr_closed : every (GhostNGram.checkLocal c3356M c3356S 2) c3356trr.values = true := by
  decide +kernel
theorem c3356tr_closed : every (GhostNGram.checkLocal c3356M c3356S 2) c3356tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261903) c3356trl c3356trr (by decide +kernel) c3356trl_closed c3356trr_closed
theorem c3356t_closed : every (GhostNGram.checkLocal c3356M c3356S 2) c3356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c3356tl c3356tr (by decide +kernel) c3356tl_closed c3356tr_closed
noncomputable def c3356 : VerifiedNonhalting4 := ⟨c3356M,
  GhostNGram.check_neverHalts c3356M c3356S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3356t_closed)⟩
noncomputable def c3357M : Machine 4 := unpackMachine4 9999677217
noncomputable def c3357tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7c320fc4cfd0ff43313cc43f000c0cf030c40f1
noncomputable def c3357tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf0fcf00fc33ccce3f3bff2f3c8ff2303b033
noncomputable def c3357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3357tl c3357tr
noncomputable def c3357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3357t⟩
theorem c3357tl_closed : every (GhostNGram.checkLocal c3357M c3357S 1) c3357tl.values = true := by
  decide +kernel
theorem c3357tr_closed : every (GhostNGram.checkLocal c3357M c3357S 1) c3357tr.values = true := by
  decide +kernel
theorem c3357t_closed : every (GhostNGram.checkLocal c3357M c3357S 1) c3357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3357tl c3357tr (by decide +kernel) c3357tl_closed c3357tr_closed
noncomputable def c3357 : VerifiedNonhalting4 := ⟨c3357M,
  GhostNGram.check_neverHalts c3357M c3357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3357t_closed)⟩
noncomputable def c3358M : Machine 4 := unpackMachine4 9999837217
noncomputable def c3358tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3203c43f10ff4c3100c0cf00fc0f31
noncomputable def c3358tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf0fcf00fc33cfceffc8c0e333b033
noncomputable def c3358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3358tl c3358tr
noncomputable def c3358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3358t⟩
theorem c3358tl_closed : every (GhostNGram.checkLocal c3358M c3358S 1) c3358tl.values = true := by
  decide +kernel
theorem c3358tr_closed : every (GhostNGram.checkLocal c3358M c3358S 1) c3358tr.values = true := by
  decide +kernel
theorem c3358t_closed : every (GhostNGram.checkLocal c3358M c3358S 1) c3358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3358tl c3358tr (by decide +kernel) c3358tl_closed c3358tr_closed
noncomputable def c3358 : VerifiedNonhalting4 := ⟨c3358M,
  GhostNGram.check_neverHalts c3358M c3358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3358t_closed)⟩
noncomputable def c3359M : Machine 4 := unpackMachine4 9999997217
noncomputable def c3359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0ef3cbff2f0c833d0ff7f3203c4c313cc43f000c0cf03fc03f1
noncomputable def c3359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf3cfcfc33f00fcc3cccf0fcc0f3c3cf0333338fcecccf3f3
noncomputable def c3359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3359tl c3359tr
noncomputable def c3359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3359t⟩
theorem c3359tl_closed : every (GhostNGram.checkLocal c3359M c3359S 1) c3359tl.values = true := by
  decide +kernel
theorem c3359tr_closed : every (GhostNGram.checkLocal c3359M c3359S 1) c3359tr.values = true := by
  decide +kernel
theorem c3359t_closed : every (GhostNGram.checkLocal c3359M c3359S 1) c3359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3359tl c3359tr (by decide +kernel) c3359tl_closed c3359tr_closed
noncomputable def c3359 : VerifiedNonhalting4 := ⟨c3359M,
  GhostNGram.check_neverHalts c3359M c3359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3359t_closed)⟩
noncomputable def c3360M : Machine 4 := unpackMachine4 11277117217
noncomputable def c3360tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff003c43f0cfc0ff0c3c0cf000c303003c3cf0
noncomputable def c3360tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0bffd300bc02ffc43fdf3c43f13fc4ffd
noncomputable def c3360tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c3360tll c3360tlr
noncomputable def c3360trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff38ccef338fce0c38f0efc08c0ef03bf0e
noncomputable def c3360trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfcfcf00f03cf0f30fcf0cf
noncomputable def c3360tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c3360trl c3360trr
noncomputable def c3360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c3360tl c3360tr
noncomputable def c3360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3360t⟩
theorem c3360tll_closed : every (GhostNGram.checkLocal c3360M c3360S 1) c3360tll.values = true := by
  decide +kernel
theorem c3360tlr_closed : every (GhostNGram.checkLocal c3360M c3360S 1) c3360tlr.values = true := by
  decide +kernel
theorem c3360tl_closed : every (GhostNGram.checkLocal c3360M c3360S 1) c3360tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c3360tll c3360tlr (by decide +kernel) c3360tll_closed c3360tlr_closed
theorem c3360trl_closed : every (GhostNGram.checkLocal c3360M c3360S 1) c3360trl.values = true := by
  decide +kernel
theorem c3360trr_closed : every (GhostNGram.checkLocal c3360M c3360S 1) c3360trr.values = true := by
  decide +kernel
theorem c3360tr_closed : every (GhostNGram.checkLocal c3360M c3360S 1) c3360tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c3360trl c3360trr (by decide +kernel) c3360trl_closed c3360trr_closed
theorem c3360t_closed : every (GhostNGram.checkLocal c3360M c3360S 1) c3360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c3360tl c3360tr (by decide +kernel) c3360tl_closed c3360tr_closed
noncomputable def c3360 : VerifiedNonhalting4 := ⟨c3360M,
  GhostNGram.check_neverHalts c3360M c3360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3360t_closed)⟩
noncomputable def c3361M : Machine 4 := unpackMachine4 11277437217
noncomputable def c3361tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x135795e5b80026b8000000032810000f48ca04b6e0009ae00000000060000055e9180000a0026aa276e0009ae0
noncomputable def c3361tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x396e0000c269db80000c08002800050e000b57a543b8630000302b4ec04d67c6dcb01359f1318c0000c0adc30000302
noncomputable def c3361tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24428894705) c3361tll c3361tlr
noncomputable def c3361trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb6980095562db804b2d0a76e012cb42e5b804b2d0adcb0009e329da6006acab969801ab2a000b57eaca8b6e013583e
noncomputable def c3361trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2dc8000965700009abd20ed350000d2701549abf49c0550000483e5a6002555ad3b0000e6a016c9abf9aadcc0000483
noncomputable def c3361tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2708379571542) c3361trl c3361trr
noncomputable def c3361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 784234294058) c3361tl c3361tr
noncomputable def c3361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1354d5f57a40048000), (unpackWindows 14 3 5 0x396e4edc2db96e5ad3b00b6e5a73b4cb69db86e18c63180028000), c3361t⟩
theorem c3361tll_closed : every (GhostNGram.checkLocal c3361M c3361S 2) c3361tll.values = true := by
  decide +kernel
theorem c3361tlr_closed : every (GhostNGram.checkLocal c3361M c3361S 2) c3361tlr.values = true := by
  decide +kernel
theorem c3361tl_closed : every (GhostNGram.checkLocal c3361M c3361S 2) c3361tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24428894705) c3361tll c3361tlr (by decide +kernel) c3361tll_closed c3361tlr_closed
theorem c3361trl_closed : every (GhostNGram.checkLocal c3361M c3361S 2) c3361trl.values = true := by
  decide +kernel
theorem c3361trr_closed : every (GhostNGram.checkLocal c3361M c3361S 2) c3361trr.values = true := by
  decide +kernel
theorem c3361tr_closed : every (GhostNGram.checkLocal c3361M c3361S 2) c3361tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2708379571542) c3361trl c3361trr (by decide +kernel) c3361trl_closed c3361trr_closed
theorem c3361t_closed : every (GhostNGram.checkLocal c3361M c3361S 2) c3361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 784234294058) c3361tl c3361tr (by decide +kernel) c3361tl_closed c3361tr_closed
noncomputable def c3361 : VerifiedNonhalting4 := ⟨c3361M,
  GhostNGram.check_neverHalts c3361M c3361S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3361t_closed)⟩
noncomputable def c3362M : Machine 4 := unpackMachine4 11277597217
noncomputable def c3362tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf020fc43fd3008ff000c0cf00fc00f1
noncomputable def c3362tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfcfcf00fc33f0f33338fcec0cc3f3
noncomputable def c3362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c3362tl c3362tr
noncomputable def c3362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3362t⟩
theorem c3362tl_closed : every (GhostNGram.checkLocal c3362M c3362S 1) c3362tl.values = true := by
  decide +kernel
theorem c3362tr_closed : every (GhostNGram.checkLocal c3362M c3362S 1) c3362tr.values = true := by
  decide +kernel
theorem c3362t_closed : every (GhostNGram.checkLocal c3362M c3362S 1) c3362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c3362tl c3362tr (by decide +kernel) c3362tl_closed c3362tr_closed
noncomputable def c3362 : VerifiedNonhalting4 := ⟨c3362M,
  GhostNGram.check_neverHalts c3362M c3362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3362t_closed)⟩
noncomputable def c3363M : Machine 4 := unpackMachine4 11278077217
noncomputable def c3363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038f0e0ff4c023c080f10fc43f000c0cf03fc003d
noncomputable def c3363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3f3f3c03f30f03cf0f33f3b033cccc3f3
noncomputable def c3363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c3363tl c3363tr
noncomputable def c3363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3363t⟩
theorem c3363tl_closed : every (GhostNGram.checkLocal c3363M c3363S 1) c3363tl.values = true := by
  decide +kernel
theorem c3363tr_closed : every (GhostNGram.checkLocal c3363M c3363S 1) c3363tr.values = true := by
  decide +kernel
theorem c3363t_closed : every (GhostNGram.checkLocal c3363M c3363S 1) c3363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c3363tl c3363tr (by decide +kernel) c3363tl_closed c3363tr_closed
noncomputable def c3363 : VerifiedNonhalting4 := ⟨c3363M,
  GhostNGram.check_neverHalts c3363M c3363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3363t_closed)⟩
noncomputable def c3364M : Machine 4 := unpackMachine4 11278237217
noncomputable def c3364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e3c38f020ff4c020038ff003c4cf000c00f00fc03f1
noncomputable def c3364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cfcfcf00fcc3f333c3cf0333f380330ccc3f3
noncomputable def c3364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c3364tl c3364tr
noncomputable def c3364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3364t⟩
theorem c3364tl_closed : every (GhostNGram.checkLocal c3364M c3364S 1) c3364tl.values = true := by
  decide +kernel
theorem c3364tr_closed : every (GhostNGram.checkLocal c3364M c3364S 1) c3364tr.values = true := by
  decide +kernel
theorem c3364t_closed : every (GhostNGram.checkLocal c3364M c3364S 1) c3364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c3364tl c3364tr (by decide +kernel) c3364tl_closed c3364tr_closed
noncomputable def c3364 : VerifiedNonhalting4 := ⟨c3364M,
  GhostNGram.check_neverHalts c3364M c3364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3364t_closed)⟩
noncomputable def c3365M : Machine 4 := unpackMachine4 11278397217
noncomputable def c3365tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e3c38c020ff40023c08ff003c4cf000c00f00fc03f1
noncomputable def c3365tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cf003f00fcc3f0f30fcf0333f38033cccf3f3
noncomputable def c3365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c3365tl c3365tr
noncomputable def c3365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3365t⟩
theorem c3365tl_closed : every (GhostNGram.checkLocal c3365M c3365S 1) c3365tl.values = true := by
  decide +kernel
theorem c3365tr_closed : every (GhostNGram.checkLocal c3365M c3365S 1) c3365tr.values = true := by
  decide +kernel
theorem c3365t_closed : every (GhostNGram.checkLocal c3365M c3365S 1) c3365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c3365tl c3365tr (by decide +kernel) c3365tl_closed c3365tr_closed
noncomputable def c3365 : VerifiedNonhalting4 := ⟨c3365M,
  GhostNGram.check_neverHalts c3365M c3365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3365t_closed)⟩
noncomputable def c3366M : Machine 4 := unpackMachine4 11278717217
noncomputable def c3366tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff4ffd03c43f133f43f03fc0cf000c3c30f3c3ff0
noncomputable def c3366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3c3f3c03f0cf3338fce0cc8f32303b033
noncomputable def c3366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c3366tl c3366tr
noncomputable def c3366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3366t⟩
theorem c3366tl_closed : every (GhostNGram.checkLocal c3366M c3366S 1) c3366tl.values = true := by
  decide +kernel
theorem c3366tr_closed : every (GhostNGram.checkLocal c3366M c3366S 1) c3366tr.values = true := by
  decide +kernel
theorem c3366t_closed : every (GhostNGram.checkLocal c3366M c3366S 1) c3366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c3366tl c3366tr (by decide +kernel) c3366tl_closed c3366tr_closed
noncomputable def c3366 : VerifiedNonhalting4 := ⟨c3366M,
  GhostNGram.check_neverHalts c3366M c3366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3366t_closed)⟩
noncomputable def c3367M : Machine 4 := unpackMachine4 11278877217
noncomputable def c3367tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c7c3103c4cf10fc0ff000c0cf0f3c3ff0
noncomputable def c3367tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3230cbc320cc8ffd3fc7ff10ff7ffd
noncomputable def c3367tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3367tll c3367tlr
noncomputable def c3367trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfcce3f3bfce3c3bf0e303bc0e0c38cce
noncomputable def c3367trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3f00fc3cc3f3cfcf0cf
noncomputable def c3367tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c3367trl c3367trr
noncomputable def c3367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3367tl c3367tr
noncomputable def c3367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3367t⟩
theorem c3367tll_closed : every (GhostNGram.checkLocal c3367M c3367S 1) c3367tll.values = true := by
  decide +kernel
theorem c3367tlr_closed : every (GhostNGram.checkLocal c3367M c3367S 1) c3367tlr.values = true := by
  decide +kernel
theorem c3367tl_closed : every (GhostNGram.checkLocal c3367M c3367S 1) c3367tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3367tll c3367tlr (by decide +kernel) c3367tll_closed c3367tlr_closed
theorem c3367trl_closed : every (GhostNGram.checkLocal c3367M c3367S 1) c3367trl.values = true := by
  decide +kernel
theorem c3367trr_closed : every (GhostNGram.checkLocal c3367M c3367S 1) c3367trr.values = true := by
  decide +kernel
theorem c3367tr_closed : every (GhostNGram.checkLocal c3367M c3367S 1) c3367tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c3367trl c3367trr (by decide +kernel) c3367trl_closed c3367trr_closed
theorem c3367t_closed : every (GhostNGram.checkLocal c3367M c3367S 1) c3367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3367tl c3367tr (by decide +kernel) c3367tl_closed c3367tr_closed
noncomputable def c3367 : VerifiedNonhalting4 := ⟨c3367M,
  GhostNGram.check_neverHalts c3367M c3367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3367t_closed)⟩
noncomputable def c3368M : Machine 4 := unpackMachine4 11279037217
noncomputable def c3368tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff40f10fc43fd0fc0ff000c0cf0f3c3ff0
noncomputable def c3368tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff233cbcf23fc8f3230cbc320ccbf32
noncomputable def c3368tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3368tll c3368tlr
noncomputable def c3368trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033f338fceff3bf0ef03830e3c38cce
noncomputable def c3368trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3f00fc3cc3f3cfcf0cf
noncomputable def c3368tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c3368trl c3368trr
noncomputable def c3368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c3368tl c3368tr
noncomputable def c3368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3368t⟩
theorem c3368tll_closed : every (GhostNGram.checkLocal c3368M c3368S 1) c3368tll.values = true := by
  decide +kernel
theorem c3368tlr_closed : every (GhostNGram.checkLocal c3368M c3368S 1) c3368tlr.values = true := by
  decide +kernel
theorem c3368tl_closed : every (GhostNGram.checkLocal c3368M c3368S 1) c3368tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3368tll c3368tlr (by decide +kernel) c3368tll_closed c3368tlr_closed
theorem c3368trl_closed : every (GhostNGram.checkLocal c3368M c3368S 1) c3368trl.values = true := by
  decide +kernel
theorem c3368trr_closed : every (GhostNGram.checkLocal c3368M c3368S 1) c3368trr.values = true := by
  decide +kernel
theorem c3368tr_closed : every (GhostNGram.checkLocal c3368M c3368S 1) c3368tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c3368trl c3368trr (by decide +kernel) c3368trl_closed c3368trr_closed
theorem c3368t_closed : every (GhostNGram.checkLocal c3368M c3368S 1) c3368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c3368tl c3368tr (by decide +kernel) c3368tl_closed c3368tr_closed
noncomputable def c3368 : VerifiedNonhalting4 := ⟨c3368M,
  GhostNGram.check_neverHalts c3368M c3368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3368t_closed)⟩
noncomputable def c3369M : Machine 4 := unpackMachine4 11279677217
noncomputable def c3369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3230380fd0ff4c323fc00f100c0cf00fc03f1
noncomputable def c3369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3f3f3c03f30fcccf0f33338fcec0cc3f3
noncomputable def c3369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3369tl c3369tr
noncomputable def c3369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3369t⟩
theorem c3369tl_closed : every (GhostNGram.checkLocal c3369M c3369S 1) c3369tl.values = true := by
  decide +kernel
theorem c3369tr_closed : every (GhostNGram.checkLocal c3369M c3369S 1) c3369tr.values = true := by
  decide +kernel
theorem c3369t_closed : every (GhostNGram.checkLocal c3369M c3369S 1) c3369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3369tl c3369tr (by decide +kernel) c3369tl_closed c3369tr_closed
noncomputable def c3369 : VerifiedNonhalting4 := ⟨c3369M,
  GhostNGram.check_neverHalts c3369M c3369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3369t_closed)⟩
noncomputable def c3370M : Machine 4 := unpackMachine4 11279837217
noncomputable def c3370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3038f0e03c8c323cc83f20ff40f10fc43f000c0cf03fc0032
noncomputable def c3370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3c30f003f00fcc3f0f30fcf0333338fcecccf3f3
noncomputable def c3370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c3370tl c3370tr
noncomputable def c3370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3370t⟩
theorem c3370tl_closed : every (GhostNGram.checkLocal c3370M c3370S 1) c3370tl.values = true := by
  decide +kernel
theorem c3370tr_closed : every (GhostNGram.checkLocal c3370M c3370S 1) c3370tr.values = true := by
  decide +kernel
theorem c3370t_closed : every (GhostNGram.checkLocal c3370M c3370S 1) c3370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c3370tl c3370tr (by decide +kernel) c3370tl_closed c3370tr_closed
noncomputable def c3370 : VerifiedNonhalting4 := ⟨c3370M,
  GhostNGram.check_neverHalts c3370M c3370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3370t_closed)⟩
noncomputable def c3371M : Machine 4 := unpackMachine4 11279997217
noncomputable def c3371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038f0e30c83323cc80f10fc43f000c0cf03fc03fd
noncomputable def c3371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cfc03f30f033f0f30fcf3333f3b03303cf3f3
noncomputable def c3371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c3371tl c3371tr
noncomputable def c3371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3371t⟩
theorem c3371tl_closed : every (GhostNGram.checkLocal c3371M c3371S 1) c3371tl.values = true := by
  decide +kernel
theorem c3371tr_closed : every (GhostNGram.checkLocal c3371M c3371S 1) c3371tr.values = true := by
  decide +kernel
theorem c3371t_closed : every (GhostNGram.checkLocal c3371M c3371S 1) c3371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c3371tl c3371tr (by decide +kernel) c3371tl_closed c3371tr_closed
noncomputable def c3371 : VerifiedNonhalting4 := ⟨c3371M,
  GhostNGram.check_neverHalts c3371M c3371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3371t_closed)⟩
noncomputable def c3372M : Machine 4 := unpackMachine4 15116957257
noncomputable def c3372tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x55b37952ab003a6ad40003ce32810154d4b71700000003281000003cde54aab80f383c2aaf56ce0f000280079a8000000006000004de7180000a9ab66a00551d2dc5c
noncomputable def c3372tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x551d356e30154d4d5b8caab80e96c3015479bee7c055366fb9f2aaf56a5b0c0550000383000079bce0c002800050e55e0001d33557826ad4cd000b379d438000366f383
noncomputable def c3372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733455489717) c3372tl c3372tr
noncomputable def c3372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x6a6a74d6ad980f36cde79bd356d5a901d3379c0038000), (unpackWindows 4 3 5 0x2aae02a80028000), c3372t⟩
theorem c3372tl_closed : every (GhostNGram.checkLocal c3372M c3372S 2) c3372tl.values = true := by
  decide +kernel
theorem c3372tr_closed : every (GhostNGram.checkLocal c3372M c3372S 2) c3372tr.values = true := by
  decide +kernel
theorem c3372t_closed : every (GhostNGram.checkLocal c3372M c3372S 2) c3372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733455489717) c3372tl c3372tr (by decide +kernel) c3372tl_closed c3372tr_closed
noncomputable def c3372 : VerifiedNonhalting4 := ⟨c3372M,
  GhostNGram.check_neverHalts c3372M c3372S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3372t_closed)⟩
noncomputable def c3373M : Machine 4 := unpackMachine4 15116957377
noncomputable def c3373tllll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1b6d564d65644005559359591056d564d6564414a8401d95911b2a174d65e346ca8438dd78d0001564d656446ca8401d978d1b2a100001e1c00014000764a000006511c3000000000000c01b2a1000003006ca8400002031b2a164d65e34
noncomputable def c3373tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x14a84764d2191b2a11d93486414a840007219056db8dd359486db6e374d6521b2a10001c86400016374d652052a174d6564400002374d652056d574d6564400055d3595910015574d656446db55d3595910015b8dd35948
noncomputable def c3373tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 90853134980676) c3373tllll c3373tlllr
noncomputable def c3373tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x14a0073599015b2800cd6641b6ca0033599015b28000d6641b2a10038de746ca8400035a31b6ca000359906db6c38dd39b0015b0e374e6c15b6c38dd39b1b2a18dd348646ca84d64d219052a18dd348640001438dd39b052a10038de74
noncomputable def c3373tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x528d64d664056ca3593599000000d64d664056ca1d9359906db28764d66400005359359906db29d34d6640014a74d3599015b29d34d664056ca64d359906db2801cd6640014a64d359906db29934d6640014a1d935990
noncomputable def c3373tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 95425590942096) c3373tllrl c3373tllrr
noncomputable def c3373tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 90852342057060) c3373tlll c3373tllr
noncomputable def c3373tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x74d651150000001d94454000064d65115000019359140400000000c5010000111c31404000074d6450115b2838cd6641b6ca8dd359900052838cd6641b6db359359900056cd64d664056db3593599015b2a374d6641b6ca0e335990
noncomputable def c3373tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x6db6cd3596ca4000564d65b290056cd3596ca5b6db1cd65b2900014d3596ca456db34d65b290056c73596ca5b6db0cd65b290001473596ca4015b0cd65b2915b6c03596ca5b6db00d65b2915b6c33596ca456db1cd65b29
noncomputable def c3373tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1490367699753) c3373tlrll c3373tlrlr
noncomputable def c3373tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x6db6d935945b4000574d6516d0056d935945b5b6db8cd65b2900015935945b456db64d6516d0056e33596ca5b6db74d65b290001633596ca4015b74d65b2915b6d93596ca5b6db64d65b2915b6dd3596ca456db8cd65b29
noncomputable def c3373tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x15b6c000d2999b6db00034a6615b6cd656915800053595a4560056cd6569159b6db3595a45600002374e4858000500000a0e000159447283856ca0000e38515b6dd35945b5b6db74d6516d6db2800038e1400003595a456
noncomputable def c3373tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1492313854317) c3373tlrrl c3373tlrrr
noncomputable def c3373tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1492045421353) c3373tlrl c3373tlrr
noncomputable def c3373tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 482454575208848) c3373tll c3373tlr
noncomputable def c3373trlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x535934a6615b6c764d2999b6db1d934a6600014764d299856db74d34a666db6dd34d2998015b1d934a666db6d934d2998015b64d34a6615b6d934d299856db00734a666db6c00cd2998015b00734a666db6c01cd2998015b74d34a66
noncomputable def c3373trllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x15b2800089219b6ca0002248615b6e374e49b800058dd3926e0056e374e49b9b6db8dd3926e15b6c38cd2999b6db8dd34a660056c38cd299800058dd34a6615b6cd64d2999b6db35934a6615b6e374d2999b6db0e334a66
noncomputable def c3373trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1491252496998) c3373trlll c3373trllr
noncomputable def c3373trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x56ca1d97a48615b28001e9219b6ca0007a486005287656921856ca0035a4866db2800d69218014a3595a48615b29d3489219b6ca64d2248600529d3489218014a64d2248615b2801c89219b6ca0072248615b2993489219b6ca74d22486
noncomputable def c3373trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x528d651847db2a400000d2300000d651545c00001d94470300000d6511c0c014a1d94611f6db2838de9218014a0e37a48615b2838de921856ca8dd7a48615b28d65e9219b6ca3597a4866db2a375e9218014a00000703
noncomputable def c3373trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 482454172836998) c3373trlrl c3373trlrr
noncomputable def c3373trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1417346688134) c3373trll c3373trlr
noncomputable def c3373trrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x56ca1d93613715b28000784ddb6ca0001e1376db28000084dc56db0038dd2b6db6c00e374adb6ca0000e1376ca92374d348db2a435934d2314a92374d348db2a41d934d236ca900007348c52a41d934d2314a90d64d348c015b0038dd2b
noncomputable def c3373trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x6db29d35984dc014a0e37613700529d35984dc56ca64d661376db29935984dc56ca74d661376db2801d984dc014a0076613715b2801d984dc56ca8dd3613715b28d64d84ddb6ca359361376db2a374d84dc014a64d66137
noncomputable def c3373trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 482454172557623) c3373trrll c3373trrlr
noncomputable def c3373trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x6db919359356c002474d64d5b14a919359356c002464d64d5b005919359356c56e464d64d5b6ca900003356c56d20e374d3b6db4838dd34ec00120e374d3b15b2800e384ddb6ca0038e1370054838dd34ec52a400764d5b
noncomputable def c3373trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x14a9000e335edb2a40038cd7b6ca91d35935edb2a400764d7b6ca91935935edb2a40e374d7b6db6cd65155bc015b3594556f15b6cd65155bdb6e474d64d5b14a91d359356c56e474d64d5b00014d65155bdb2a400000d7b
noncomputable def c3373trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1530968558939) c3373trrrl c3373trrrr
noncomputable def c3373trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 482453914870071) c3373trrl c3373trrr
noncomputable def c3373tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 90864328232227) c3373trl c3373trr
noncomputable def c3373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 95498601187942) c3373tl c3373tr
noncomputable def c3373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 20 3 6 0x38c38dd74d65935900764d6511d94438cd8dd34d64d1d935d34d64d3401cd00334000d6511c00070000c0000), (unpackWindows 8 3 6 0x6db6c56db0056db6ca15b28014a000140000), c3373t⟩
theorem c3373tllll_closed : every (GhostNGram.checkLocal c3373M c3373S 2) c3373tllll.values = true := by
  decide +kernel
theorem c3373tlllr_closed : every (GhostNGram.checkLocal c3373M c3373S 2) c3373tlllr.values = true := by
  decide +kernel
theorem c3373tlll_closed : every (GhostNGram.checkLocal c3373M c3373S 2) c3373tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 90853134980676) c3373tllll c3373tlllr (by decide +kernel) c3373tllll_closed c3373tlllr_closed
theorem c3373tllrl_closed : every (GhostNGram.checkLocal c3373M c3373S 2) c3373tllrl.values = true := by
  decide +kernel
theorem c3373tllrr_closed : every (GhostNGram.checkLocal c3373M c3373S 2) c3373tllrr.values = true := by
  decide +kernel
theorem c3373tllr_closed : every (GhostNGram.checkLocal c3373M c3373S 2) c3373tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 95425590942096) c3373tllrl c3373tllrr (by decide +kernel) c3373tllrl_closed c3373tllrr_closed
theorem c3373tll_closed : every (GhostNGram.checkLocal c3373M c3373S 2) c3373tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 90852342057060) c3373tlll c3373tllr (by decide +kernel) c3373tlll_closed c3373tllr_closed
theorem c3373tlrll_closed : every (GhostNGram.checkLocal c3373M c3373S 2) c3373tlrll.values = true := by
  decide +kernel
theorem c3373tlrlr_closed : every (GhostNGram.checkLocal c3373M c3373S 2) c3373tlrlr.values = true := by
  decide +kernel
theorem c3373tlrl_closed : every (GhostNGram.checkLocal c3373M c3373S 2) c3373tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1490367699753) c3373tlrll c3373tlrlr (by decide +kernel) c3373tlrll_closed c3373tlrlr_closed
theorem c3373tlrrl_closed : every (GhostNGram.checkLocal c3373M c3373S 2) c3373tlrrl.values = true := by
  decide +kernel
theorem c3373tlrrr_closed : every (GhostNGram.checkLocal c3373M c3373S 2) c3373tlrrr.values = true := by
  decide +kernel
theorem c3373tlrr_closed : every (GhostNGram.checkLocal c3373M c3373S 2) c3373tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1492313854317) c3373tlrrl c3373tlrrr (by decide +kernel) c3373tlrrl_closed c3373tlrrr_closed
theorem c3373tlr_closed : every (GhostNGram.checkLocal c3373M c3373S 2) c3373tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1492045421353) c3373tlrl c3373tlrr (by decide +kernel) c3373tlrl_closed c3373tlrr_closed
theorem c3373tl_closed : every (GhostNGram.checkLocal c3373M c3373S 2) c3373tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 482454575208848) c3373tll c3373tlr (by decide +kernel) c3373tll_closed c3373tlr_closed
theorem c3373trlll_closed : every (GhostNGram.checkLocal c3373M c3373S 2) c3373trlll.values = true := by
  decide +kernel
theorem c3373trllr_closed : every (GhostNGram.checkLocal c3373M c3373S 2) c3373trllr.values = true := by
  decide +kernel
theorem c3373trll_closed : every (GhostNGram.checkLocal c3373M c3373S 2) c3373trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1491252496998) c3373trlll c3373trllr (by decide +kernel) c3373trlll_closed c3373trllr_closed
theorem c3373trlrl_closed : every (GhostNGram.checkLocal c3373M c3373S 2) c3373trlrl.values = true := by
  decide +kernel
theorem c3373trlrr_closed : every (GhostNGram.checkLocal c3373M c3373S 2) c3373trlrr.values = true := by
  decide +kernel
theorem c3373trlr_closed : every (GhostNGram.checkLocal c3373M c3373S 2) c3373trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 482454172836998) c3373trlrl c3373trlrr (by decide +kernel) c3373trlrl_closed c3373trlrr_closed
theorem c3373trl_closed : every (GhostNGram.checkLocal c3373M c3373S 2) c3373trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1417346688134) c3373trll c3373trlr (by decide +kernel) c3373trll_closed c3373trlr_closed
theorem c3373trrll_closed : every (GhostNGram.checkLocal c3373M c3373S 2) c3373trrll.values = true := by
  decide +kernel
theorem c3373trrlr_closed : every (GhostNGram.checkLocal c3373M c3373S 2) c3373trrlr.values = true := by
  decide +kernel
theorem c3373trrl_closed : every (GhostNGram.checkLocal c3373M c3373S 2) c3373trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 482454172557623) c3373trrll c3373trrlr (by decide +kernel) c3373trrll_closed c3373trrlr_closed
theorem c3373trrrl_closed : every (GhostNGram.checkLocal c3373M c3373S 2) c3373trrrl.values = true := by
  decide +kernel
theorem c3373trrrr_closed : every (GhostNGram.checkLocal c3373M c3373S 2) c3373trrrr.values = true := by
  decide +kernel
theorem c3373trrr_closed : every (GhostNGram.checkLocal c3373M c3373S 2) c3373trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1530968558939) c3373trrrl c3373trrrr (by decide +kernel) c3373trrrl_closed c3373trrrr_closed
theorem c3373trr_closed : every (GhostNGram.checkLocal c3373M c3373S 2) c3373trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 482453914870071) c3373trrl c3373trrr (by decide +kernel) c3373trrl_closed c3373trrr_closed
theorem c3373tr_closed : every (GhostNGram.checkLocal c3373M c3373S 2) c3373tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 90864328232227) c3373trl c3373trr (by decide +kernel) c3373trl_closed c3373trr_closed
theorem c3373t_closed : every (GhostNGram.checkLocal c3373M c3373S 2) c3373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 95498601187942) c3373tl c3373tr (by decide +kernel) c3373tl_closed c3373tr_closed
noncomputable def c3373 : VerifiedNonhalting4 := ⟨c3373M,
  GhostNGram.check_neverHalts c3373M c3373S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3373t_closed)⟩
noncomputable def c3374M : Machine 4 := unpackMachine4 15116957577
noncomputable def c3374tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1543ede7e0aad80f38bc579a001d332aad80038f4579a0001233de68000c9c00000000603de680001800001379c60000280079a8
noncomputable def c3374tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3ce328157bc3ede7e3def0fb79f80000000ca04aaf0fb79f855543ede7e2b550fb79f8f5543ede7e2aaf0fb79f8
noncomputable def c3374tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 778747738616) c3374tlll c3374tllr
noncomputable def c3374tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15eaf6f3aa9556bdbceaa6b5af6f3aa9f56bdbceaa6aaaf6f3aa9000bdbceaa405af6f3aa92aabdbceaa4b5af6f3aa9
noncomputable def c3374tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2aaf76f3af9ad55dbcebe7d5576f3af92abddbcebe4b5576f3af957bc000fad7def0003eb50155dbcebe555576f3af9
noncomputable def c3374tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4254960925353) c3374tlrl c3374tlrr
noncomputable def c3374tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 997269) c3374tll c3374tlr
noncomputable def c3374trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3def0019f362abc03a7cdaaaf00e9f3657bc0067cd8aaf0009f36f7bddbcebe4002800050e000b379d43aaaf0009f36
noncomputable def c3374trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb550071f6ef56a3edd5395ea8fb754ef7aa3edd53955a8fb754e2aaa3edd53aaaa8fb754e2d6a3edd53ab5a8fb754e
noncomputable def c3374trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24309888334) c3374trll c3374trlr
noncomputable def c3374trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2aaf00036c7015479bf67d5ef00006a757bc001da9c0550000383ad5401c7dbbd550071f6e015479c7db80001e6f383
noncomputable def c3374trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3def007dbfb2abc01f6feeaaf007dbfb57bc01f6fefd55007dddf2d5401f777d555007dddfad5401f777fdef00006e7
noncomputable def c3374trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 734171969223) c3374trrl c3374trrr
noncomputable def c3374tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1465926492014) c3374trl c3374trr
noncomputable def c3374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1507389815545) c3374tl c3374tr
noncomputable def c3374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xfa3edc0799e6f9bce001c0018000), (unpackWindows 20 3 5 0xf7bcaf7aaaf155ef7aaaf57d5ad6b5556a5ad6aaa9555016beaaab552aaa2d5402a80028000), c3374t⟩
theorem c3374tlll_closed : every (GhostNGram.checkLocal c3374M c3374S 2) c3374tlll.values = true := by
  decide +kernel
theorem c3374tllr_closed : every (GhostNGram.checkLocal c3374M c3374S 2) c3374tllr.values = true := by
  decide +kernel
theorem c3374tll_closed : every (GhostNGram.checkLocal c3374M c3374S 2) c3374tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 778747738616) c3374tlll c3374tllr (by decide +kernel) c3374tlll_closed c3374tllr_closed
theorem c3374tlrl_closed : every (GhostNGram.checkLocal c3374M c3374S 2) c3374tlrl.values = true := by
  decide +kernel
theorem c3374tlrr_closed : every (GhostNGram.checkLocal c3374M c3374S 2) c3374tlrr.values = true := by
  decide +kernel
theorem c3374tlr_closed : every (GhostNGram.checkLocal c3374M c3374S 2) c3374tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4254960925353) c3374tlrl c3374tlrr (by decide +kernel) c3374tlrl_closed c3374tlrr_closed
theorem c3374tl_closed : every (GhostNGram.checkLocal c3374M c3374S 2) c3374tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 997269) c3374tll c3374tlr (by decide +kernel) c3374tll_closed c3374tlr_closed
theorem c3374trll_closed : every (GhostNGram.checkLocal c3374M c3374S 2) c3374trll.values = true := by
  decide +kernel
theorem c3374trlr_closed : every (GhostNGram.checkLocal c3374M c3374S 2) c3374trlr.values = true := by
  decide +kernel
theorem c3374trl_closed : every (GhostNGram.checkLocal c3374M c3374S 2) c3374trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24309888334) c3374trll c3374trlr (by decide +kernel) c3374trll_closed c3374trlr_closed
theorem c3374trrl_closed : every (GhostNGram.checkLocal c3374M c3374S 2) c3374trrl.values = true := by
  decide +kernel
theorem c3374trrr_closed : every (GhostNGram.checkLocal c3374M c3374S 2) c3374trrr.values = true := by
  decide +kernel
theorem c3374trr_closed : every (GhostNGram.checkLocal c3374M c3374S 2) c3374trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 734171969223) c3374trrl c3374trrr (by decide +kernel) c3374trrl_closed c3374trrr_closed
theorem c3374tr_closed : every (GhostNGram.checkLocal c3374M c3374S 2) c3374tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1465926492014) c3374trl c3374trr (by decide +kernel) c3374trl_closed c3374trr_closed
theorem c3374t_closed : every (GhostNGram.checkLocal c3374M c3374S 2) c3374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1507389815545) c3374tl c3374tr (by decide +kernel) c3374tl_closed c3374tr_closed
noncomputable def c3374 : VerifiedNonhalting4 := ⟨c3374M,
  GhostNGram.check_neverHalts c3374M c3374S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3374t_closed)⟩
noncomputable def c3375M : Machine 4 := unpackMachine4 16396957217
noncomputable def c3375tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333fdcc0f730fd00ff400f1000c030f003fc00ff1
noncomputable def c3375tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffcc0ff30ffcc0330c03833ce0ff380ff3
noncomputable def c3375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212989) c3375tl c3375tr
noncomputable def c3375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c3375t⟩
theorem c3375tl_closed : every (GhostNGram.checkLocal c3375M c3375S 2) c3375tl.values = true := by
  decide +kernel
theorem c3375tr_closed : every (GhostNGram.checkLocal c3375M c3375S 2) c3375tr.values = true := by
  decide +kernel
theorem c3375t_closed : every (GhostNGram.checkLocal c3375M c3375S 2) c3375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212989) c3375tl c3375tr (by decide +kernel) c3375tl_closed c3375tr_closed
noncomputable def c3375 : VerifiedNonhalting4 := ⟨c3375M,
  GhostNGram.check_neverHalts c3375M c3375S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3375t_closed)⟩
noncomputable def c3376M : Machine 4 := unpackMachine4 17676957237
noncomputable def c3376tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x52a41db9de745884400076ca0a91e6d54cf5891e58000721b1e58800001e1c0000000000c01621e0000030000001b5470c0000050001db28
noncomputable def c3376tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1e5880076d5450000151c3140400000076d5152a36001db9cd4a91e0076d69c8d83400076e00014a6e77648c91129b9dd923000000000c501
noncomputable def c3376tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 301971059367540) c3376tll c3376tlr
noncomputable def c3376trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x112a30076d8568d83400008078a9116d54ca3e14a8c01db6159621100000a0e14a9154cf45e512a45533d179000140000283800056d51ca0e
noncomputable def c3376trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xa8d80001cd6f9112876d58d3c52a31db9dd6344a8c76e7758c014a1db5631f2112800001c0d8360000007030000076d51c0e47961db55323
noncomputable def c3376tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1417339209475) c3376trl c3376trr
noncomputable def c3376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 533847255077241) c3376tl c3376tr
noncomputable def c3376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0x76e70076c76d56d54db5470001c0000), (unpackWindows 15 3 6 0x112a414a9112a314a8ca91e2a36247962a44562118d836444a00529e588000140000), c3376t⟩
theorem c3376tll_closed : every (GhostNGram.checkLocal c3376M c3376S 2) c3376tll.values = true := by
  decide +kernel
theorem c3376tlr_closed : every (GhostNGram.checkLocal c3376M c3376S 2) c3376tlr.values = true := by
  decide +kernel
theorem c3376tl_closed : every (GhostNGram.checkLocal c3376M c3376S 2) c3376tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 301971059367540) c3376tll c3376tlr (by decide +kernel) c3376tll_closed c3376tlr_closed
theorem c3376trl_closed : every (GhostNGram.checkLocal c3376M c3376S 2) c3376trl.values = true := by
  decide +kernel
theorem c3376trr_closed : every (GhostNGram.checkLocal c3376M c3376S 2) c3376trr.values = true := by
  decide +kernel
theorem c3376tr_closed : every (GhostNGram.checkLocal c3376M c3376S 2) c3376tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1417339209475) c3376trl c3376trr (by decide +kernel) c3376trl_closed c3376trr_closed
theorem c3376t_closed : every (GhostNGram.checkLocal c3376M c3376S 2) c3376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 533847255077241) c3376tl c3376tr (by decide +kernel) c3376tl_closed c3376tr_closed
noncomputable def c3376 : VerifiedNonhalting4 := ⟨c3376M,
  GhostNGram.check_neverHalts c3376M c3376S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3376t_closed)⟩
noncomputable def c3377M : Machine 4 := unpackMachine4 17676957257
noncomputable def c3377tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x3140400003c70c5014d02e164d55a1d40b8593556800521585779d102da5615de4c4d02c000755a000050001d5200000000000c00000054f1c30000016164d5481d40b0001d568
noncomputable def c3377tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x1553c72039340b00001a1e14878d5616574b69e3558595d0001400002038875064d5612d148787561657487500075612d0000193553c55a4d00075612d69341935584b4b69e1d58595d
noncomputable def c3377tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 7687957) c3377tll c3377tlr
noncomputable def c3377trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x520754f747c01483553dd1f40b6800001c0c00001d53c70300000d54f1c0cb693007550862da4d93554218521d0075503e4d02d585968d9d40b56165a3614875935540f8014800000703
noncomputable def c3377trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x14856164d7b40b69585935ec875085934b5740b6875614d9d02da355853676934000072d5c87500001cb571487475615d0cb6933558574314874d5615d0da4d085934b57
noncomputable def c3377tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 200742968776515) c3377trl c3377trr
noncomputable def c3377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 514618686446110) c3377tl c3377tr
noncomputable def c3377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 6 0xd5611d585585964d5401d53553c754f8593553c70001c0000), (unpackWindows 10 3 6 0x1487502da2da4c875069341d40b4d02c0148000140000), c3377t⟩
theorem c3377tll_closed : every (GhostNGram.checkLocal c3377M c3377S 2) c3377tll.values = true := by
  decide +kernel
theorem c3377tlr_closed : every (GhostNGram.checkLocal c3377M c3377S 2) c3377tlr.values = true := by
  decide +kernel
theorem c3377tl_closed : every (GhostNGram.checkLocal c3377M c3377S 2) c3377tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 7687957) c3377tll c3377tlr (by decide +kernel) c3377tll_closed c3377tlr_closed
theorem c3377trl_closed : every (GhostNGram.checkLocal c3377M c3377S 2) c3377trl.values = true := by
  decide +kernel
theorem c3377trr_closed : every (GhostNGram.checkLocal c3377M c3377S 2) c3377trr.values = true := by
  decide +kernel
theorem c3377tr_closed : every (GhostNGram.checkLocal c3377M c3377S 2) c3377tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 200742968776515) c3377trl c3377trr (by decide +kernel) c3377trl_closed c3377trr_closed
theorem c3377t_closed : every (GhostNGram.checkLocal c3377M c3377S 2) c3377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 514618686446110) c3377tl c3377tr (by decide +kernel) c3377tl_closed c3377tr_closed
noncomputable def c3377 : VerifiedNonhalting4 := ⟨c3377M,
  GhostNGram.check_neverHalts c3377M c3377S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3377t_closed)⟩
noncomputable def c3378M : Machine 4 := unpackMachine4 17676957297
noncomputable def c3378tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2c5a740ec5dc03c76b4002800040e000003c5a5400000032810000d38ca0517700f1dad46311dcf1700544773c5c2a311dcf17000280078a00000000060000045a7180bb96001e34318c4773c5c
noncomputable def c3378tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x318c1e3bbcf2a3078eef3d18c1e3bbcf45dc001d71d18b9e3b9bbc62e78ee6ef17700075c7015078b6e7dcba0000383000078b4e0f18b80f176e2a2e03c5cd918b80f176e01500000e0ca8b9e3b9bb
noncomputable def c3378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3222701869598) c3378tl c3378tr
noncomputable def c3378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xf1d80f13c5b169c0038000), (unpackWindows 12 3 5 0xc6308c60a8c6317462e545f17722eebb9602a00028000), c3378t⟩
theorem c3378tl_closed : every (GhostNGram.checkLocal c3378M c3378S 2) c3378tl.values = true := by
  decide +kernel
theorem c3378tr_closed : every (GhostNGram.checkLocal c3378M c3378S 2) c3378tr.values = true := by
  decide +kernel
theorem c3378t_closed : every (GhostNGram.checkLocal c3378M c3378S 2) c3378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3222701869598) c3378tl c3378tr (by decide +kernel) c3378tl_closed c3378tr_closed
noncomputable def c3378 : VerifiedNonhalting4 := ⟨c3378M,
  GhostNGram.check_neverHalts c3378M c3378S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3378t_closed)⟩
noncomputable def c3379M : Machine 4 := unpackMachine4 17676957497
noncomputable def c3379tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2c5a740ecddc03c76b4002800040e000003c5a5400000032810000d38ca0517700f1dad46731dcf3700544773cdc2a331dcf37000280078a00000000060000045a7180bb96001e34339cc773cdc
noncomputable def c3379tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x339c9e3bbcf2a3278eef3d19c9e3bbcf45dc001d71d19b9e3b9bbce6e78ee6ef37700075c7015078b6e7dcba0000383000078b4e0f39b80f176e2a2e03c5cd919b80f176e01500000e0ca8b9e3b9bb
noncomputable def c3379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3222701869598) c3379tl c3379tr
noncomputable def c3379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xf1d80f13c5b169c0038000), (unpackWindows 12 3 5 0xce728ce4a8ce737466e545f37722eebb9602a00028000), c3379t⟩
theorem c3379tl_closed : every (GhostNGram.checkLocal c3379M c3379S 2) c3379tl.values = true := by
  decide +kernel
theorem c3379tr_closed : every (GhostNGram.checkLocal c3379M c3379S 2) c3379tr.values = true := by
  decide +kernel
theorem c3379t_closed : every (GhostNGram.checkLocal c3379M c3379S 2) c3379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3222701869598) c3379tl c3379tr (by decide +kernel) c3379tl_closed c3379tr_closed
noncomputable def c3379 : VerifiedNonhalting4 := ⟨c3379M,
  GhostNGram.check_neverHalts c3379M c3379S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3379t_closed)⟩
noncomputable def c3380M : Machine 4 := unpackMachine4 17676957537
noncomputable def c3380tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf38ca040544fb5de482d93ed77900000003281000bdaee683305f6bb9b0000000006000004de7180000a001e68330580079d8
noncomputable def c3380tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa8c80f383e000a0001038002cde740ecc160002c791985773ead00015dcde5519800f3ead666003cfab59985773ead
noncomputable def c3380tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 997269) c3380tll c3380tlr
noncomputable def c3380trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x546e6fc9f000079bce0c0006e6f383015079bf27c0540000383cc173ed59b96cc80f38765b335dce1da0bb0000383
noncomputable def c3380trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20b66e7dcd74661daed73d99876bb5cf82d879f735d19800075cf5b3279f6b0ca8cee7dac35b33b9f6b0d99800075cf
noncomputable def c3380tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724941920963) c3380trl c3380trr
noncomputable def c3380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 725001648190) c3380tl c3380tr
noncomputable def c3380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1b9f4f3ef6bb9f6b5dcc079ee6f3cdf379c0038000), (unpackWindows 9 3 5 0x2d992a32ccc1198416ccc1602a00028000), c3380t⟩
theorem c3380tll_closed : every (GhostNGram.checkLocal c3380M c3380S 2) c3380tll.values = true := by
  decide +kernel
theorem c3380tlr_closed : every (GhostNGram.checkLocal c3380M c3380S 2) c3380tlr.values = true := by
  decide +kernel
theorem c3380tl_closed : every (GhostNGram.checkLocal c3380M c3380S 2) c3380tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 997269) c3380tll c3380tlr (by decide +kernel) c3380tll_closed c3380tlr_closed
theorem c3380trl_closed : every (GhostNGram.checkLocal c3380M c3380S 2) c3380trl.values = true := by
  decide +kernel
theorem c3380trr_closed : every (GhostNGram.checkLocal c3380M c3380S 2) c3380trr.values = true := by
  decide +kernel
theorem c3380tr_closed : every (GhostNGram.checkLocal c3380M c3380S 2) c3380tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724941920963) c3380trl c3380trr (by decide +kernel) c3380trl_closed c3380trr_closed
theorem c3380t_closed : every (GhostNGram.checkLocal c3380M c3380S 2) c3380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 725001648190) c3380tl c3380tr (by decide +kernel) c3380tl_closed c3380tr_closed
noncomputable def c3380 : VerifiedNonhalting4 := ⟨c3380M,
  GhostNGram.check_neverHalts c3380M c3380S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3380t_closed)⟩
noncomputable def c3381M : Machine 4 := unpackMachine4 17676957557
noncomputable def c3381tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca04b564ff7eecad593fdfbb370580079e0000000006000004de7180000a001e6800544ff7eec
noncomputable def c3381tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa0001038b5afefdab1ad6bfbf6ac59b800f3fad000003cde54002fefdaa146e003cfeb405afefdab1
noncomputable def c3381tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 63844993) c3381tll c3381tlr
noncomputable def c3381tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xad5879ff77d9b800075cf2d5879ff77eacd9e7fbc3015079bf67ca8d9e7fbc346e0001d73e0bc0000383ab3603ce1f805400003832d6b3fdd9db7058000c1e2a3603ce0f805acff7676ad6b3fdd9d80001e6f383
noncomputable def c3381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 752776206) c3381tl c3381tr
noncomputable def c3381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x79fe7fb80f33cdf379c0038000), (unpackWindows 13 3 5 0x559b2a375ad4b5a80b566e08dc2b5616acdc1602a00028000), c3381t⟩
theorem c3381tll_closed : every (GhostNGram.checkLocal c3381M c3381S 2) c3381tll.values = true := by
  decide +kernel
theorem c3381tlr_closed : every (GhostNGram.checkLocal c3381M c3381S 2) c3381tlr.values = true := by
  decide +kernel
theorem c3381tl_closed : every (GhostNGram.checkLocal c3381M c3381S 2) c3381tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 63844993) c3381tll c3381tlr (by decide +kernel) c3381tll_closed c3381tlr_closed
theorem c3381tr_closed : every (GhostNGram.checkLocal c3381M c3381S 2) c3381tr.values = true := by
  decide +kernel
theorem c3381t_closed : every (GhostNGram.checkLocal c3381M c3381S 2) c3381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 752776206) c3381tl c3381tr (by decide +kernel) c3381tl_closed c3381tr_closed
noncomputable def c3381 : VerifiedNonhalting4 := ⟨c3381M,
  GhostNGram.check_neverHalts c3381M c3381S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3381t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170
