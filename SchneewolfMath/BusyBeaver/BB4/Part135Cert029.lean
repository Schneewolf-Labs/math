import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part135
noncomputable def c3455M : Machine 4 := unpackMachine4 2433915297
noncomputable def c3455tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1f690071abdb494000f0c4f690071abd0000000c804ef78e35b6c7bde38d6db00000071a9db49e000e380f6900035447da4000d5100038003890000000006024a60000180000e38d6c900778e35b6c
noncomputable def c3455tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1efb007195701ec01c655cefb00719573bec38d772ed25000060f01ec38d772defb0e35dcb7bdf1aedf68077c6bb7da3bdf1aedf69f6900787aa00011aa4e08f6900787aa000f1aedf680000e35483
noncomputable def c3455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c3455tl c3455tr
noncomputable def c3455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6a01c40018000), (unpackWindows 11 3 5 0xf7d8efb00f67da47b49ef79def01df69280038000), c3455t⟩
theorem c3455tl_closed : every (GhostNGram.checkLocal c3455M c3455S 2) c3455tl.values = true := by
  decide +kernel
theorem c3455tr_closed : every (GhostNGram.checkLocal c3455M c3455S 2) c3455tr.values = true := by
  decide +kernel
theorem c3455t_closed : every (GhostNGram.checkLocal c3455M c3455S 2) c3455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c3455tl c3455tr (by decide +kernel) c3455tl_closed c3455tr_closed
noncomputable def c3455 : VerifiedNonhalting4 := ⟨c3455M,
  GhostNGram.check_neverHalts c3455M c3455S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3455t_closed)⟩
noncomputable def c3456M : Machine 4 := unpackMachine4 8833915297
noncomputable def c3456tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304ccc3f30cf000c0c303cc0ff0
noncomputable def c3456tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f30fc33c3f30ff43320fcb00f
noncomputable def c3456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3456tl c3456tr
noncomputable def c3456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3456t⟩
theorem c3456tl_closed : every (GhostNGram.checkLocal c3456M c3456S 1) c3456tl.values = true := by
  decide +kernel
theorem c3456tr_closed : every (GhostNGram.checkLocal c3456M c3456S 1) c3456tr.values = true := by
  decide +kernel
theorem c3456t_closed : every (GhostNGram.checkLocal c3456M c3456S 1) c3456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3456tl c3456tr (by decide +kernel) c3456tl_closed c3456tr_closed
noncomputable def c3456 : VerifiedNonhalting4 := ⟨c3456M,
  GhostNGram.check_neverHalts c3456M c3456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3456t_closed)⟩
noncomputable def c3457M : Machine 4 := unpackMachine4 11393915297
noncomputable def c3457tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4ccc3f300c1f3c0ff000c3c3033c3ff0
noncomputable def c3457tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fc33c3cf3cc83f23ff4c320cc83f3
noncomputable def c3457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3457tl c3457tr
noncomputable def c3457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3457t⟩
theorem c3457tl_closed : every (GhostNGram.checkLocal c3457M c3457S 1) c3457tl.values = true := by
  decide +kernel
theorem c3457tr_closed : every (GhostNGram.checkLocal c3457M c3457S 1) c3457tr.values = true := by
  decide +kernel
theorem c3457t_closed : every (GhostNGram.checkLocal c3457M c3457S 1) c3457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3457tl c3457tr (by decide +kernel) c3457tl_closed c3457tr_closed
noncomputable def c3457 : VerifiedNonhalting4 := ⟨c3457M,
  GhostNGram.check_neverHalts c3457M c3457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3457t_closed)⟩
noncomputable def c3458M : Machine 4 := unpackMachine4 16513915297
noncomputable def c3458t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33ffcc0ff30ffc0ff2cfff4033203fcc03fdcc0f730fd0ff3000300c3c033cc0030733fd
noncomputable def c3458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c3458t⟩
theorem c3458t_closed : every (GhostNGram.checkLocal c3458M c3458S 2) c3458t.values = true := by
  decide +kernel
noncomputable def c3458 : VerifiedNonhalting4 := ⟨c3458M,
  GhostNGram.check_neverHalts c3458M c3458S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3458t_closed)⟩
noncomputable def c3459M : Machine 4 := unpackMachine4 21633915297
noncomputable def c3459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcffc3f30cc83f2c0fcfcc0304ff000c0cf033303fd
noncomputable def c3459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3459t⟩
theorem c3459t_closed : every (GhostNGram.checkLocal c3459M c3459S 1) c3459t.values = true := by
  decide +kernel
noncomputable def c3459 : VerifiedNonhalting4 := ⟨c3459M,
  GhostNGram.check_neverHalts c3459M c3459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3459t_closed)⟩
noncomputable def c3460M : Machine 4 := unpackMachine4 2433915437
noncomputable def c3460tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbcdc000e6d0f7980035c4000e38d6e91ce700039b49b9c000e6d1ce9800058c9ba60001631d358000180000000006026b58000180bcd600016300038003890
noncomputable def c3460tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9b9c01b5d3ef37006d74f000038d520cf79806d72f739c01b5d3e6e980036ad00000190e0af3580036ad0000000c8040000071a9d73a6000dab400046a9382
noncomputable def c3460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33152244180) c3460tl c3460tr
noncomputable def c3460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6a01c40018000), (unpackWindows 10 3 5 0x7b9ef39ba6e74ef374dce739d79ac0038000), c3460t⟩
theorem c3460tl_closed : every (GhostNGram.checkLocal c3460M c3460S 2) c3460tl.values = true := by
  decide +kernel
theorem c3460tr_closed : every (GhostNGram.checkLocal c3460M c3460S 2) c3460tr.values = true := by
  decide +kernel
theorem c3460t_closed : every (GhostNGram.checkLocal c3460M c3460S 2) c3460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33152244180) c3460tl c3460tr (by decide +kernel) c3460tl_closed c3460tr_closed
noncomputable def c3460 : VerifiedNonhalting4 := ⟨c3460M,
  GhostNGram.check_neverHalts c3460M c3460S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3460t_closed)⟩
noncomputable def c3461M : Machine 4 := unpackMachine4 6273915437
noncomputable def c3461tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x356f80037f5ed56000deb616f80037f50000000c804fda80035cc01fa01ceb900000073c9dd5be0003a90003800399085be0003a92dfe800018000000000602ab58000180ed5600016300038e79ea4
noncomputable def c3461tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xac2c01bf5fedab006fd7f85b4000ecfcfda806f82fed60000ecff56d0003b3fac2c000183f5660000483000039e520edab0009fb200013ca4e0ab0b0009fb28598000120edab000060f
noncomputable def c3461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c3461tl c3461tr
noncomputable def c3461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1cf201cc0018000), (unpackWindows 12 3 5 0xd5bf0b7c07eeada85b56d5ab0b1fb5ed61daac0038000), c3461t⟩
theorem c3461tl_closed : every (GhostNGram.checkLocal c3461M c3461S 2) c3461tl.values = true := by
  decide +kernel
theorem c3461tr_closed : every (GhostNGram.checkLocal c3461M c3461S 2) c3461tr.values = true := by
  decide +kernel
theorem c3461t_closed : every (GhostNGram.checkLocal c3461M c3461S 2) c3461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c3461tl c3461tr (by decide +kernel) c3461tl_closed c3461tr_closed
noncomputable def c3461 : VerifiedNonhalting4 := ⟨c3461M,
  GhostNGram.check_neverHalts c3461M c3461S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3461t_closed)⟩
noncomputable def c3462M : Machine 4 := unpackMachine4 8833915437
noncomputable def c3462tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f3cfc3cf3c3c0cf3f3c3fc0cf0f3c033000c3c30fcc3ff0
noncomputable def c3462tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3f30cc83f20f3c3fd3ff4cfdfff00c1f3f7ffd
noncomputable def c3462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c3462tl c3462tr
noncomputable def c3462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3462t⟩
theorem c3462tl_closed : every (GhostNGram.checkLocal c3462M c3462S 1) c3462tl.values = true := by
  decide +kernel
theorem c3462tr_closed : every (GhostNGram.checkLocal c3462M c3462S 1) c3462tr.values = true := by
  decide +kernel
theorem c3462t_closed : every (GhostNGram.checkLocal c3462M c3462S 1) c3462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c3462tl c3462tr (by decide +kernel) c3462tl_closed c3462tr_closed
noncomputable def c3462 : VerifiedNonhalting4 := ⟨c3462M,
  GhostNGram.check_neverHalts c3462M c3462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3462t_closed)⟩
noncomputable def c3463M : Machine 4 := unpackMachine4 10113915437
noncomputable def c3463tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff033c3cf03fc0f3000c0c30f0c3f30
noncomputable def c3463tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf43010304ffcfcf0cfcf3f3ffc
noncomputable def c3463tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c3463tll c3463tlr
noncomputable def c3463trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3323ff7ffd00cbcfdfcf40fd33f43fd
noncomputable def c3463trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccf03cc3f3033fccf
noncomputable def c3463tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3463trl c3463trr
noncomputable def c3463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c3463tl c3463tr
noncomputable def c3463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3463t⟩
theorem c3463tll_closed : every (GhostNGram.checkLocal c3463M c3463S 1) c3463tll.values = true := by
  decide +kernel
theorem c3463tlr_closed : every (GhostNGram.checkLocal c3463M c3463S 1) c3463tlr.values = true := by
  decide +kernel
theorem c3463tl_closed : every (GhostNGram.checkLocal c3463M c3463S 1) c3463tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c3463tll c3463tlr (by decide +kernel) c3463tll_closed c3463tlr_closed
theorem c3463trl_closed : every (GhostNGram.checkLocal c3463M c3463S 1) c3463trl.values = true := by
  decide +kernel
theorem c3463trr_closed : every (GhostNGram.checkLocal c3463M c3463S 1) c3463trr.values = true := by
  decide +kernel
theorem c3463tr_closed : every (GhostNGram.checkLocal c3463M c3463S 1) c3463tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3463trl c3463trr (by decide +kernel) c3463trl_closed c3463trr_closed
theorem c3463t_closed : every (GhostNGram.checkLocal c3463M c3463S 1) c3463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c3463tl c3463tr (by decide +kernel) c3463tl_closed c3463tr_closed
noncomputable def c3463 : VerifiedNonhalting4 := ⟨c3463M,
  GhostNGram.check_neverHalts c3463M c3463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3463t_closed)⟩
noncomputable def c3464M : Machine 4 := unpackMachine4 12673915437
noncomputable def c3464tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c3fc3ff030f0cf000c3c30fcc3cf0
noncomputable def c3464tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40c133f4ffcfcf0cfcf3f3ffc
noncomputable def c3464tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c3464tll c3464tlr
noncomputable def c3464trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0330ccc0f23ff7ffd0cc83f2
noncomputable def c3464trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cf0f303fc0f0c3ff0f
noncomputable def c3464tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c3464trl c3464trr
noncomputable def c3464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3464tl c3464tr
noncomputable def c3464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3464t⟩
theorem c3464tll_closed : every (GhostNGram.checkLocal c3464M c3464S 1) c3464tll.values = true := by
  decide +kernel
theorem c3464tlr_closed : every (GhostNGram.checkLocal c3464M c3464S 1) c3464tlr.values = true := by
  decide +kernel
theorem c3464tl_closed : every (GhostNGram.checkLocal c3464M c3464S 1) c3464tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c3464tll c3464tlr (by decide +kernel) c3464tll_closed c3464tlr_closed
theorem c3464trl_closed : every (GhostNGram.checkLocal c3464M c3464S 1) c3464trl.values = true := by
  decide +kernel
theorem c3464trr_closed : every (GhostNGram.checkLocal c3464M c3464S 1) c3464trr.values = true := by
  decide +kernel
theorem c3464tr_closed : every (GhostNGram.checkLocal c3464M c3464S 1) c3464tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c3464trl c3464trr (by decide +kernel) c3464trl_closed c3464trr_closed
theorem c3464t_closed : every (GhostNGram.checkLocal c3464M c3464S 1) c3464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3464tl c3464tr (by decide +kernel) c3464tl_closed c3464tr_closed
noncomputable def c3464 : VerifiedNonhalting4 := ⟨c3464M,
  GhostNGram.check_neverHalts c3464M c3464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3464t_closed)⟩
noncomputable def c3465M : Machine 4 := unpackMachine4 15233915437
noncomputable def c3465tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffc33f3cfc3ff0ff000c3c3033c3c3c
noncomputable def c3465tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fcc3ff3ffc33233f7cfd0ff43f2
noncomputable def c3465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3465tl c3465tr
noncomputable def c3465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3465t⟩
theorem c3465tl_closed : every (GhostNGram.checkLocal c3465M c3465S 1) c3465tl.values = true := by
  decide +kernel
theorem c3465tr_closed : every (GhostNGram.checkLocal c3465M c3465S 1) c3465tr.values = true := by
  decide +kernel
theorem c3465t_closed : every (GhostNGram.checkLocal c3465M c3465S 1) c3465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3465tl c3465tr (by decide +kernel) c3465tl_closed c3465tr_closed
noncomputable def c3465 : VerifiedNonhalting4 := ⟨c3465M,
  GhostNGram.check_neverHalts c3465M c3465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3465t_closed)⟩
noncomputable def c3466M : Machine 4 := unpackMachine4 16513915437
noncomputable def c3466tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x307cfc3ff3ffc3fc3c3c00c3c3033c0cfc
noncomputable def c3466tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3f30ffcffffff4332f3f43fd3ff43f2
noncomputable def c3466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3466tl c3466tr
noncomputable def c3466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3466t⟩
theorem c3466tl_closed : every (GhostNGram.checkLocal c3466M c3466S 1) c3466tl.values = true := by
  decide +kernel
theorem c3466tr_closed : every (GhostNGram.checkLocal c3466M c3466S 1) c3466tr.values = true := by
  decide +kernel
theorem c3466t_closed : every (GhostNGram.checkLocal c3466M c3466S 1) c3466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3466tl c3466tr (by decide +kernel) c3466tl_closed c3466tr_closed
noncomputable def c3466 : VerifiedNonhalting4 := ⟨c3466M,
  GhostNGram.check_neverHalts c3466M c3466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3466t_closed)⟩
noncomputable def c3467M : Machine 4 := unpackMachine4 21633915437
noncomputable def c3467tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff0cfcf3f03fc0fc0ff000c3c3033c3c3c
noncomputable def c3467tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3f30ffcfff0ff43320f04cfdf3f43f2
noncomputable def c3467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3467tl c3467tr
noncomputable def c3467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3467t⟩
theorem c3467tl_closed : every (GhostNGram.checkLocal c3467M c3467S 1) c3467tl.values = true := by
  decide +kernel
theorem c3467tr_closed : every (GhostNGram.checkLocal c3467M c3467S 1) c3467tr.values = true := by
  decide +kernel
theorem c3467t_closed : every (GhostNGram.checkLocal c3467M c3467S 1) c3467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3467tl c3467tr (by decide +kernel) c3467tl_closed c3467tr_closed
noncomputable def c3467 : VerifiedNonhalting4 := ⟨c3467M,
  GhostNGram.check_neverHalts c3467M c3467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3467t_closed)⟩
noncomputable def c3468M : Machine 4 := unpackMachine4 22913915437
noncomputable def c3468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc10f07cfc3ff3ffc3fc3c3c00c3c3033c0cfc
noncomputable def c3468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3f30ffcffffff4332f3f43fd3ff43f2
noncomputable def c3468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3468tl c3468tr
noncomputable def c3468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3468t⟩
theorem c3468tl_closed : every (GhostNGram.checkLocal c3468M c3468S 1) c3468tl.values = true := by
  decide +kernel
theorem c3468tr_closed : every (GhostNGram.checkLocal c3468M c3468S 1) c3468tr.values = true := by
  decide +kernel
theorem c3468t_closed : every (GhostNGram.checkLocal c3468M c3468S 1) c3468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3468tl c3468tr (by decide +kernel) c3468tl_closed c3468tr_closed
noncomputable def c3468 : VerifiedNonhalting4 := ⟨c3468M,
  GhostNGram.check_neverHalts c3468M c3468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3468t_closed)⟩
noncomputable def c3469M : Machine 4 := unpackMachine4 25473915437
noncomputable def c3469tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffc33f3cfc3ff0ff000c3c3033c3c3c
noncomputable def c3469tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fcc3ff3ffc33233f7cfd0ff43f2
noncomputable def c3469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3469tl c3469tr
noncomputable def c3469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3469t⟩
theorem c3469tl_closed : every (GhostNGram.checkLocal c3469M c3469S 1) c3469tl.values = true := by
  decide +kernel
theorem c3469tr_closed : every (GhostNGram.checkLocal c3469M c3469S 1) c3469tr.values = true := by
  decide +kernel
theorem c3469t_closed : every (GhostNGram.checkLocal c3469M c3469S 1) c3469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3469tl c3469tr (by decide +kernel) c3469tl_closed c3469tr_closed
noncomputable def c3469 : VerifiedNonhalting4 := ⟨c3469M,
  GhostNGram.check_neverHalts c3469M c3469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3469t_closed)⟩
noncomputable def c3470M : Machine 4 := unpackMachine4 10113915457
noncomputable def c3470tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3d0307c3d0cf4cfc00c0cf03fc0ffc
noncomputable def c3470tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3f3333c3f20ff7ffd0cc80f3
noncomputable def c3470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3470tl c3470tr
noncomputable def c3470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3470t⟩
theorem c3470tl_closed : every (GhostNGram.checkLocal c3470M c3470S 1) c3470tl.values = true := by
  decide +kernel
theorem c3470tr_closed : every (GhostNGram.checkLocal c3470M c3470S 1) c3470tr.values = true := by
  decide +kernel
theorem c3470t_closed : every (GhostNGram.checkLocal c3470M c3470S 1) c3470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3470tl c3470tr (by decide +kernel) c3470tl_closed c3470tr_closed
noncomputable def c3470 : VerifiedNonhalting4 := ⟨c3470M,
  GhostNGram.check_neverHalts c3470M c3470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3470t_closed)⟩
noncomputable def c3471M : Machine 4 := unpackMachine4 16513915457
noncomputable def c3471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccff0cc83fdfff43f2f0f4ffc0304ff000c0cf033f3cfd
noncomputable def c3471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3471t⟩
theorem c3471t_closed : every (GhostNGram.checkLocal c3471M c3471S 1) c3471t.values = true := by
  decide +kernel
noncomputable def c3471 : VerifiedNonhalting4 := ⟨c3471M,
  GhostNGram.check_neverHalts c3471M c3471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3471t_closed)⟩
noncomputable def c3472M : Machine 4 := unpackMachine4 21633915457
noncomputable def c3472tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f4ffc03043c13fc0cfc00c0cf00fc03fc
noncomputable def c3472tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3f333fc3fffff4332f3f43fd3ff43f2
noncomputable def c3472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3472tl c3472tr
noncomputable def c3472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3472t⟩
theorem c3472tl_closed : every (GhostNGram.checkLocal c3472M c3472S 1) c3472tl.values = true := by
  decide +kernel
theorem c3472tr_closed : every (GhostNGram.checkLocal c3472M c3472S 1) c3472tr.values = true := by
  decide +kernel
theorem c3472t_closed : every (GhostNGram.checkLocal c3472M c3472S 1) c3472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3472tl c3472tr (by decide +kernel) c3472tl_closed c3472tr_closed
noncomputable def c3472 : VerifiedNonhalting4 := ⟨c3472M,
  GhostNGram.check_neverHalts c3472M c3472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3472t_closed)⟩
noncomputable def c3473M : Machine 4 := unpackMachine4 22913915457
noncomputable def c3473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccff0cc83fdfff43f2f0f4ffc0304ff000c0cf033f3cfd
noncomputable def c3473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3473t⟩
theorem c3473t_closed : every (GhostNGram.checkLocal c3473M c3473S 1) c3473t.values = true := by
  decide +kernel
noncomputable def c3473 : VerifiedNonhalting4 := ⟨c3473M,
  GhostNGram.check_neverHalts c3473M c3473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3473t_closed)⟩
noncomputable def c3474M : Machine 4 := unpackMachine4 25473915457
noncomputable def c3474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffc3f2fff43320fcfcfd0307c3d33f003033c0ff03ff03fd
noncomputable def c3474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3474t⟩
theorem c3474t_closed : every (GhostNGram.checkLocal c3474M c3474S 1) c3474t.values = true := by
  decide +kernel
noncomputable def c3474 : VerifiedNonhalting4 := ⟨c3474M,
  GhostNGram.check_neverHalts c3474M c3474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3474t_closed)⟩
noncomputable def c3475M : Machine 4 := unpackMachine4 1160315477
noncomputable def c3475tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33ff7cffdf0ff403fd30ff40ffd303f400c1f00f433fc000c030f00fff3c0fd
noncomputable def c3475tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff33ffccf3f33c3cc33f303fcc0fce0ff3833ce03fc8f0ce3cf38ffce
noncomputable def c3475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c3475tl c3475tr
noncomputable def c3475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3475t⟩
theorem c3475tl_closed : every (GhostNGram.checkLocal c3475M c3475S 2) c3475tl.values = true := by
  decide +kernel
theorem c3475tr_closed : every (GhostNGram.checkLocal c3475M c3475S 2) c3475tr.values = true := by
  decide +kernel
theorem c3475t_closed : every (GhostNGram.checkLocal c3475M c3475S 2) c3475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c3475tl c3475tr (by decide +kernel) c3475tl_closed c3475tr_closed
noncomputable def c3475 : VerifiedNonhalting4 := ⟨c3475M,
  GhostNGram.check_neverHalts c3475M c3475S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3475t_closed)⟩
noncomputable def c3476M : Machine 4 := unpackMachine4 1163515477
noncomputable def c3476tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcff333fc3cff330f0000c030300c3c033fc
noncomputable def c3476tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff400fdc03f400c1cfff0fffcffff300c1
noncomputable def c3476tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c3476tlll c3476tllr
noncomputable def c3476tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffcb3ff23ffcbcff2c3fc8cff20ffcbc332c0cc8c332c00c8c3fdf0ff4003200cc80ff2
noncomputable def c3476tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197629) c3476tll c3476tlr
noncomputable def c3476trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f380fcec3f38f3ce30f3bc3cefcf3803ce3c33bf0cec033b000ef003800cef033b03ce
noncomputable def c3476trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffcf3ff33ffcfcff3c3fcccff30ffcfc3f3c0fccc3f3fff383fcecff38ffce00fcc0ff3
noncomputable def c3476tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249806) c3476trl c3476trr
noncomputable def c3476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c3476tl c3476tr
noncomputable def c3476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3476t⟩
theorem c3476tlll_closed : every (GhostNGram.checkLocal c3476M c3476S 2) c3476tlll.values = true := by
  decide +kernel
theorem c3476tllr_closed : every (GhostNGram.checkLocal c3476M c3476S 2) c3476tllr.values = true := by
  decide +kernel
theorem c3476tll_closed : every (GhostNGram.checkLocal c3476M c3476S 2) c3476tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c3476tlll c3476tllr (by decide +kernel) c3476tlll_closed c3476tllr_closed
theorem c3476tlr_closed : every (GhostNGram.checkLocal c3476M c3476S 2) c3476tlr.values = true := by
  decide +kernel
theorem c3476tl_closed : every (GhostNGram.checkLocal c3476M c3476S 2) c3476tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197629) c3476tll c3476tlr (by decide +kernel) c3476tll_closed c3476tlr_closed
theorem c3476trl_closed : every (GhostNGram.checkLocal c3476M c3476S 2) c3476trl.values = true := by
  decide +kernel
theorem c3476trr_closed : every (GhostNGram.checkLocal c3476M c3476S 2) c3476trr.values = true := by
  decide +kernel
theorem c3476tr_closed : every (GhostNGram.checkLocal c3476M c3476S 2) c3476tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249806) c3476trl c3476trr (by decide +kernel) c3476trl_closed c3476trr_closed
theorem c3476t_closed : every (GhostNGram.checkLocal c3476M c3476S 2) c3476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c3476tl c3476tr (by decide +kernel) c3476tl_closed c3476tr_closed
noncomputable def c3476 : VerifiedNonhalting4 := ⟨c3476M,
  GhostNGram.check_neverHalts c3476M c3476S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3476t_closed)⟩
noncomputable def c3477M : Machine 4 := unpackMachine4 1179515477
noncomputable def c3477tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff4ffc03040fd33c0ff000c0c303cc0cfc
noncomputable def c3477tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcff0ef33bfce303bc0e0cc83f20038f0e
noncomputable def c3477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3477tl c3477tr
noncomputable def c3477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3477t⟩
theorem c3477tl_closed : every (GhostNGram.checkLocal c3477M c3477S 1) c3477tl.values = true := by
  decide +kernel
theorem c3477tr_closed : every (GhostNGram.checkLocal c3477M c3477S 1) c3477tr.values = true := by
  decide +kernel
theorem c3477t_closed : every (GhostNGram.checkLocal c3477M c3477S 1) c3477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3477tl c3477tr (by decide +kernel) c3477tl_closed c3477tr_closed
noncomputable def c3477 : VerifiedNonhalting4 := ⟨c3477M,
  GhostNGram.check_neverHalts c3477M c3477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3477t_closed)⟩
noncomputable def c3478M : Machine 4 := unpackMachine4 1205115477
noncomputable def c3478t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0fcfc3e0cc83f2f3f8ffc0304ff000c0cf033f03fd
noncomputable def c3478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3478t⟩
theorem c3478t_closed : every (GhostNGram.checkLocal c3478M c3478S 1) c3478t.values = true := by
  decide +kernel
noncomputable def c3478 : VerifiedNonhalting4 := ⟨c3478M,
  GhostNGram.check_neverHalts c3478M c3478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3478t_closed)⟩
noncomputable def c3479M : Machine 4 := unpackMachine4 1211515477
noncomputable def c3479t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccffefffbcfef0f8cfe0ff833203043fd33f003033c0ff03ff03f2
noncomputable def c3479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3479t⟩
theorem c3479t_closed : every (GhostNGram.checkLocal c3479M c3479S 1) c3479t.values = true := by
  decide +kernel
noncomputable def c3479 : VerifiedNonhalting4 := ⟨c3479M,
  GhostNGram.check_neverHalts c3479M c3479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3479t_closed)⟩
noncomputable def c3480M : Machine 4 := unpackMachine4 10113915497
noncomputable def c3480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d3cf4ffc0c040c133c0ff000c0c303cc0cfc
noncomputable def c3480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3ff0f033fccf0fc83f30ff40320ccbc0f
noncomputable def c3480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3480tl c3480tr
noncomputable def c3480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3480t⟩
theorem c3480tl_closed : every (GhostNGram.checkLocal c3480M c3480S 1) c3480tl.values = true := by
  decide +kernel
theorem c3480tr_closed : every (GhostNGram.checkLocal c3480M c3480S 1) c3480tr.values = true := by
  decide +kernel
theorem c3480t_closed : every (GhostNGram.checkLocal c3480M c3480S 1) c3480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3480tl c3480tr (by decide +kernel) c3480tl_closed c3480tr_closed
noncomputable def c3480 : VerifiedNonhalting4 := ⟨c3480M,
  GhostNGram.check_neverHalts c3480M c3480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3480t_closed)⟩
noncomputable def c3481M : Machine 4 := unpackMachine4 15233915497
noncomputable def c3481tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1c6e773558003db5abde000e7b335780039ec0000000c8040038e37ca43e6a000d711f36800018000000000602ab68000180000e000e241ef780039ec
noncomputable def c3481tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcd5e01edf3c07c8071adf3e6a01edebdef7807b7cfabde01edf3f355800068f7be60001a3c00046e9382abe6000f6d40000064382000038dd20eaf9800068f
noncomputable def c3481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128558964149) c3481tl c3481tr
noncomputable def c3481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6e01c40018000), (unpackWindows 10 3 5 0x7c9f35abe6f7cf357d5ef7bdf9aac0038000), c3481t⟩
theorem c3481tl_closed : every (GhostNGram.checkLocal c3481M c3481S 2) c3481tl.values = true := by
  decide +kernel
theorem c3481tr_closed : every (GhostNGram.checkLocal c3481M c3481S 2) c3481tr.values = true := by
  decide +kernel
theorem c3481t_closed : every (GhostNGram.checkLocal c3481M c3481S 2) c3481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128558964149) c3481tl c3481tr (by decide +kernel) c3481tl_closed c3481tr_closed
noncomputable def c3481 : VerifiedNonhalting4 := ⟨c3481M,
  GhostNGram.check_neverHalts c3481M c3481S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3481t_closed)⟩
noncomputable def c3482M : Machine 4 := unpackMachine4 16513915497
noncomputable def c3482t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fffcf0ff3cffc0ff2ffff4033203fcc03fdfc0f7f0fd0fff000300c3c033fc00307f3fd
noncomputable def c3482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3482t⟩
theorem c3482t_closed : every (GhostNGram.checkLocal c3482M c3482S 2) c3482t.values = true := by
  decide +kernel
noncomputable def c3482 : VerifiedNonhalting4 := ⟨c3482M,
  GhostNGram.check_neverHalts c3482M c3482S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3482t_closed)⟩
noncomputable def c3483M : Machine 4 := unpackMachine4 21633915497
noncomputable def c3483t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffc3f30cc83f2f0fcffc0304ff000c0cf033f03fd
noncomputable def c3483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3483t⟩
theorem c3483t_closed : every (GhostNGram.checkLocal c3483M c3483S 1) c3483t.values = true := by
  decide +kernel
noncomputable def c3483 : VerifiedNonhalting4 := ⟨c3483M,
  GhostNGram.check_neverHalts c3483M c3483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3483t_closed)⟩
noncomputable def c3484M : Machine 4 := unpackMachine4 22913915497
noncomputable def c3484tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40c10f04cfc00c0cf03fc0ffc
noncomputable def c3484tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff0ffc3f33ff43320fcbc3f
noncomputable def c3484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3484tl c3484tr
noncomputable def c3484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3484t⟩
theorem c3484tl_closed : every (GhostNGram.checkLocal c3484M c3484S 1) c3484tl.values = true := by
  decide +kernel
theorem c3484tr_closed : every (GhostNGram.checkLocal c3484M c3484S 1) c3484tr.values = true := by
  decide +kernel
theorem c3484t_closed : every (GhostNGram.checkLocal c3484M c3484S 1) c3484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3484tl c3484tr (by decide +kernel) c3484tl_closed c3484tr_closed
noncomputable def c3484 : VerifiedNonhalting4 := ⟨c3484M,
  GhostNGram.check_neverHalts c3484M c3484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3484t_closed)⟩
noncomputable def c3485M : Machine 4 := unpackMachine4 25473915497
noncomputable def c3485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff0fcfc3ff3fc33203043fd33f003033c0ff03ff03f2
noncomputable def c3485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3485t⟩
theorem c3485t_closed : every (GhostNGram.checkLocal c3485M c3485S 1) c3485t.values = true := by
  decide +kernel
noncomputable def c3485 : VerifiedNonhalting4 := ⟨c3485M,
  GhostNGram.check_neverHalts c3485M c3485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3485t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part135
