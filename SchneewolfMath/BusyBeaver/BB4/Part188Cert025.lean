import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part188
noncomputable def c3519M : Machine 4 := unpackMachine4 24384719437
noncomputable def c3519tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc0cf0f3c03f03cc3f3000c0c30f0c00f0
noncomputable def c3519tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc3cf3f3c30f3c3c0cf00fc
noncomputable def c3519tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c3519tll c3519tlr
noncomputable def c3519trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfcdff343c23337ccd03c43f103343cd
noncomputable def c3519trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0ff0f0c33f3cfccff
noncomputable def c3519tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c3519trl c3519trr
noncomputable def c3519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c3519tl c3519tr
noncomputable def c3519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3519t⟩
theorem c3519tll_closed : every (GhostNGram.checkLocal c3519M c3519S 1) c3519tll.values = true := by
  decide +kernel
theorem c3519tlr_closed : every (GhostNGram.checkLocal c3519M c3519S 1) c3519tlr.values = true := by
  decide +kernel
theorem c3519tl_closed : every (GhostNGram.checkLocal c3519M c3519S 1) c3519tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c3519tll c3519tlr (by decide +kernel) c3519tll_closed c3519tlr_closed
theorem c3519trl_closed : every (GhostNGram.checkLocal c3519M c3519S 1) c3519trl.values = true := by
  decide +kernel
theorem c3519trr_closed : every (GhostNGram.checkLocal c3519M c3519S 1) c3519trr.values = true := by
  decide +kernel
theorem c3519tr_closed : every (GhostNGram.checkLocal c3519M c3519S 1) c3519tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c3519trl c3519trr (by decide +kernel) c3519trl_closed c3519trr_closed
theorem c3519t_closed : every (GhostNGram.checkLocal c3519M c3519S 1) c3519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c3519tl c3519tr (by decide +kernel) c3519tl_closed c3519tr_closed
noncomputable def c3519 : VerifiedNonhalting4 := ⟨c3519M,
  GhostNGram.check_neverHalts c3519M c3519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3519t_closed)⟩
noncomputable def c3520M : Machine 4 := unpackMachine4 24384775437
noncomputable def c3520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc3c20f0ccfdfff00f1f3f43fc33f3cfcf0f0030f0c0c3c03f0ffc
noncomputable def c3520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3520t⟩
theorem c3520t_closed : every (GhostNGram.checkLocal c3520M c3520S 1) c3520t.values = true := by
  decide +kernel
noncomputable def c3520 : VerifiedNonhalting4 := ⟨c3520M,
  GhostNGram.check_neverHalts c3520M c3520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3520t_closed)⟩
noncomputable def c3521M : Machine 4 := unpackMachine4 24384783437
noncomputable def c3521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c3521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3c20f0c0ff0ff4ffd0fc4cfdf3f7ffd
noncomputable def c3521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3521tl c3521tr
noncomputable def c3521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3521t⟩
theorem c3521tl_closed : every (GhostNGram.checkLocal c3521M c3521S 1) c3521tl.values = true := by
  decide +kernel
theorem c3521tr_closed : every (GhostNGram.checkLocal c3521M c3521S 1) c3521tr.values = true := by
  decide +kernel
theorem c3521t_closed : every (GhostNGram.checkLocal c3521M c3521S 1) c3521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3521tl c3521tr (by decide +kernel) c3521tl_closed c3521tr_closed
noncomputable def c3521 : VerifiedNonhalting4 := ⟨c3521M,
  GhostNGram.check_neverHalts c3521M c3521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3521t_closed)⟩
noncomputable def c3522M : Machine 4 := unpackMachine4 24384671457
noncomputable def c3522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcfc303fc3c33f08003cf0c3c2303700203c403003f30fcc3c73c2
noncomputable def c3522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3522t⟩
theorem c3522t_closed : every (GhostNGram.checkLocal c3522M c3522S 1) c3522t.values = true := by
  decide +kernel
noncomputable def c3522 : VerifiedNonhalting4 := ⟨c3522M,
  GhostNGram.check_neverHalts c3522M c3522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3522t_closed)⟩
noncomputable def c3523M : Machine 4 := unpackMachine4 24384679457
noncomputable def c3523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff3f0c0ff0f0cfc2c00f3c30f0b0f130370fc00c00fc03c73c2
noncomputable def c3523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3523t⟩
theorem c3523t_closed : every (GhostNGram.checkLocal c3523M c3523S 1) c3523t.values = true := by
  decide +kernel
noncomputable def c3523 : VerifiedNonhalting4 := ⟨c3523M,
  GhostNGram.check_neverHalts c3523M c3523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3523t_closed)⟩
noncomputable def c3524M : Machine 4 := unpackMachine4 24384751457
noncomputable def c3524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c230f7c020f080f100c00fcc3f30f1
noncomputable def c3524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fffc303ff3c3ff0b0030f0cfc3
noncomputable def c3524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c3524tl c3524tr
noncomputable def c3524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3524t⟩
theorem c3524tl_closed : every (GhostNGram.checkLocal c3524M c3524S 1) c3524tl.values = true := by
  decide +kernel
theorem c3524tr_closed : every (GhostNGram.checkLocal c3524M c3524S 1) c3524tr.values = true := by
  decide +kernel
theorem c3524t_closed : every (GhostNGram.checkLocal c3524M c3524S 1) c3524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c3524tl c3524tr (by decide +kernel) c3524tl_closed c3524tr_closed
noncomputable def c3524 : VerifiedNonhalting4 := ⟨c3524M,
  GhostNGram.check_neverHalts c3524M c3524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3524t_closed)⟩
noncomputable def c3525M : Machine 4 := unpackMachine4 24384775457
noncomputable def c3525t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f083c303c403003f0c3d
noncomputable def c3525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3525t⟩
theorem c3525t_closed : every (GhostNGram.checkLocal c3525M c3525S 1) c3525t.values = true := by
  decide +kernel
noncomputable def c3525 : VerifiedNonhalting4 := ⟨c3525M,
  GhostNGram.check_neverHalts c3525M c3525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3525t_closed)⟩
noncomputable def c3526M : Machine 4 := unpackMachine4 24384783457
noncomputable def c3526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff0f083fd3ff43c303f43f130f43fc00c00fc03c4cfd
noncomputable def c3526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3526t⟩
theorem c3526t_closed : every (GhostNGram.checkLocal c3526M c3526S 1) c3526t.values = true := by
  decide +kernel
noncomputable def c3526 : VerifiedNonhalting4 := ⟨c3526M,
  GhostNGram.check_neverHalts c3526M c3526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3526t_closed)⟩
noncomputable def c3527M : Machine 4 := unpackMachine4 24384799457
noncomputable def c3527t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f083c303c403003f0c3d
noncomputable def c3527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3527t⟩
theorem c3527t_closed : every (GhostNGram.checkLocal c3527M c3527S 1) c3527t.values = true := by
  decide +kernel
noncomputable def c3527 : VerifiedNonhalting4 := ⟨c3527M,
  GhostNGram.check_neverHalts c3527M c3527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3527t_closed)⟩
noncomputable def c3528M : Machine 4 := unpackMachine4 24391047477
noncomputable def c3528tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0b0f13008cc2c3f303100c303c03f00f1
noncomputable def c3528tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcfc3c0fc0ff330c3c33f08c0ec00f3c3
noncomputable def c3528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c3528tl c3528tr
noncomputable def c3528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3528t⟩
theorem c3528tl_closed : every (GhostNGram.checkLocal c3528M c3528S 1) c3528tl.values = true := by
  decide +kernel
theorem c3528tr_closed : every (GhostNGram.checkLocal c3528M c3528S 1) c3528tr.values = true := by
  decide +kernel
theorem c3528t_closed : every (GhostNGram.checkLocal c3528M c3528S 1) c3528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c3528tl c3528tr (by decide +kernel) c3528tl_closed c3528tr_closed
noncomputable def c3528 : VerifiedNonhalting4 := ⟨c3528M,
  GhostNGram.check_neverHalts c3528M c3528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3528t_closed)⟩
noncomputable def c3529M : Machine 4 := unpackMachine4 24403847477
noncomputable def c3529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c203c70f130080fc00c003cc0f30fc
noncomputable def c3529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcfc303fc3c33f08c0ec00f3c3
noncomputable def c3529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c3529tl c3529tr
noncomputable def c3529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3529t⟩
theorem c3529tl_closed : every (GhostNGram.checkLocal c3529M c3529S 1) c3529tl.values = true := by
  decide +kernel
theorem c3529tr_closed : every (GhostNGram.checkLocal c3529M c3529S 1) c3529tr.values = true := by
  decide +kernel
theorem c3529t_closed : every (GhostNGram.checkLocal c3529M c3529S 1) c3529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c3529tl c3529tr (by decide +kernel) c3529tl_closed c3529tr_closed
noncomputable def c3529 : VerifiedNonhalting4 := ⟨c3529M,
  GhostNGram.check_neverHalts c3529M c3529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3529t_closed)⟩
noncomputable def c3530M : Machine 4 := unpackMachine4 24435847477
noncomputable def c3530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30f83c303c403003f03c2
noncomputable def c3530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3530t⟩
theorem c3530t_closed : every (GhostNGram.checkLocal c3530M c3530S 1) c3530t.values = true := by
  decide +kernel
noncomputable def c3530 : VerifiedNonhalting4 := ⟨c3530M,
  GhostNGram.check_neverHalts c3530M c3530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3530t_closed)⟩
noncomputable def c3531M : Machine 4 := unpackMachine4 24384647497
noncomputable def c3531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f0cc3f03c403003f03c2
noncomputable def c3531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3531t⟩
theorem c3531t_closed : every (GhostNGram.checkLocal c3531M c3531S 1) c3531t.values = true := by
  decide +kernel
noncomputable def c3531 : VerifiedNonhalting4 := ⟨c3531M,
  GhostNGram.check_neverHalts c3531M c3531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3531t_closed)⟩
noncomputable def c3532M : Machine 4 := unpackMachine4 24448655277
noncomputable def c3532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0ff030c3c2000c3c3000800d033403100c000c03c40c2
noncomputable def c3532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3532t⟩
theorem c3532t_closed : every (GhostNGram.checkLocal c3532M c3532S 1) c3532t.values = true := by
  decide +kernel
noncomputable def c3532 : VerifiedNonhalting4 := ⟨c3532M,
  GhostNGram.check_neverHalts c3532M c3532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3532t_closed)⟩
noncomputable def c3533M : Machine 4 := unpackMachine4 24448655477
noncomputable def c3533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc2c3080cdc334c0203c70f100c003c00c400d
noncomputable def c3533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ff3c33f0c03f030f0c3cf08fc2c00c3c3
noncomputable def c3533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c3533tl c3533tr
noncomputable def c3533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3533t⟩
theorem c3533tl_closed : every (GhostNGram.checkLocal c3533M c3533S 1) c3533tl.values = true := by
  decide +kernel
theorem c3533tr_closed : every (GhostNGram.checkLocal c3533M c3533S 1) c3533tr.values = true := by
  decide +kernel
theorem c3533t_closed : every (GhostNGram.checkLocal c3533M c3533S 1) c3533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c3533tl c3533tr (by decide +kernel) c3533tl_closed c3533tr_closed
noncomputable def c3533 : VerifiedNonhalting4 := ⟨c3533M,
  GhostNGram.check_neverHalts c3533M c3533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3533t_closed)⟩
noncomputable def c3534M : Machine 4 := unpackMachine4 24448655497
noncomputable def c3534tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf080cdc334cc203c70f100c003cc0c700d
noncomputable def c3534tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff3f0f03f03fc3c33f08c03330f3c3
noncomputable def c3534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c3534tl c3534tr
noncomputable def c3534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3534t⟩
theorem c3534tl_closed : every (GhostNGram.checkLocal c3534M c3534S 1) c3534tl.values = true := by
  decide +kernel
theorem c3534tr_closed : every (GhostNGram.checkLocal c3534M c3534S 1) c3534tr.values = true := by
  decide +kernel
theorem c3534t_closed : every (GhostNGram.checkLocal c3534M c3534S 1) c3534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c3534tl c3534tr (by decide +kernel) c3534tl_closed c3534tr_closed
noncomputable def c3534 : VerifiedNonhalting4 := ⟨c3534M,
  GhostNGram.check_neverHalts c3534M c3534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3534t_closed)⟩
noncomputable def c3535M : Machine 4 := unpackMachine4 24451871217
noncomputable def c3535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff00383c3033403003c43c2
noncomputable def c3535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3535t⟩
theorem c3535t_closed : every (GhostNGram.checkLocal c3535M c3535S 1) c3535t.values = true := by
  decide +kernel
noncomputable def c3535 : VerifiedNonhalting4 := ⟨c3535M,
  GhostNGram.check_neverHalts c3535M c3535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3535t_closed)⟩
noncomputable def c3536M : Machine 4 := unpackMachine4 24483871217
noncomputable def c3536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03e0f0c0cd00c0c3003c43c2
noncomputable def c3536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3536t⟩
theorem c3536t_closed : every (GhostNGram.checkLocal c3536M c3536S 1) c3536t.values = true := by
  decide +kernel
noncomputable def c3536 : VerifiedNonhalting4 := ⟨c3536M,
  GhostNGram.check_neverHalts c3536M c3536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3536t_closed)⟩
noncomputable def c3537M : Machine 4 := unpackMachine4 24448735277
noncomputable def c3537tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30b0c203f70fdc0080f1c3c4c0c00c0c3000c403d
noncomputable def c3537tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ff3c33f0c03f030f0c3cf08fc2000c3c3
noncomputable def c3537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c3537tl c3537tr
noncomputable def c3537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3537t⟩
theorem c3537tl_closed : every (GhostNGram.checkLocal c3537M c3537S 1) c3537tl.values = true := by
  decide +kernel
theorem c3537tr_closed : every (GhostNGram.checkLocal c3537M c3537S 1) c3537tr.values = true := by
  decide +kernel
theorem c3537t_closed : every (GhostNGram.checkLocal c3537M c3537S 1) c3537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c3537tl c3537tr (by decide +kernel) c3537tl_closed c3537tr_closed
noncomputable def c3537 : VerifiedNonhalting4 := ⟨c3537M,
  GhostNGram.check_neverHalts c3537M c3537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3537t_closed)⟩
noncomputable def c3538M : Machine 4 := unpackMachine4 24448735477
noncomputable def c3538tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c20f0bc0203f70fd03080f1c3c4c3c00c0c3000c403d
noncomputable def c3538tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff3f0ffc300ff0c30f0f0033f0bfc2030f3c3
noncomputable def c3538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c3538tl c3538tr
noncomputable def c3538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3538t⟩
theorem c3538tl_closed : every (GhostNGram.checkLocal c3538M c3538S 1) c3538tl.values = true := by
  decide +kernel
theorem c3538tr_closed : every (GhostNGram.checkLocal c3538M c3538S 1) c3538tr.values = true := by
  decide +kernel
theorem c3538t_closed : every (GhostNGram.checkLocal c3538M c3538S 1) c3538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c3538tl c3538tr (by decide +kernel) c3538tl_closed c3538tr_closed
noncomputable def c3538 : VerifiedNonhalting4 := ⟨c3538M,
  GhostNGram.check_neverHalts c3538M c3538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3538t_closed)⟩
noncomputable def c3539M : Machine 4 := unpackMachine4 24483951217
noncomputable def c3539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c303fc3c230fbc3e03f4cfd00c3c3003c7cfd
noncomputable def c3539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3539t⟩
theorem c3539t_closed : every (GhostNGram.checkLocal c3539M c3539S 1) c3539t.values = true := by
  decide +kernel
noncomputable def c3539 : VerifiedNonhalting4 := ⟨c3539M,
  GhostNGram.check_neverHalts c3539M c3539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3539t_closed)⟩
noncomputable def c3540M : Machine 4 := unpackMachine4 24515847257
noncomputable def c3540t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0ff03380c30f0c0c20f0803100c000c03c400e
noncomputable def c3540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3540t⟩
theorem c3540t_closed : every (GhostNGram.checkLocal c3540M c3540S 1) c3540t.values = true := by
  decide +kernel
noncomputable def c3540 : VerifiedNonhalting4 := ⟨c3540M,
  GhostNGram.check_neverHalts c3540M c3540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3540t_closed)⟩
noncomputable def c3541M : Machine 4 := unpackMachine4 24515847457
noncomputable def c3541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0ce0f0c0f100c003c30c43c2
noncomputable def c3541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3541t⟩
theorem c3541t_closed : every (GhostNGram.checkLocal c3541M c3541S 1) c3541t.values = true := by
  decide +kernel
noncomputable def c3541 : VerifiedNonhalting4 := ⟨c3541M,
  GhostNGram.check_neverHalts c3541M c3541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3541t_closed)⟩
noncomputable def c3542M : Machine 4 := unpackMachine4 24519055217
noncomputable def c3542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff03383c3003403003c43c2
noncomputable def c3542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3542t⟩
theorem c3542t_closed : every (GhostNGram.checkLocal c3542M c3542S 1) c3542t.values = true := by
  decide +kernel
noncomputable def c3542 : VerifiedNonhalting4 := ⟨c3542M,
  GhostNGram.check_neverHalts c3542M c3542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3542t_closed)⟩
noncomputable def c3543M : Machine 4 := unpackMachine4 24547847237
noncomputable def c3543tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0b0f133c43c23030ccc00c3030c0300f1
noncomputable def c3543tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffcf0cfc303ff3fe03fb0fe0ff83c3
noncomputable def c3543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c3543tl c3543tr
noncomputable def c3543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3543t⟩
theorem c3543tl_closed : every (GhostNGram.checkLocal c3543M c3543S 1) c3543tl.values = true := by
  decide +kernel
theorem c3543tr_closed : every (GhostNGram.checkLocal c3543M c3543S 1) c3543tr.values = true := by
  decide +kernel
theorem c3543t_closed : every (GhostNGram.checkLocal c3543M c3543S 1) c3543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c3543tl c3543tr (by decide +kernel) c3543tl_closed c3543tr_closed
noncomputable def c3543 : VerifiedNonhalting4 := ⟨c3543M,
  GhostNGram.check_neverHalts c3543M c3543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3543t_closed)⟩
noncomputable def c3544M : Machine 4 := unpackMachine4 24547847277
noncomputable def c3544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0b0020f0b0f100c0c0c03c4002
noncomputable def c3544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcfc303fc3c303fb0fe000f3c3
noncomputable def c3544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c3544tl c3544tr
noncomputable def c3544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3544t⟩
theorem c3544tl_closed : every (GhostNGram.checkLocal c3544M c3544S 1) c3544tl.values = true := by
  decide +kernel
theorem c3544tr_closed : every (GhostNGram.checkLocal c3544M c3544S 1) c3544tr.values = true := by
  decide +kernel
theorem c3544t_closed : every (GhostNGram.checkLocal c3544M c3544S 1) c3544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c3544tl c3544tr (by decide +kernel) c3544tl_closed c3544tr_closed
noncomputable def c3544 : VerifiedNonhalting4 := ⟨c3544M,
  GhostNGram.check_neverHalts c3544M c3544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3544t_closed)⟩
noncomputable def c3545M : Machine 4 := unpackMachine4 24547847297
noncomputable def c3545tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f083c2cf0b0f100c0c0c03c4002
noncomputable def c3545tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcfc303fc3c3c3f8003c00f3c3
noncomputable def c3545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c3545tl c3545tr
noncomputable def c3545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3545t⟩
theorem c3545tl_closed : every (GhostNGram.checkLocal c3545M c3545S 1) c3545tl.values = true := by
  decide +kernel
theorem c3545tr_closed : every (GhostNGram.checkLocal c3545M c3545S 1) c3545tr.values = true := by
  decide +kernel
theorem c3545t_closed : every (GhostNGram.checkLocal c3545M c3545S 1) c3545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c3545tl c3545tr (by decide +kernel) c3545tl_closed c3545tr_closed
noncomputable def c3545 : VerifiedNonhalting4 := ⟨c3545M,
  GhostNGram.check_neverHalts c3545M c3545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3545t_closed)⟩
noncomputable def c3546M : Machine 4 := unpackMachine4 24547847337
noncomputable def c3546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0fe0f0c0f100c000c30303c2
noncomputable def c3546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3546t⟩
theorem c3546t_closed : every (GhostNGram.checkLocal c3546M c3546S 1) c3546t.values = true := by
  decide +kernel
noncomputable def c3546 : VerifiedNonhalting4 := ⟨c3546M,
  GhostNGram.check_neverHalts c3546M c3546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3546t_closed)⟩
noncomputable def c3547M : Machine 4 := unpackMachine4 24547847457
noncomputable def c3547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c303fc0fe33fbcfef0c40f100c0c3cf0f03c2
noncomputable def c3547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3547t⟩
theorem c3547t_closed : every (GhostNGram.checkLocal c3547M c3547S 1) c3547t.values = true := by
  decide +kernel
noncomputable def c3547 : VerifiedNonhalting4 := ⟨c3547M,
  GhostNGram.check_neverHalts c3547M c3547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3547t_closed)⟩
noncomputable def c3548M : Machine 4 := unpackMachine4 24547847477
noncomputable def c3548tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff083c2cf08fc2c3c400200c0c3c03c7c02
noncomputable def c3548tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff3f0ffc303fc3c3c3f8003c00f3c3
noncomputable def c3548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c3548tl c3548tr
noncomputable def c3548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3548t⟩
theorem c3548tl_closed : every (GhostNGram.checkLocal c3548M c3548S 1) c3548tl.values = true := by
  decide +kernel
theorem c3548tr_closed : every (GhostNGram.checkLocal c3548M c3548S 1) c3548tr.values = true := by
  decide +kernel
theorem c3548t_closed : every (GhostNGram.checkLocal c3548M c3548S 1) c3548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c3548tl c3548tr (by decide +kernel) c3548tl_closed c3548tr_closed
noncomputable def c3548 : VerifiedNonhalting4 := ⟨c3548M,
  GhostNGram.check_neverHalts c3548M c3548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3548t_closed)⟩
noncomputable def c3549M : Machine 4 := unpackMachine4 24547847497
noncomputable def c3549tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff083c2cf08fc2c3c400200c0c3c03c7002
noncomputable def c3549tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff3f0ffc303fc3c3c3f8003f00f3c3
noncomputable def c3549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c3549tl c3549tr
noncomputable def c3549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3549t⟩
theorem c3549tl_closed : every (GhostNGram.checkLocal c3549M c3549S 1) c3549tl.values = true := by
  decide +kernel
theorem c3549tr_closed : every (GhostNGram.checkLocal c3549M c3549S 1) c3549tr.values = true := by
  decide +kernel
theorem c3549t_closed : every (GhostNGram.checkLocal c3549M c3549S 1) c3549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c3549tl c3549tr (by decide +kernel) c3549tl_closed c3549tr_closed
noncomputable def c3549 : VerifiedNonhalting4 := ⟨c3549M,
  GhostNGram.check_neverHalts c3549M c3549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3549t_closed)⟩
noncomputable def c3550M : Machine 4 := unpackMachine4 24547847537
noncomputable def c3550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0f0c0ff03f83f10f083fe3ff0cfc0ff0c3c00c03f003f00f1
noncomputable def c3550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3550t⟩
theorem c3550t_closed : every (GhostNGram.checkLocal c3550M c3550S 1) c3550t.values = true := by
  decide +kernel
noncomputable def c3550 : VerifiedNonhalting4 := ⟨c3550M,
  GhostNGram.check_neverHalts c3550M c3550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3550t_closed)⟩
noncomputable def c3551M : Machine 4 := unpackMachine4 24547847577
noncomputable def c3551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff03f83c303c403030f03c2
noncomputable def c3551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3551t⟩
theorem c3551t_closed : every (GhostNGram.checkLocal c3551M c3551S 1) c3551t.values = true := by
  decide +kernel
noncomputable def c3551 : VerifiedNonhalting4 := ⟨c3551M,
  GhostNGram.check_neverHalts c3551M c3551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3551t_closed)⟩
noncomputable def c3552M : Machine 4 := unpackMachine4 24547847597
noncomputable def c3552t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff03f83c303c403030f03c2
noncomputable def c3552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3552t⟩
theorem c3552t_closed : every (GhostNGram.checkLocal c3552M c3552S 1) c3552t.values = true := by
  decide +kernel
noncomputable def c3552 : VerifiedNonhalting4 := ⟨c3552M,
  GhostNGram.check_neverHalts c3552M c3552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3552t_closed)⟩
noncomputable def c3553M : Machine 4 := unpackMachine4 25024647237
noncomputable def c3553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ffff303ff3f3ff083f33fcf3c2c3c43c2f330030c030ccc03c4fc2
noncomputable def c3553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3553t⟩
theorem c3553t_closed : every (GhostNGram.checkLocal c3553M c3553S 1) c3553t.values = true := by
  decide +kernel
noncomputable def c3553 : VerifiedNonhalting4 := ⟨c3553M,
  GhostNGram.check_neverHalts c3553M c3553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3553t_closed)⟩
noncomputable def c3554M : Machine 4 := unpackMachine4 25024655257
noncomputable def c3554t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ffff303ff3f3ff083f33fcf3c2c0343c203c40303333cccc3c4fc2
noncomputable def c3554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3554t⟩
theorem c3554t_closed : every (GhostNGram.checkLocal c3554M c3554S 1) c3554t.values = true := by
  decide +kernel
noncomputable def c3554 : VerifiedNonhalting4 := ⟨c3554M,
  GhostNGram.check_neverHalts c3554M c3554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3554t_closed)⟩
noncomputable def c3555M : Machine 4 := unpackMachine4 25024695257
noncomputable def c3555t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f303ff30d03343c233300f100c0c300cc300d
noncomputable def c3555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3555t⟩
theorem c3555t_closed : every (GhostNGram.checkLocal c3555M c3555S 1) c3555t.values = true := by
  decide +kernel
noncomputable def c3555 : VerifiedNonhalting4 := ⟨c3555M,
  GhostNGram.check_neverHalts c3555M c3555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3555t_closed)⟩
noncomputable def c3556M : Machine 4 := unpackMachine4 25024711257
noncomputable def c3556tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1f33303103c7c0c00c0c303030ccc
noncomputable def c3556tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0b3023c0bc0203370cd3008302
noncomputable def c3556tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c3556tll c3556tlr
noncomputable def c3556trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303ccfc2f3083c2cf0bfc2
noncomputable def c3556trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03f03fcff3f3cc3f3cfcfff3
noncomputable def c3556tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c3556trl c3556trr
noncomputable def c3556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c3556tl c3556tr
noncomputable def c3556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3556t⟩
theorem c3556tll_closed : every (GhostNGram.checkLocal c3556M c3556S 1) c3556tll.values = true := by
  decide +kernel
theorem c3556tlr_closed : every (GhostNGram.checkLocal c3556M c3556S 1) c3556tlr.values = true := by
  decide +kernel
theorem c3556tl_closed : every (GhostNGram.checkLocal c3556M c3556S 1) c3556tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c3556tll c3556tlr (by decide +kernel) c3556tll_closed c3556tlr_closed
theorem c3556trl_closed : every (GhostNGram.checkLocal c3556M c3556S 1) c3556trl.values = true := by
  decide +kernel
theorem c3556trr_closed : every (GhostNGram.checkLocal c3556M c3556S 1) c3556trr.values = true := by
  decide +kernel
theorem c3556tr_closed : every (GhostNGram.checkLocal c3556M c3556S 1) c3556tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c3556trl c3556trr (by decide +kernel) c3556trl_closed c3556trr_closed
theorem c3556t_closed : every (GhostNGram.checkLocal c3556M c3556S 1) c3556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c3556tl c3556tr (by decide +kernel) c3556tl_closed c3556tr_closed
noncomputable def c3556 : VerifiedNonhalting4 := ⟨c3556M,
  GhostNGram.check_neverHalts c3556M c3556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3556t_closed)⟩
noncomputable def c3557M : Machine 4 := unpackMachine4 25024775257
noncomputable def c3557t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc3f303ff3fdc3f43fd0f083f13f300f13fc003033c03f0333303d
noncomputable def c3557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3557t⟩
theorem c3557t_closed : every (GhostNGram.checkLocal c3557M c3557S 1) c3557t.values = true := by
  decide +kernel
noncomputable def c3557 : VerifiedNonhalting4 := ⟨c3557M,
  GhostNGram.check_neverHalts c3557M c3557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3557t_closed)⟩
noncomputable def c3558M : Machine 4 := unpackMachine4 25027847277
noncomputable def c3558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ffff303ff3f3c0383f33fccfc20f0b3c203c40303333cccc3c7fc2
noncomputable def c3558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3558t⟩
theorem c3558t_closed : every (GhostNGram.checkLocal c3558M c3558S 1) c3558t.values = true := by
  decide +kernel
noncomputable def c3558 : VerifiedNonhalting4 := ⟨c3558M,
  GhostNGram.check_neverHalts c3558M c3558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3558t_closed)⟩
noncomputable def c3559M : Machine 4 := unpackMachine4 25079047277
noncomputable def c3559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0fcc0ff0ffb03ec3fb3fe3fc4cf10fc4fcc00c0ccc03c43c2
noncomputable def c3559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3559t⟩
theorem c3559t_closed : every (GhostNGram.checkLocal c3559M c3559S 1) c3559t.values = true := by
  decide +kernel
noncomputable def c3559 : VerifiedNonhalting4 := ⟨c3559M,
  GhostNGram.check_neverHalts c3559M c3559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3559t_closed)⟩
noncomputable def c3560M : Machine 4 := unpackMachine4 25024695297
noncomputable def c3560tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2aaae9fa7a8aaaa01e9ea018a807a7a88f2a01e9ea2aaa800050c00000000602aa480001808f1200006023ca800050c
noncomputable def c3560tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaaaba7e94f018a807a53c8f2a01e94f0178e9fae348f2ba7e9ea01788000e3405e201eb8d2aaa807a53c
noncomputable def c3560tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 106008913832) c3560tlll c3560tllr
noncomputable def c3560tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32810001a7e9f80178807a7f005e3a7e9fc000bbf4fe4c8f2ba7e94f000b8003e4c002e3d3f93000069fac5c
noncomputable def c3560tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc5543d3f55400bbf4fd4555543d3f556f1e0003d255554000f4971550003d25e554000f49400b8f4fd45
noncomputable def c3560tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66384513) c3560tlrl c3560tlrr
noncomputable def c3560tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 106008913212) c3560tll c3560tlr
noncomputable def c3560trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x69e53020030fd3f556f1e3f4fd5500000194c0b1553f4fd5500303d3f556f1e0f4fd555554fd3f5579553f4fd55
noncomputable def c3560trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1a7cee6c0033f4f997000001cee6c0030003997e554000120ef1e000048305f80001a3c0030f4f997
noncomputable def c3560trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1465926026371) c3560trll c3560trlr
noncomputable def c3560trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xc0f4faeb55543d3ebaf1550f4faebe5543d3ebaf9550003aeb05f9a7e9afd5550003aebc554000ebaef1e0003aeb
noncomputable def c3560trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2efd363cc00b800d8f3002e3d363cc00c3f4faeb5554fd3ebaf1553f4faebe554fd3ebaef1e3f4faeb
noncomputable def c3560trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3237884525291) c3560trrl c3560trrr
noncomputable def c3560tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 102542845631) c3560trl c3560trr
noncomputable def c3560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3939843243349) c3560tl c3560tr
noncomputable def c3560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x34fd007a7e9e3d3c0018000), (unpackWindows 11 3 5 0x178f000c00178f2a0c56aaa82f1e5558aa95550000), c3560t⟩
theorem c3560tlll_closed : every (GhostNGram.checkLocal c3560M c3560S 2) c3560tlll.values = true := by
  decide +kernel
theorem c3560tllr_closed : every (GhostNGram.checkLocal c3560M c3560S 2) c3560tllr.values = true := by
  decide +kernel
theorem c3560tll_closed : every (GhostNGram.checkLocal c3560M c3560S 2) c3560tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 106008913832) c3560tlll c3560tllr (by decide +kernel) c3560tlll_closed c3560tllr_closed
theorem c3560tlrl_closed : every (GhostNGram.checkLocal c3560M c3560S 2) c3560tlrl.values = true := by
  decide +kernel
theorem c3560tlrr_closed : every (GhostNGram.checkLocal c3560M c3560S 2) c3560tlrr.values = true := by
  decide +kernel
theorem c3560tlr_closed : every (GhostNGram.checkLocal c3560M c3560S 2) c3560tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66384513) c3560tlrl c3560tlrr (by decide +kernel) c3560tlrl_closed c3560tlrr_closed
theorem c3560tl_closed : every (GhostNGram.checkLocal c3560M c3560S 2) c3560tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 106008913212) c3560tll c3560tlr (by decide +kernel) c3560tll_closed c3560tlr_closed
theorem c3560trll_closed : every (GhostNGram.checkLocal c3560M c3560S 2) c3560trll.values = true := by
  decide +kernel
theorem c3560trlr_closed : every (GhostNGram.checkLocal c3560M c3560S 2) c3560trlr.values = true := by
  decide +kernel
theorem c3560trl_closed : every (GhostNGram.checkLocal c3560M c3560S 2) c3560trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1465926026371) c3560trll c3560trlr (by decide +kernel) c3560trll_closed c3560trlr_closed
theorem c3560trrl_closed : every (GhostNGram.checkLocal c3560M c3560S 2) c3560trrl.values = true := by
  decide +kernel
theorem c3560trrr_closed : every (GhostNGram.checkLocal c3560M c3560S 2) c3560trrr.values = true := by
  decide +kernel
theorem c3560trr_closed : every (GhostNGram.checkLocal c3560M c3560S 2) c3560trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3237884525291) c3560trrl c3560trrr (by decide +kernel) c3560trrl_closed c3560trrr_closed
theorem c3560tr_closed : every (GhostNGram.checkLocal c3560M c3560S 2) c3560tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 102542845631) c3560trl c3560trr (by decide +kernel) c3560trl_closed c3560trr_closed
theorem c3560t_closed : every (GhostNGram.checkLocal c3560M c3560S 2) c3560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3939843243349) c3560tl c3560tr (by decide +kernel) c3560tl_closed c3560tr_closed
noncomputable def c3560 : VerifiedNonhalting4 := ⟨c3560M,
  GhostNGram.check_neverHalts c3560M c3560S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3560t_closed)⟩
noncomputable def c3561M : Machine 4 := unpackMachine4 25024711297
noncomputable def c3561tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c23c0bf020c080cdc33730203c4cccf330c0c00c0c30f0330f1
noncomputable def c3561tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffffcf3f33fcf03ff3cf0f333cf0333f0bfc203cc3f3
noncomputable def c3561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c3561tl c3561tr
noncomputable def c3561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3561t⟩
theorem c3561tl_closed : every (GhostNGram.checkLocal c3561M c3561S 1) c3561tl.values = true := by
  decide +kernel
theorem c3561tr_closed : every (GhostNGram.checkLocal c3561M c3561S 1) c3561tr.values = true := by
  decide +kernel
theorem c3561t_closed : every (GhostNGram.checkLocal c3561M c3561S 1) c3561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c3561tl c3561tr (by decide +kernel) c3561tl_closed c3561tr_closed
noncomputable def c3561 : VerifiedNonhalting4 := ⟨c3561M,
  GhostNGram.check_neverHalts c3561M c3561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3561t_closed)⟩
noncomputable def c3562M : Machine 4 := unpackMachine4 25024775297
noncomputable def c3562tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cc3cf3030cc3c333f0ccfcfc0f00c000c330303cfc3f00c
noncomputable def c3562tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf083ffd3fff7fffdfff3000f103f303fcc3ff33c0fd
noncomputable def c3562tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259020) c3562tll c3562tlr
noncomputable def c3562trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff3fffcff3f303fcc3ff300fcc33f30c3ccf0f3fc3ccf3f3
noncomputable def c3562trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3fffc3ff03ffccffff03fc03fff00fc00ff303fcc3ff
noncomputable def c3562tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49215) c3562trl c3562trr
noncomputable def c3562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245811) c3562tl c3562tr
noncomputable def c3562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c3562t⟩
theorem c3562tll_closed : every (GhostNGram.checkLocal c3562M c3562S 2) c3562tll.values = true := by
  decide +kernel
theorem c3562tlr_closed : every (GhostNGram.checkLocal c3562M c3562S 2) c3562tlr.values = true := by
  decide +kernel
theorem c3562tl_closed : every (GhostNGram.checkLocal c3562M c3562S 2) c3562tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259020) c3562tll c3562tlr (by decide +kernel) c3562tll_closed c3562tlr_closed
theorem c3562trl_closed : every (GhostNGram.checkLocal c3562M c3562S 2) c3562trl.values = true := by
  decide +kernel
theorem c3562trr_closed : every (GhostNGram.checkLocal c3562M c3562S 2) c3562trr.values = true := by
  decide +kernel
theorem c3562tr_closed : every (GhostNGram.checkLocal c3562M c3562S 2) c3562tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49215) c3562trl c3562trr (by decide +kernel) c3562trl_closed c3562trr_closed
theorem c3562t_closed : every (GhostNGram.checkLocal c3562M c3562S 2) c3562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245811) c3562tl c3562tr (by decide +kernel) c3562tl_closed c3562tr_closed
noncomputable def c3562 : VerifiedNonhalting4 := ⟨c3562M,
  GhostNGram.check_neverHalts c3562M c3562S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3562t_closed)⟩
noncomputable def c3563M : Machine 4 := unpackMachine4 25024791297
noncomputable def c3563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c2cf0b0f103f70fd3333ccc00c0c30f0300f1
noncomputable def c3563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fcff3ffcf03ff3cc3f3ff0b03333cf3f3
noncomputable def c3563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c3563tl c3563tr
noncomputable def c3563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3563t⟩
theorem c3563tl_closed : every (GhostNGram.checkLocal c3563M c3563S 1) c3563tl.values = true := by
  decide +kernel
theorem c3563tr_closed : every (GhostNGram.checkLocal c3563M c3563S 1) c3563tr.values = true := by
  decide +kernel
theorem c3563t_closed : every (GhostNGram.checkLocal c3563M c3563S 1) c3563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c3563tl c3563tr (by decide +kernel) c3563tl_closed c3563tr_closed
noncomputable def c3563 : VerifiedNonhalting4 := ⟨c3563M,
  GhostNGram.check_neverHalts c3563M c3563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3563t_closed)⟩
noncomputable def c3564M : Machine 4 := unpackMachine4 25024695437
noncomputable def c3564tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3c33f033cffc3c3c3cf0cf0f3c033000c3c30fcc0ff0
noncomputable def c3564tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ffff343c20fcfccd0f340f13ff3ffc3334fcd
noncomputable def c3564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c3564tl c3564tr
noncomputable def c3564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3564t⟩
theorem c3564tl_closed : every (GhostNGram.checkLocal c3564M c3564S 1) c3564tl.values = true := by
  decide +kernel
theorem c3564tr_closed : every (GhostNGram.checkLocal c3564M c3564S 1) c3564tr.values = true := by
  decide +kernel
theorem c3564t_closed : every (GhostNGram.checkLocal c3564M c3564S 1) c3564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c3564tl c3564tr (by decide +kernel) c3564tl_closed c3564tr_closed
noncomputable def c3564 : VerifiedNonhalting4 := ⟨c3564M,
  GhostNGram.check_neverHalts c3564M c3564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3564t_closed)⟩
noncomputable def c3565M : Machine 4 := unpackMachine4 25024703437
noncomputable def c3565tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3403103c4ffc33f3cfcfff0f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c3565tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc33f03fc3f30f080f300fffcdf334fcdfc37c0d0c34f0d33340c2
noncomputable def c3565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c3565tl c3565tr
noncomputable def c3565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3565t⟩
theorem c3565tl_closed : every (GhostNGram.checkLocal c3565M c3565S 1) c3565tl.values = true := by
  decide +kernel
theorem c3565tr_closed : every (GhostNGram.checkLocal c3565M c3565S 1) c3565tr.values = true := by
  decide +kernel
theorem c3565t_closed : every (GhostNGram.checkLocal c3565M c3565S 1) c3565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c3565tl c3565tr (by decide +kernel) c3565tl_closed c3565tr_closed
noncomputable def c3565 : VerifiedNonhalting4 := ⟨c3565M,
  GhostNGram.check_neverHalts c3565M c3565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3565t_closed)⟩
noncomputable def c3566M : Machine 4 := unpackMachine4 25024775437
noncomputable def c3566t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc0fff3f40f133f43c23ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c3566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3566t⟩
theorem c3566t_closed : every (GhostNGram.checkLocal c3566M c3566S 1) c3566t.values = true := by
  decide +kernel
noncomputable def c3566 : VerifiedNonhalting4 := ⟨c3566M,
  GhostNGram.check_neverHalts c3566M c3566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3566t_closed)⟩
noncomputable def c3567M : Machine 4 := unpackMachine4 25024783437
noncomputable def c3567tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13ff3ffc03c4cfc00c3c30f0f3cfc
noncomputable def c3567tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f303ffffdf3f43fd3ff43c2
noncomputable def c3567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3567tl c3567tr
noncomputable def c3567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3567t⟩
theorem c3567tl_closed : every (GhostNGram.checkLocal c3567M c3567S 1) c3567tl.values = true := by
  decide +kernel
theorem c3567tr_closed : every (GhostNGram.checkLocal c3567M c3567S 1) c3567tr.values = true := by
  decide +kernel
theorem c3567t_closed : every (GhostNGram.checkLocal c3567M c3567S 1) c3567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3567tl c3567tr (by decide +kernel) c3567tl_closed c3567tr_closed
noncomputable def c3567 : VerifiedNonhalting4 := ⟨c3567M,
  GhostNGram.check_neverHalts c3567M c3567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3567t_closed)⟩
noncomputable def c3568M : Machine 4 := unpackMachine4 25024719457
noncomputable def c3568t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3f330ffc0d00c0cfc03c43c2
noncomputable def c3568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3568t⟩
theorem c3568t_closed : every (GhostNGram.checkLocal c3568M c3568S 1) c3568t.values = true := by
  decide +kernel
noncomputable def c3568 : VerifiedNonhalting4 := ⟨c3568M,
  GhostNGram.check_neverHalts c3568M c3568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3568t_closed)⟩
noncomputable def c3569M : Machine 4 := unpackMachine4 25024759457
noncomputable def c3569tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffdf0f4cfdf3f4ffc00c3c3033f00f1
noncomputable def c3569tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0cc3f3f0fccff
noncomputable def c3569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c3569tl c3569tr
noncomputable def c3569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3569t⟩
theorem c3569tl_closed : every (GhostNGram.checkLocal c3569M c3569S 1) c3569tl.values = true := by
  decide +kernel
theorem c3569tr_closed : every (GhostNGram.checkLocal c3569M c3569S 1) c3569tr.values = true := by
  decide +kernel
theorem c3569t_closed : every (GhostNGram.checkLocal c3569M c3569S 1) c3569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c3569tl c3569tr (by decide +kernel) c3569tl_closed c3569tr_closed
noncomputable def c3569 : VerifiedNonhalting4 := ⟨c3569M,
  GhostNGram.check_neverHalts c3569M c3569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3569t_closed)⟩
noncomputable def c3570M : Machine 4 := unpackMachine4 25024775457
noncomputable def c3570t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f083f303c403033f3c3d
noncomputable def c3570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3570t⟩
theorem c3570t_closed : every (GhostNGram.checkLocal c3570M c3570S 1) c3570t.values = true := by
  decide +kernel
noncomputable def c3570 : VerifiedNonhalting4 := ⟨c3570M,
  GhostNGram.check_neverHalts c3570M c3570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3570t_closed)⟩
noncomputable def c3571M : Machine 4 := unpackMachine4 25024783457
noncomputable def c3571t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0fcc0fffff43fd3ff43c233f43f1f0f4ffc00c0cfc03c7cfd
noncomputable def c3571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3571t⟩
theorem c3571t_closed : every (GhostNGram.checkLocal c3571M c3571S 1) c3571t.values = true := by
  decide +kernel
noncomputable def c3571 : VerifiedNonhalting4 := ⟨c3571M,
  GhostNGram.check_neverHalts c3571M c3571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3571t_closed)⟩
noncomputable def c3572M : Machine 4 := unpackMachine4 25024799457
noncomputable def c3572t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc0ff0f083f333ffc3df3f4ffc00c0cfc03c7ffd
noncomputable def c3572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3572t⟩
theorem c3572t_closed : every (GhostNGram.checkLocal c3572M c3572S 1) c3572t.values = true := by
  decide +kernel
noncomputable def c3572 : VerifiedNonhalting4 := ⟨c3572M,
  GhostNGram.check_neverHalts c3572M c3572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3572t_closed)⟩
noncomputable def c3573M : Machine 4 := unpackMachine4 25027847477
noncomputable def c3573tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c23f0bcf1c3c4cf10f08cfcf3f00fc00c3030c3f00f1
noncomputable def c3573tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffcfccff3ffccfceff383ce303bc0ecf383f3
noncomputable def c3573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c3573tl c3573tr
noncomputable def c3573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3573t⟩
theorem c3573tl_closed : every (GhostNGram.checkLocal c3573M c3573S 1) c3573tl.values = true := by
  decide +kernel
theorem c3573tr_closed : every (GhostNGram.checkLocal c3573M c3573S 1) c3573tr.values = true := by
  decide +kernel
theorem c3573t_closed : every (GhostNGram.checkLocal c3573M c3573S 1) c3573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c3573tl c3573tr (by decide +kernel) c3573tl_closed c3573tr_closed
noncomputable def c3573 : VerifiedNonhalting4 := ⟨c3573M,
  GhostNGram.check_neverHalts c3573M c3573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3573t_closed)⟩
noncomputable def c3574M : Machine 4 := unpackMachine4 25053447477
noncomputable def c3574t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3f330fc3c200c0cfc03c7c0e
noncomputable def c3574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3574t⟩
theorem c3574t_closed : every (GhostNGram.checkLocal c3574M c3574S 1) c3574t.values = true := by
  decide +kernel
noncomputable def c3574 : VerifiedNonhalting4 := ⟨c3574M,
  GhostNGram.check_neverHalts c3574M c3574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3574t_closed)⟩
noncomputable def c3575M : Machine 4 := unpackMachine4 25075847477
noncomputable def c3575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xfff0f83f303c403033f03c2
noncomputable def c3575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3575t⟩
theorem c3575t_closed : every (GhostNGram.checkLocal c3575M c3575S 1) c3575t.values = true := by
  decide +kernel
noncomputable def c3575 : VerifiedNonhalting4 := ⟨c3575M,
  GhostNGram.check_neverHalts c3575M c3575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3575t_closed)⟩
noncomputable def c3576M : Machine 4 := unpackMachine4 25082247477
noncomputable def c3576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3fffff83fe3ff83f333f83c2f0f8ffc00c0cfc03c7cfe
noncomputable def c3576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3576t⟩
theorem c3576t_closed : every (GhostNGram.checkLocal c3576M c3576S 1) c3576t.values = true := by
  decide +kernel
noncomputable def c3576 : VerifiedNonhalting4 := ⟨c3576M,
  GhostNGram.check_neverHalts c3576M c3576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3576t_closed)⟩
noncomputable def c3577M : Machine 4 := unpackMachine4 25085447477
noncomputable def c3577t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc0fffff83f333fc3c2f0f8ffc00c0cfc03c7cfe
noncomputable def c3577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3577t⟩
theorem c3577t_closed : every (GhostNGram.checkLocal c3577M c3577S 1) c3577t.values = true := by
  decide +kernel
noncomputable def c3577 : VerifiedNonhalting4 := ⟨c3577M,
  GhostNGram.check_neverHalts c3577M c3577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3577t_closed)⟩
noncomputable def c3578M : Machine 4 := unpackMachine4 25024647497
noncomputable def c3578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc3c20fccffc00c0cfc03c7c3f
noncomputable def c3578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3578t⟩
theorem c3578t_closed : every (GhostNGram.checkLocal c3578M c3578S 1) c3578t.values = true := by
  decide +kernel
noncomputable def c3578 : VerifiedNonhalting4 := ⟨c3578M,
  GhostNGram.check_neverHalts c3578M c3578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3578t_closed)⟩
noncomputable def c3579M : Machine 4 := unpackMachine4 25050247577
noncomputable def c3579t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc0f303383ce0fcc0f10c08cfc00c0c3c3ff03c2
noncomputable def c3579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3579t⟩
theorem c3579t_closed : every (GhostNGram.checkLocal c3579M c3579S 1) c3579t.values = true := by
  decide +kernel
noncomputable def c3579 : VerifiedNonhalting4 := ⟨c3579M,
  GhostNGram.check_neverHalts c3579M c3579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3579t_closed)⟩
noncomputable def c3580M : Machine 4 := unpackMachine4 25088655237
noncomputable def c3580t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ffff303ff3f3ff083f33fcf3c2f3343c2c3c4030c0300f13334fc2
noncomputable def c3580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3580t⟩
theorem c3580t_closed : every (GhostNGram.checkLocal c3580M c3580S 1) c3580t.values = true := by
  decide +kernel
noncomputable def c3580 : VerifiedNonhalting4 := ⟨c3580M,
  GhostNGram.check_neverHalts c3580M c3580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3580t_closed)⟩
noncomputable def c3581M : Machine 4 := unpackMachine4 25088655337
noncomputable def c3581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcccd0f083f3c0300f100c0c3000300cd
noncomputable def c3581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3581t⟩
theorem c3581t_closed : every (GhostNGram.checkLocal c3581M c3581S 1) c3581t.values = true := by
  decide +kernel
noncomputable def c3581 : VerifiedNonhalting4 := ⟨c3581M,
  GhostNGram.check_neverHalts c3581M c3581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3581t_closed)⟩
noncomputable def c3582M : Machine 4 := unpackMachine4 25088655437
noncomputable def c3582tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccdc0f00f100c0c3000f30f1
noncomputable def c3582tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff3fcfff303fc3f3cf08fc2ff0b3f3
noncomputable def c3582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c3582tl c3582tr
noncomputable def c3582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3582t⟩
theorem c3582tl_closed : every (GhostNGram.checkLocal c3582M c3582S 1) c3582tl.values = true := by
  decide +kernel
theorem c3582tr_closed : every (GhostNGram.checkLocal c3582M c3582S 1) c3582tr.values = true := by
  decide +kernel
theorem c3582t_closed : every (GhostNGram.checkLocal c3582M c3582S 1) c3582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c3582tl c3582tr (by decide +kernel) c3582tl_closed c3582tr_closed
noncomputable def c3582 : VerifiedNonhalting4 := ⟨c3582M,
  GhostNGram.check_neverHalts c3582M c3582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3582t_closed)⟩
noncomputable def c3583M : Machine 4 := unpackMachine4 25088655537
noncomputable def c3583tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fc03f30fc0ff0ff000c0cf00fc303c
noncomputable def c3583tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f303fcfcd0fc4ccd0f343c2
noncomputable def c3583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3583tl c3583tr
noncomputable def c3583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3583t⟩
theorem c3583tl_closed : every (GhostNGram.checkLocal c3583M c3583S 1) c3583tl.values = true := by
  decide +kernel
theorem c3583tr_closed : every (GhostNGram.checkLocal c3583M c3583S 1) c3583tr.values = true := by
  decide +kernel
theorem c3583t_closed : every (GhostNGram.checkLocal c3583M c3583S 1) c3583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3583tl c3583tr (by decide +kernel) c3583tl_closed c3583tr_closed
noncomputable def c3583 : VerifiedNonhalting4 := ⟨c3583M,
  GhostNGram.check_neverHalts c3583M c3583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3583t_closed)⟩
noncomputable def c3584M : Machine 4 := unpackMachine4 25091871217
noncomputable def c3584t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ffff303ff3f3c0383f33fccfc20f0b3c2333403003c70f1f337fc2
noncomputable def c3584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3584t⟩
theorem c3584t_closed : every (GhostNGram.checkLocal c3584M c3584S 1) c3584t.values = true := by
  decide +kernel
noncomputable def c3584 : VerifiedNonhalting4 := ⟨c3584M,
  GhostNGram.check_neverHalts c3584M c3584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3584t_closed)⟩
noncomputable def c3585M : Machine 4 := unpackMachine4 25107871217
noncomputable def c3585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc00ec0383f30334ccd00c0c3003c43c2
noncomputable def c3585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3585t⟩
theorem c3585t_closed : every (GhostNGram.checkLocal c3585M c3585S 1) c3585t.values = true := by
  decide +kernel
noncomputable def c3585 : VerifiedNonhalting4 := ⟨c3585M,
  GhostNGram.check_neverHalts c3585M c3585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3585t_closed)⟩
noncomputable def c3586M : Machine 4 := unpackMachine4 25123871217
noncomputable def c3586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf08ccdf3343c2c3c40cd00c0c3003c70cd
noncomputable def c3586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff3fcfff303fc3f3ff0803ec0fb3f3
noncomputable def c3586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c3586tl c3586tr
noncomputable def c3586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3586t⟩
theorem c3586tl_closed : every (GhostNGram.checkLocal c3586M c3586S 1) c3586tl.values = true := by
  decide +kernel
theorem c3586tr_closed : every (GhostNGram.checkLocal c3586M c3586S 1) c3586tr.values = true := by
  decide +kernel
theorem c3586t_closed : every (GhostNGram.checkLocal c3586M c3586S 1) c3586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c3586tl c3586tr (by decide +kernel) c3586tl_closed c3586tr_closed
noncomputable def c3586 : VerifiedNonhalting4 := ⟨c3586M,
  GhostNGram.check_neverHalts c3586M c3586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3586t_closed)⟩
noncomputable def c3587M : Machine 4 := unpackMachine4 25139871217
noncomputable def c3587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd0fc4ccd0f34ff000c0cf00fc00f1
noncomputable def c3587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f303fc3fec0f80fec3fb3fe
noncomputable def c3587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c3587tl c3587tr
noncomputable def c3587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3587t⟩
theorem c3587tl_closed : every (GhostNGram.checkLocal c3587M c3587S 1) c3587tl.values = true := by
  decide +kernel
theorem c3587tr_closed : every (GhostNGram.checkLocal c3587M c3587S 1) c3587tr.values = true := by
  decide +kernel
theorem c3587t_closed : every (GhostNGram.checkLocal c3587M c3587S 1) c3587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c3587tl c3587tr (by decide +kernel) c3587tl_closed c3587tr_closed
noncomputable def c3587 : VerifiedNonhalting4 := ⟨c3587M,
  GhostNGram.check_neverHalts c3587M c3587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3587t_closed)⟩
noncomputable def c3588M : Machine 4 := unpackMachine4 25107879217
noncomputable def c3588tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330d003c7300d3c034f330000c03330cccc33031
noncomputable def c3588tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf083ccdcf334cccd3cc3430cd03337cccd
noncomputable def c3588tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209677) c3588tll c3588tlr
noncomputable def c3588trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf30c3cf30f3033ccc0f3f0338c033f00cfc0f3
noncomputable def c3588trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff033f30cfcc03f0f3cf3cf300fcc033f
noncomputable def c3588tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249075) c3588trl c3588trr
noncomputable def c3588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c3588tl c3588tr
noncomputable def c3588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c3588t⟩
theorem c3588tll_closed : every (GhostNGram.checkLocal c3588M c3588S 2) c3588tll.values = true := by
  decide +kernel
theorem c3588tlr_closed : every (GhostNGram.checkLocal c3588M c3588S 2) c3588tlr.values = true := by
  decide +kernel
theorem c3588tl_closed : every (GhostNGram.checkLocal c3588M c3588S 2) c3588tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209677) c3588tll c3588tlr (by decide +kernel) c3588tll_closed c3588tlr_closed
theorem c3588trl_closed : every (GhostNGram.checkLocal c3588M c3588S 2) c3588trl.values = true := by
  decide +kernel
theorem c3588trr_closed : every (GhostNGram.checkLocal c3588M c3588S 2) c3588trr.values = true := by
  decide +kernel
theorem c3588tr_closed : every (GhostNGram.checkLocal c3588M c3588S 2) c3588tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249075) c3588trl c3588trr (by decide +kernel) c3588trl_closed c3588trr_closed
theorem c3588t_closed : every (GhostNGram.checkLocal c3588M c3588S 2) c3588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c3588tl c3588tr (by decide +kernel) c3588tl_closed c3588tr_closed
noncomputable def c3588 : VerifiedNonhalting4 := ⟨c3588M,
  GhostNGram.check_neverHalts c3588M c3588S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3588t_closed)⟩
noncomputable def c3589M : Machine 4 := unpackMachine4 25139879217
noncomputable def c3589tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf03fbffcd00f083fcd3cf37f3cd3ff3430cd3c037f00dcc0c400303cfc3f3f0003c7f0cd
noncomputable def c3589tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3fff03fcc3fff00fffff3300fc00ff0ffccf3f3fcfcff0f30c3ccf0f300fccfff3
noncomputable def c3589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245811) c3589tl c3589tr
noncomputable def c3589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c3589t⟩
theorem c3589tl_closed : every (GhostNGram.checkLocal c3589M c3589S 2) c3589tl.values = true := by
  decide +kernel
theorem c3589tr_closed : every (GhostNGram.checkLocal c3589M c3589S 2) c3589tr.values = true := by
  decide +kernel
theorem c3589t_closed : every (GhostNGram.checkLocal c3589M c3589S 2) c3589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245811) c3589tl c3589tr (by decide +kernel) c3589tl_closed c3589tr_closed
noncomputable def c3589 : VerifiedNonhalting4 := ⟨c3589M,
  GhostNGram.check_neverHalts c3589M c3589S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3589t_closed)⟩
noncomputable def c3590M : Machine 4 := unpackMachine4 25123911217
noncomputable def c3590tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd30340cd3334ff000c0c3033c00f1
noncomputable def c3590tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f303fc33e0c083c200f80f3
noncomputable def c3590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c3590tl c3590tr
noncomputable def c3590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3590t⟩
theorem c3590tl_closed : every (GhostNGram.checkLocal c3590M c3590S 1) c3590tl.values = true := by
  decide +kernel
theorem c3590tr_closed : every (GhostNGram.checkLocal c3590M c3590S 1) c3590tr.values = true := by
  decide +kernel
theorem c3590t_closed : every (GhostNGram.checkLocal c3590M c3590S 1) c3590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c3590tl c3590tr (by decide +kernel) c3590tl_closed c3590tr_closed
noncomputable def c3590 : VerifiedNonhalting4 := ⟨c3590M,
  GhostNGram.check_neverHalts c3590M c3590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3590t_closed)⟩
noncomputable def c3591M : Machine 4 := unpackMachine4 25088735337
noncomputable def c3591t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff33f43c20fcfc0c00c000c30300f1
noncomputable def c3591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3591t⟩
theorem c3591t_closed : every (GhostNGram.checkLocal c3591M c3591S 1) c3591t.values = true := by
  decide +kernel
noncomputable def c3591 : VerifiedNonhalting4 := ⟨c3591M,
  GhostNGram.check_neverHalts c3591M c3591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3591t_closed)⟩
noncomputable def c3592M : Machine 4 := unpackMachine4 25088735537
noncomputable def c3592t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc3f303fcffd0fc4cfd0f0bffc0ff0ffc33f00300fc3c3cf3f00f1
noncomputable def c3592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3592t⟩
theorem c3592t_closed : every (GhostNGram.checkLocal c3592M c3592S 1) c3592t.values = true := by
  decide +kernel
noncomputable def c3592 : VerifiedNonhalting4 := ⟨c3592M,
  GhostNGram.check_neverHalts c3592M c3592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3592t_closed)⟩
noncomputable def c3593M : Machine 4 := unpackMachine4 25123951217
noncomputable def c3593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f0bc3e0fcccfd00c3c3003c7cfd
noncomputable def c3593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3593t⟩
theorem c3593t_closed : every (GhostNGram.checkLocal c3593M c3593S 1) c3593t.values = true := by
  decide +kernel
noncomputable def c3593 : VerifiedNonhalting4 := ⟨c3593M,
  GhostNGram.check_neverHalts c3593M c3593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3593t_closed)⟩
noncomputable def c3594M : Machine 4 := unpackMachine4 25088759217
noncomputable def c3594t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc3c20fcccfd00c00f13ff7c3f
noncomputable def c3594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3594t⟩
theorem c3594t_closed : every (GhostNGram.checkLocal c3594M c3594S 1) c3594t.values = true := by
  decide +kernel
noncomputable def c3594 : VerifiedNonhalting4 := ⟨c3594M,
  GhostNGram.check_neverHalts c3594M c3594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3594t_closed)⟩
noncomputable def c3595M : Machine 4 := unpackMachine4 25088775377
noncomputable def c3595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc0f30c083c20fccc3d33f43cc00c00cc03c4ffd
noncomputable def c3595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3595t⟩
theorem c3595t_closed : every (GhostNGram.checkLocal c3595M c3595S 1) c3595t.values = true := by
  decide +kernel
noncomputable def c3595 : VerifiedNonhalting4 := ⟨c3595M,
  GhostNGram.check_neverHalts c3595M c3595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3595t_closed)⟩
noncomputable def c3596M : Machine 4 := unpackMachine4 25088775437
noncomputable def c3596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc0fff3f40f133f43c23ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c3596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3596t⟩
theorem c3596t_closed : every (GhostNGram.checkLocal c3596M c3596S 1) c3596t.values = true := by
  decide +kernel
noncomputable def c3596 : VerifiedNonhalting4 := ⟨c3596M,
  GhostNGram.check_neverHalts c3596M c3596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3596t_closed)⟩
noncomputable def c3597M : Machine 4 := unpackMachine4 25155847457
noncomputable def c3597tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff083c2cf08fc230c40f100c003cc0f30f1
noncomputable def c3597tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff3fcfff303fc3f3c338ccef33b3f3
noncomputable def c3597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c3597tl c3597tr
noncomputable def c3597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3597t⟩
theorem c3597tl_closed : every (GhostNGram.checkLocal c3597M c3597S 1) c3597tl.values = true := by
  decide +kernel
theorem c3597tr_closed : every (GhostNGram.checkLocal c3597M c3597S 1) c3597tr.values = true := by
  decide +kernel
theorem c3597t_closed : every (GhostNGram.checkLocal c3597M c3597S 1) c3597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c3597tl c3597tr (by decide +kernel) c3597tl_closed c3597tr_closed
noncomputable def c3597 : VerifiedNonhalting4 := ⟨c3597M,
  GhostNGram.check_neverHalts c3597M c3597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3597t_closed)⟩
noncomputable def c3598M : Machine 4 := unpackMachine4 25159055217
noncomputable def c3598t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ffff303ff3f3f3383f33fcffc2cf08fc2c03403003c70f10f08cce
noncomputable def c3598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3598t⟩
theorem c3598t_closed : every (GhostNGram.checkLocal c3598M c3598S 1) c3598t.values = true := by
  decide +kernel
noncomputable def c3598 : VerifiedNonhalting4 := ⟨c3598M,
  GhostNGram.check_neverHalts c3598M c3598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3598t_closed)⟩
noncomputable def c3599M : Machine 4 := unpackMachine4 25159095217
noncomputable def c3599t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f303fc0cd0f08cce03c700d00c0c300cc330d
noncomputable def c3599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3599t⟩
theorem c3599t_closed : every (GhostNGram.checkLocal c3599M c3599S 1) c3599t.values = true := by
  decide +kernel
noncomputable def c3599 : VerifiedNonhalting4 := ⟨c3599M,
  GhostNGram.check_neverHalts c3599M c3599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3599t_closed)⟩
noncomputable def c3600M : Machine 4 := unpackMachine4 25159175217
noncomputable def c3600t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc3f303fcccecff43c23f3b0fd0fc703d3fc003033c03f003c43fd
noncomputable def c3600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3600t⟩
theorem c3600t_closed : every (GhostNGram.checkLocal c3600M c3600S 1) c3600t.values = true := by
  decide +kernel
noncomputable def c3600 : VerifiedNonhalting4 := ⟨c3600M,
  GhostNGram.check_neverHalts c3600M c3600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3600t_closed)⟩
noncomputable def c3601M : Machine 4 := unpackMachine4 25171847377
noncomputable def c3601t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff00fccc03f00cccf00e0c33830f300f080c020c308030c000c0300c003c4000e
noncomputable def c3601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c3601t⟩
theorem c3601t_closed : every (GhostNGram.checkLocal c3601M c3601S 2) c3601t.values = true := by
  decide +kernel
noncomputable def c3601 : VerifiedNonhalting4 := ⟨c3601M,
  GhostNGram.check_neverHalts c3601M c3601S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3601t_closed)⟩
noncomputable def c3602M : Machine 4 := unpackMachine4 25187847237
noncomputable def c3602tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c23f0bcf1c3c4cf10f08cccf33300c00c3030f0300f1
noncomputable def c3602tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffcfccff3ffccffefff83fe33fbcfecff83f3
noncomputable def c3602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c3602tl c3602tr
noncomputable def c3602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3602t⟩
theorem c3602tl_closed : every (GhostNGram.checkLocal c3602M c3602S 1) c3602tl.values = true := by
  decide +kernel
theorem c3602tr_closed : every (GhostNGram.checkLocal c3602M c3602S 1) c3602tr.values = true := by
  decide +kernel
theorem c3602t_closed : every (GhostNGram.checkLocal c3602M c3602S 1) c3602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c3602tl c3602tr (by decide +kernel) c3602tl_closed c3602tr_closed
noncomputable def c3602 : VerifiedNonhalting4 := ⟨c3602M,
  GhostNGram.check_neverHalts c3602M c3602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3602t_closed)⟩
noncomputable def c3603M : Machine 4 := unpackMachine4 25187847277
noncomputable def c3603tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff083c2cf08fc2c3c700200c3c0c03c4c02
noncomputable def c3603tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff3fcfff303fc3f3f3f8033c0cf3f3
noncomputable def c3603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3603tl c3603tr
noncomputable def c3603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3603t⟩
theorem c3603tl_closed : every (GhostNGram.checkLocal c3603M c3603S 1) c3603tl.values = true := by
  decide +kernel
theorem c3603tr_closed : every (GhostNGram.checkLocal c3603M c3603S 1) c3603tr.values = true := by
  decide +kernel
theorem c3603t_closed : every (GhostNGram.checkLocal c3603M c3603S 1) c3603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3603tl c3603tr (by decide +kernel) c3603tl_closed c3603tr_closed
noncomputable def c3603 : VerifiedNonhalting4 := ⟨c3603M,
  GhostNGram.check_neverHalts c3603M c3603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3603t_closed)⟩
noncomputable def c3604M : Machine 4 := unpackMachine4 25187847297
noncomputable def c3604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc20f0b3c23f0b0f100c3c0c03c4c02
noncomputable def c3604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ffff303ff3f3f3fb0330fccff3
noncomputable def c3604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3604tl c3604tr
noncomputable def c3604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3604t⟩
theorem c3604tl_closed : every (GhostNGram.checkLocal c3604M c3604S 1) c3604tl.values = true := by
  decide +kernel
theorem c3604tr_closed : every (GhostNGram.checkLocal c3604M c3604S 1) c3604tr.values = true := by
  decide +kernel
theorem c3604t_closed : every (GhostNGram.checkLocal c3604M c3604S 1) c3604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3604tl c3604tr (by decide +kernel) c3604tl_closed c3604tr_closed
noncomputable def c3604 : VerifiedNonhalting4 := ⟨c3604M,
  GhostNGram.check_neverHalts c3604M c3604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3604t_closed)⟩
noncomputable def c3605M : Machine 4 := unpackMachine4 25187847337
noncomputable def c3605t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f08cfe0fcfc0c00c000c30300f1
noncomputable def c3605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3605t⟩
theorem c3605t_closed : every (GhostNGram.checkLocal c3605M c3605S 1) c3605t.values = true := by
  decide +kernel
noncomputable def c3605 : VerifiedNonhalting4 := ⟨c3605M,
  GhostNGram.check_neverHalts c3605M c3605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3605t_closed)⟩
noncomputable def c3606M : Machine 4 := unpackMachine4 25187847397
noncomputable def c3606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3f330fc3c200c3c0c03c4cfe
noncomputable def c3606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3606t⟩
theorem c3606t_closed : every (GhostNGram.checkLocal c3606M c3606S 1) c3606t.values = true := by
  decide +kernel
noncomputable def c3606 : VerifiedNonhalting4 := ⟨c3606M,
  GhostNGram.check_neverHalts c3606M c3606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3606t_closed)⟩
noncomputable def c3607M : Machine 4 := unpackMachine4 25187847457
noncomputable def c3607t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff33fbcfe0fcc0f100c3c3cf0c43c2
noncomputable def c3607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3607t⟩
theorem c3607t_closed : every (GhostNGram.checkLocal c3607M c3607S 1) c3607t.values = true := by
  decide +kernel
noncomputable def c3607 : VerifiedNonhalting4 := ⟨c3607M,
  GhostNGram.check_neverHalts c3607M c3607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3607t_closed)⟩
noncomputable def c3608M : Machine 4 := unpackMachine4 25187847477
noncomputable def c3608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc2f0083c2cf0b0f100c3c3c03c4c02
noncomputable def c3608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff3fcfff303fc3f333fbcfec0cf3f3
noncomputable def c3608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c3608tl c3608tr
noncomputable def c3608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3608t⟩
theorem c3608tl_closed : every (GhostNGram.checkLocal c3608M c3608S 1) c3608tl.values = true := by
  decide +kernel
theorem c3608tr_closed : every (GhostNGram.checkLocal c3608M c3608S 1) c3608tr.values = true := by
  decide +kernel
theorem c3608t_closed : every (GhostNGram.checkLocal c3608M c3608S 1) c3608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c3608tl c3608tr (by decide +kernel) c3608tl_closed c3608tr_closed
noncomputable def c3608 : VerifiedNonhalting4 := ⟨c3608M,
  GhostNGram.check_neverHalts c3608M c3608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3608t_closed)⟩
noncomputable def c3609M : Machine 4 := unpackMachine4 25187847497
noncomputable def c3609tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff083c2cf08fc2c3c4c0200c3c3c03c7c02
noncomputable def c3609tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff3fcfff303fc3f3f3fb033f0cf3f3
noncomputable def c3609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3609tl c3609tr
noncomputable def c3609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3609t⟩
theorem c3609tl_closed : every (GhostNGram.checkLocal c3609M c3609S 1) c3609tl.values = true := by
  decide +kernel
theorem c3609tr_closed : every (GhostNGram.checkLocal c3609M c3609S 1) c3609tr.values = true := by
  decide +kernel
theorem c3609t_closed : every (GhostNGram.checkLocal c3609M c3609S 1) c3609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3609tl c3609tr (by decide +kernel) c3609tl_closed c3609tr_closed
noncomputable def c3609 : VerifiedNonhalting4 := ⟨c3609M,
  GhostNGram.check_neverHalts c3609M c3609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3609t_closed)⟩
noncomputable def c3610M : Machine 4 := unpackMachine4 25187847537
noncomputable def c3610t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc3f303fccfe0fc43c23ffbffc0ff0ffc33f00300fc3c3cf3f00f1
noncomputable def c3610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3610t⟩
theorem c3610t_closed : every (GhostNGram.checkLocal c3610M c3610S 1) c3610t.values = true := by
  decide +kernel
noncomputable def c3610 : VerifiedNonhalting4 := ⟨c3610M,
  GhostNGram.check_neverHalts c3610M c3610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3610t_closed)⟩
noncomputable def c3611M : Machine 4 := unpackMachine4 25187847577
noncomputable def c3611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff33f83f303c4030f0f03c2
noncomputable def c3611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3611t⟩
theorem c3611t_closed : every (GhostNGram.checkLocal c3611M c3611S 1) c3611t.values = true := by
  decide +kernel
noncomputable def c3611 : VerifiedNonhalting4 := ⟨c3611M,
  GhostNGram.check_neverHalts c3611M c3611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3611t_closed)⟩
noncomputable def c3612M : Machine 4 := unpackMachine4 25187847597
noncomputable def c3612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc0ff3ff83f333fc0f10f0bcfc00c3c3cfff0cfe
noncomputable def c3612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3612t⟩
theorem c3612t_closed : every (GhostNGram.checkLocal c3612M c3612S 1) c3612t.values = true := by
  decide +kernel
noncomputable def c3612 : VerifiedNonhalting4 := ⟨c3612M,
  GhostNGram.check_neverHalts c3612M c3612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3612t_closed)⟩
noncomputable def c3613M : Machine 4 := unpackMachine4 25203847377
noncomputable def c3613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc0f333f8ffe0fcc3020f083cc00c00cc03c4c3e
noncomputable def c3613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3613t⟩
theorem c3613t_closed : every (GhostNGram.checkLocal c3613M c3613S 1) c3613t.values = true := by
  decide +kernel
noncomputable def c3613 : VerifiedNonhalting4 := ⟨c3613M,
  GhostNGram.check_neverHalts c3613M c3613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3613t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part188
