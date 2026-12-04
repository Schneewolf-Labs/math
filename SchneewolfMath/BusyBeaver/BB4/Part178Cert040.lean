import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part178
noncomputable def c3483M : Machine 4 := unpackMachine4 25455429217
noncomputable def c3483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfe3ff833e0cc8c3e3cf8ccd0f340f100c00f00fc4fcd
noncomputable def c3483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfffcfccff0ffcff3ffcfcf3fccccf30fcfc3f
noncomputable def c3483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c3483tl c3483tr
noncomputable def c3483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3483t⟩
theorem c3483tl_closed : every (GhostNGram.checkLocal c3483M c3483S 1) c3483tl.values = true := by
  decide +kernel
theorem c3483tr_closed : every (GhostNGram.checkLocal c3483M c3483S 1) c3483tr.values = true := by
  decide +kernel
theorem c3483t_closed : every (GhostNGram.checkLocal c3483M c3483S 1) c3483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c3483tl c3483tr (by decide +kernel) c3483tl_closed c3483tr_closed
noncomputable def c3483 : VerifiedNonhalting4 := ⟨c3483M,
  GhostNGram.check_neverHalts c3483M c3483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3483t_closed)⟩
noncomputable def c3484M : Machine 4 := unpackMachine4 1135589217
noncomputable def c3484t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3f3ccff3fcccf3ef0cccf330f8fcd0cc8ccd00c00f10f3433e
noncomputable def c3484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3484t⟩
theorem c3484t_closed : every (GhostNGram.checkLocal c3484M c3484S 1) c3484t.values = true := by
  decide +kernel
noncomputable def c3484 : VerifiedNonhalting4 := ⟨c3484M,
  GhostNGram.check_neverHalts c3484M c3484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3484t_closed)⟩
noncomputable def c3485M : Machine 4 := unpackMachine4 1135749217
noncomputable def c3485tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc833203c83cd00c00f13334fcd
noncomputable def c3485tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcff330cf8f3ef0cccf3
noncomputable def c3485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3485tl c3485tr
noncomputable def c3485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3485t⟩
theorem c3485tl_closed : every (GhostNGram.checkLocal c3485M c3485S 1) c3485tl.values = true := by
  decide +kernel
theorem c3485tr_closed : every (GhostNGram.checkLocal c3485M c3485S 1) c3485tr.values = true := by
  decide +kernel
theorem c3485t_closed : every (GhostNGram.checkLocal c3485M c3485S 1) c3485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3485tl c3485tr (by decide +kernel) c3485tl_closed c3485tr_closed
noncomputable def c3485 : VerifiedNonhalting4 := ⟨c3485M,
  GhostNGram.check_neverHalts c3485M c3485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3485t_closed)⟩
noncomputable def c3486M : Machine 4 := unpackMachine4 15215909217
noncomputable def c3486tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf80f320c0f83fcd0cf340fcd3ff34f0cd00fc430cdfffc00030fc0c3f3f0003c403cd
noncomputable def c3486tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fcfcfff33c0fcf3f33f3cc33f30ffcc0cf30c3ccf0f30f3f80f3e0fcf830fe3c0cc3cf3
noncomputable def c3486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c3486tl c3486tr
noncomputable def c3486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c3486t⟩
theorem c3486tl_closed : every (GhostNGram.checkLocal c3486M c3486S 2) c3486tl.values = true := by
  decide +kernel
theorem c3486tr_closed : every (GhostNGram.checkLocal c3486M c3486S 2) c3486tr.values = true := by
  decide +kernel
theorem c3486t_closed : every (GhostNGram.checkLocal c3486M c3486S 2) c3486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c3486tl c3486tr (by decide +kernel) c3486tl_closed c3486tr_closed
noncomputable def c3486 : VerifiedNonhalting4 := ⟨c3486M,
  GhostNGram.check_neverHalts c3486M c3486S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3486t_closed)⟩
noncomputable def c3487M : Machine 4 := unpackMachine4 2412877217
noncomputable def c3487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc7cf10fc4ff1c3c00f100c303003c0cf1
noncomputable def c3487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0f33fbcfef334c3ef0fbc33
noncomputable def c3487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c3487tl c3487tr
noncomputable def c3487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3487t⟩
theorem c3487tl_closed : every (GhostNGram.checkLocal c3487M c3487S 1) c3487tl.values = true := by
  decide +kernel
theorem c3487tr_closed : every (GhostNGram.checkLocal c3487M c3487S 1) c3487tr.values = true := by
  decide +kernel
theorem c3487t_closed : every (GhostNGram.checkLocal c3487M c3487S 1) c3487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c3487tl c3487tr (by decide +kernel) c3487tl_closed c3487tr_closed
noncomputable def c3487 : VerifiedNonhalting4 := ⟨c3487M,
  GhostNGram.check_neverHalts c3487M c3487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3487t_closed)⟩
noncomputable def c3488M : Machine 4 := unpackMachine4 3692877217
noncomputable def c3488t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0cc30f333403003c4c3e
noncomputable def c3488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3488t⟩
theorem c3488t_closed : every (GhostNGram.checkLocal c3488M c3488S 1) c3488t.values = true := by
  decide +kernel
noncomputable def c3488 : VerifiedNonhalting4 := ⟨c3488M,
  GhostNGram.check_neverHalts c3488M c3488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3488t_closed)⟩
noncomputable def c3489M : Machine 4 := unpackMachine4 8812877217
noncomputable def c3489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff30c3fc33fccfcf33f34c3e00c00f13334f3e
noncomputable def c3489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3489t⟩
theorem c3489t_closed : every (GhostNGram.checkLocal c3489M c3489S 1) c3489t.values = true := by
  decide +kernel
noncomputable def c3489 : VerifiedNonhalting4 := ⟨c3489M,
  GhostNGram.check_neverHalts c3489M c3489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3489t_closed)⟩
noncomputable def c3490M : Machine 4 := unpackMachine4 10093037217
noncomputable def c3490tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc40f133c7cf1c3c33f000c3030ccc0031
noncomputable def c3490tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd3337ccd3f34f0d0034c0df037f0d
noncomputable def c3490tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c3490tll c3490tlr
noncomputable def c3490trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccfffe00cfc333cfbf3e3c08c3ef0fbcfe
noncomputable def c3490trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33fc0fffcc00f303c30f
noncomputable def c3490tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c3490trl c3490trr
noncomputable def c3490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c3490tl c3490tr
noncomputable def c3490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3490t⟩
theorem c3490tll_closed : every (GhostNGram.checkLocal c3490M c3490S 1) c3490tll.values = true := by
  decide +kernel
theorem c3490tlr_closed : every (GhostNGram.checkLocal c3490M c3490S 1) c3490tlr.values = true := by
  decide +kernel
theorem c3490tl_closed : every (GhostNGram.checkLocal c3490M c3490S 1) c3490tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c3490tll c3490tlr (by decide +kernel) c3490tll_closed c3490tlr_closed
theorem c3490trl_closed : every (GhostNGram.checkLocal c3490M c3490S 1) c3490trl.values = true := by
  decide +kernel
theorem c3490trr_closed : every (GhostNGram.checkLocal c3490M c3490S 1) c3490trr.values = true := by
  decide +kernel
theorem c3490tr_closed : every (GhostNGram.checkLocal c3490M c3490S 1) c3490tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c3490trl c3490trr (by decide +kernel) c3490trl_closed c3490trr_closed
theorem c3490t_closed : every (GhostNGram.checkLocal c3490M c3490S 1) c3490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c3490tl c3490tr (by decide +kernel) c3490tl_closed c3490tr_closed
noncomputable def c3490 : VerifiedNonhalting4 := ⟨c3490M,
  GhostNGram.check_neverHalts c3490M c3490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3490t_closed)⟩
noncomputable def c3491M : Machine 4 := unpackMachine4 10094637217
noncomputable def c3491tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd00c40f13337cf000c3c30fcc3ff0
noncomputable def c3491tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcf3ffcfc333cc8c3e3cfbf33
noncomputable def c3491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c3491tl c3491tr
noncomputable def c3491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3491t⟩
theorem c3491tl_closed : every (GhostNGram.checkLocal c3491M c3491S 1) c3491tl.values = true := by
  decide +kernel
theorem c3491tr_closed : every (GhostNGram.checkLocal c3491M c3491S 1) c3491tr.values = true := by
  decide +kernel
theorem c3491t_closed : every (GhostNGram.checkLocal c3491M c3491S 1) c3491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c3491tl c3491tr (by decide +kernel) c3491tl_closed c3491tr_closed
noncomputable def c3491 : VerifiedNonhalting4 := ⟨c3491M,
  GhostNGram.check_neverHalts c3491M c3491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3491t_closed)⟩
noncomputable def c3492M : Machine 4 := unpackMachine4 11373837217
noncomputable def c3492t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcc30ff0cff33f3cc00230f8ccd00c00f13f34f3e
noncomputable def c3492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3492t⟩
theorem c3492t_closed : every (GhostNGram.checkLocal c3492M c3492S 1) c3492t.values = true := by
  decide +kernel
noncomputable def c3492 : VerifiedNonhalting4 := ⟨c3492M,
  GhostNGram.check_neverHalts c3492M c3492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3492t_closed)⟩
noncomputable def c3493M : Machine 4 := unpackMachine4 11375437217
noncomputable def c3493tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f803230f8f3e0fc4ccd00c00f003c4fcd
noncomputable def c3493tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0c3ff0ff33fff3f0cff33f3cfc0f
noncomputable def c3493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3493tl c3493tr
noncomputable def c3493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3493t⟩
theorem c3493tl_closed : every (GhostNGram.checkLocal c3493M c3493S 1) c3493tl.values = true := by
  decide +kernel
theorem c3493tr_closed : every (GhostNGram.checkLocal c3493M c3493S 1) c3493tr.values = true := by
  decide +kernel
theorem c3493t_closed : every (GhostNGram.checkLocal c3493M c3493S 1) c3493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3493tl c3493tr (by decide +kernel) c3493tl_closed c3493tr_closed
noncomputable def c3493 : VerifiedNonhalting4 := ⟨c3493M,
  GhostNGram.check_neverHalts c3493M c3493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3493t_closed)⟩
noncomputable def c3494M : Machine 4 := unpackMachine4 15212877217
noncomputable def c3494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ff3cfff30cccf3ef0cff333f34ccd0f34ff000c0cf003c4c3e
noncomputable def c3494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3494t⟩
theorem c3494t_closed : every (GhostNGram.checkLocal c3494M c3494S 1) c3494t.values = true := by
  decide +kernel
noncomputable def c3494 : VerifiedNonhalting4 := ⟨c3494M,
  GhostNGram.check_neverHalts c3494M c3494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3494t_closed)⟩
noncomputable def c3495M : Machine 4 := unpackMachine4 16492877217
noncomputable def c3495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3ff0fbc330cfcccdf334cf100c00f1f3c4c3e
noncomputable def c3495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3495t⟩
theorem c3495t_closed : every (GhostNGram.checkLocal c3495M c3495S 1) c3495t.values = true := by
  decide +kernel
noncomputable def c3495 : VerifiedNonhalting4 := ⟨c3495M,
  GhostNGram.check_neverHalts c3495M c3495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3495t_closed)⟩
noncomputable def c3496M : Machine 4 := unpackMachine4 21612877357
noncomputable def c3496tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e3cf830d3334fcd3f300f100c00f033303f1
noncomputable def c3496tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffc3f0cfff3ffccfcf33ff8033f0cfff3
noncomputable def c3496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3496tl c3496tr
noncomputable def c3496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3496t⟩
theorem c3496tl_closed : every (GhostNGram.checkLocal c3496M c3496S 1) c3496tl.values = true := by
  decide +kernel
theorem c3496tr_closed : every (GhostNGram.checkLocal c3496M c3496S 1) c3496tr.values = true := by
  decide +kernel
theorem c3496t_closed : every (GhostNGram.checkLocal c3496M c3496S 1) c3496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3496tl c3496tr (by decide +kernel) c3496tl_closed c3496tr_closed
noncomputable def c3496 : VerifiedNonhalting4 := ⟨c3496M,
  GhostNGram.check_neverHalts c3496M c3496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3496t_closed)⟩
noncomputable def c3497M : Machine 4 := unpackMachine4 21612877377
noncomputable def c3497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e33f8c3e0f34fcd0cf80f10fc4ccc00c00f03f30ccd
noncomputable def c3497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3ffffff0fc33ffcffcf33fcff33f0cc33333cfff3
noncomputable def c3497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3497tl c3497tr
noncomputable def c3497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3497t⟩
theorem c3497tl_closed : every (GhostNGram.checkLocal c3497M c3497S 1) c3497tl.values = true := by
  decide +kernel
theorem c3497tr_closed : every (GhostNGram.checkLocal c3497M c3497S 1) c3497tr.values = true := by
  decide +kernel
theorem c3497t_closed : every (GhostNGram.checkLocal c3497M c3497S 1) c3497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3497tl c3497tr (by decide +kernel) c3497tl_closed c3497tr_closed
noncomputable def c3497 : VerifiedNonhalting4 := ⟨c3497M,
  GhostNGram.check_neverHalts c3497M c3497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3497t_closed)⟩
noncomputable def c3498M : Machine 4 := unpackMachine4 24173837217
noncomputable def c3498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff30cfff333cfbc33f3ccfcd03080f100c03303334c3e
noncomputable def c3498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3498t⟩
theorem c3498t_closed : every (GhostNGram.checkLocal c3498M c3498S 1) c3498t.values = true := by
  decide +kernel
noncomputable def c3498 : VerifiedNonhalting4 := ⟨c3498M,
  GhostNGram.check_neverHalts c3498M c3498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3498t_closed)⟩
noncomputable def c3499M : Machine 4 := unpackMachine4 24175437217
noncomputable def c3499tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f80f230f8f3e0fc4ccd00c03f003c4fcd
noncomputable def c3499tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0cfff3ff3ffff3f0cff33f3cfc3f
noncomputable def c3499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3499tl c3499tr
noncomputable def c3499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3499t⟩
theorem c3499tl_closed : every (GhostNGram.checkLocal c3499M c3499S 1) c3499tl.values = true := by
  decide +kernel
theorem c3499tr_closed : every (GhostNGram.checkLocal c3499M c3499S 1) c3499tr.values = true := by
  decide +kernel
theorem c3499t_closed : every (GhostNGram.checkLocal c3499M c3499S 1) c3499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3499tl c3499tr (by decide +kernel) c3499tl_closed c3499tr_closed
noncomputable def c3499 : VerifiedNonhalting4 := ⟨c3499M,
  GhostNGram.check_neverHalts c3499M c3499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3499t_closed)⟩
noncomputable def c3500M : Machine 4 := unpackMachine4 1135453277
noncomputable def c3500tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f7ccc03c70f13033c0c00c0cf0f3c0ccc
noncomputable def c3500tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cf03e30f8c333ff7ffdf3f43fdcff7032
noncomputable def c3500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3500tl c3500tr
noncomputable def c3500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3500t⟩
theorem c3500tl_closed : every (GhostNGram.checkLocal c3500M c3500S 1) c3500tl.values = true := by
  decide +kernel
theorem c3500tr_closed : every (GhostNGram.checkLocal c3500M c3500S 1) c3500tr.values = true := by
  decide +kernel
theorem c3500t_closed : every (GhostNGram.checkLocal c3500M c3500S 1) c3500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3500tl c3500tr (by decide +kernel) c3500tl_closed c3500tr_closed
noncomputable def c3500 : VerifiedNonhalting4 := ⟨c3500M,
  GhostNGram.check_neverHalts c3500M c3500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3500t_closed)⟩
noncomputable def c3501M : Machine 4 := unpackMachine4 1135933277
noncomputable def c3501tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f70f103f70fd3333ccc00c0c0cf0300f1
noncomputable def c3501tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccc33f0cccf3c0cb03ecff4ffdfff4c3e
noncomputable def c3501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3501tl c3501tr
noncomputable def c3501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3501t⟩
theorem c3501tl_closed : every (GhostNGram.checkLocal c3501M c3501S 1) c3501tl.values = true := by
  decide +kernel
theorem c3501tr_closed : every (GhostNGram.checkLocal c3501M c3501S 1) c3501tr.values = true := by
  decide +kernel
theorem c3501t_closed : every (GhostNGram.checkLocal c3501M c3501S 1) c3501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3501tl c3501tr (by decide +kernel) c3501tl_closed c3501tr_closed
noncomputable def c3501 : VerifiedNonhalting4 := ⟨c3501M,
  GhostNGram.check_neverHalts c3501M c3501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3501t_closed)⟩
noncomputable def c3502M : Machine 4 := unpackMachine4 24172893397
noncomputable def c3502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fef0cccfd00c3c0c03c4c3e
noncomputable def c3502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3502t⟩
theorem c3502t_closed : every (GhostNGram.checkLocal c3502M c3502S 1) c3502t.values = true := by
  decide +kernel
noncomputable def c3502 : VerifiedNonhalting4 := ⟨c3502M,
  GhostNGram.check_neverHalts c3502M c3502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3502t_closed)⟩
noncomputable def c3503M : Machine 4 := unpackMachine4 3692893537
noncomputable def c3503tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03f3303c3c0f00ff0000c330303cfc0fff0
noncomputable def c3503tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfff00ffcf3ff333fccc3f003fcf0ff0f3fc
noncomputable def c3503tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c3503tll c3503tlr
noncomputable def c3503tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff3cf0cf3cf3c3ffe0c0f833fe3c0cfcffd0c3f7c3fdf00f4fffc003c40ff1f03f43ffd
noncomputable def c3503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212988) c3503tl c3503tr
noncomputable def c3503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c3503t⟩
theorem c3503tll_closed : every (GhostNGram.checkLocal c3503M c3503S 2) c3503tll.values = true := by
  decide +kernel
theorem c3503tlr_closed : every (GhostNGram.checkLocal c3503M c3503S 2) c3503tlr.values = true := by
  decide +kernel
theorem c3503tl_closed : every (GhostNGram.checkLocal c3503M c3503S 2) c3503tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c3503tll c3503tlr (by decide +kernel) c3503tll_closed c3503tlr_closed
theorem c3503tr_closed : every (GhostNGram.checkLocal c3503M c3503S 2) c3503tr.values = true := by
  decide +kernel
theorem c3503t_closed : every (GhostNGram.checkLocal c3503M c3503S 2) c3503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212988) c3503tl c3503tr (by decide +kernel) c3503tl_closed c3503tr_closed
noncomputable def c3503 : VerifiedNonhalting4 := ⟨c3503M,
  GhostNGram.check_neverHalts c3503M c3503S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3503t_closed)⟩
noncomputable def c3504M : Machine 4 := unpackMachine4 16492893537
noncomputable def c3504tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfffc03ff03ffc3cff003fc0cff3f3fc3c3f3f03c0c3f00ff0000c3f0303c0f3f0fc
noncomputable def c3504tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffff3c3fcf3ff0fff8303e0cff8f033fcff4f0fdfc3f7f03d003c40ff10c3f7fffd
noncomputable def c3504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262140) c3504tl c3504tr
noncomputable def c3504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3504t⟩
theorem c3504tl_closed : every (GhostNGram.checkLocal c3504M c3504S 2) c3504tl.values = true := by
  decide +kernel
theorem c3504tr_closed : every (GhostNGram.checkLocal c3504M c3504S 2) c3504tr.values = true := by
  decide +kernel
theorem c3504t_closed : every (GhostNGram.checkLocal c3504M c3504S 2) c3504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262140) c3504tl c3504tr (by decide +kernel) c3504tl_closed c3504tr_closed
noncomputable def c3504 : VerifiedNonhalting4 := ⟨c3504M,
  GhostNGram.check_neverHalts c3504M c3504S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3504t_closed)⟩
noncomputable def c3505M : Machine 4 := unpackMachine4 24172893597
noncomputable def c3505t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3fef0cccfd00c3c3c03c4c3e
noncomputable def c3505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3505t⟩
theorem c3505t_closed : every (GhostNGram.checkLocal c3505M c3505S 1) c3505t.values = true := by
  decide +kernel
noncomputable def c3505 : VerifiedNonhalting4 := ⟨c3505M,
  GhostNGram.check_neverHalts c3505M c3505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3505t_closed)⟩
noncomputable def c3506M : Machine 4 := unpackMachine4 1135461337
noncomputable def c3506tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32810001490ca0405bc9f2a64000af95297005b80f2a642df20000a04b7c9e4f9342df2f93e4d0b7c800791400000000600000529218000012a524500029e54a5c
noncomputable def c3506tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x156000120c055ca948cb000b4a4963af9680f27d2be5b27c9f48b7cbe546d1be4a0000e0805bca94cc5000a0026eb4002d291bad2df27951b44002800058e
noncomputable def c3506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24561847461) c3506tl c3506tr
noncomputable def c3506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x254a3e543ca94a4a4f900f27c9e793c0038000), (unpackWindows 4 3 5 0x2df202dc0028000), c3506t⟩
theorem c3506tl_closed : every (GhostNGram.checkLocal c3506M c3506S 2) c3506tl.values = true := by
  decide +kernel
theorem c3506tr_closed : every (GhostNGram.checkLocal c3506M c3506S 2) c3506tr.values = true := by
  decide +kernel
theorem c3506t_closed : every (GhostNGram.checkLocal c3506M c3506S 2) c3506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24561847461) c3506tl c3506tr (by decide +kernel) c3506tl_closed c3506tr_closed
noncomputable def c3506 : VerifiedNonhalting4 := ⟨c3506M,
  GhostNGram.check_neverHalts c3506M c3506S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3506t_closed)⟩
noncomputable def c3507M : Machine 4 := unpackMachine4 1135461357
noncomputable def c3507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f4cf1f3c7c3100c0cccf3300f1
noncomputable def c3507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc3ef0fbcfd3cf7f3d33f7c32
noncomputable def c3507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c3507tl c3507tr
noncomputable def c3507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3507t⟩
theorem c3507tl_closed : every (GhostNGram.checkLocal c3507M c3507S 1) c3507tl.values = true := by
  decide +kernel
theorem c3507tr_closed : every (GhostNGram.checkLocal c3507M c3507S 1) c3507tr.values = true := by
  decide +kernel
theorem c3507t_closed : every (GhostNGram.checkLocal c3507M c3507S 1) c3507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c3507tl c3507tr (by decide +kernel) c3507tl_closed c3507tr_closed
noncomputable def c3507 : VerifiedNonhalting4 := ⟨c3507M,
  GhostNGram.check_neverHalts c3507M c3507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3507t_closed)⟩
noncomputable def c3508M : Machine 4 := unpackMachine4 1135461377
noncomputable def c3508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdf0f4cfdf3f7c3100c0cccf3300f1
noncomputable def c3508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fcfbc3333cc33efff7c3230f8f3e
noncomputable def c3508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3508tl c3508tr
noncomputable def c3508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3508t⟩
theorem c3508tl_closed : every (GhostNGram.checkLocal c3508M c3508S 1) c3508tl.values = true := by
  decide +kernel
theorem c3508tr_closed : every (GhostNGram.checkLocal c3508M c3508S 1) c3508tr.values = true := by
  decide +kernel
theorem c3508t_closed : every (GhostNGram.checkLocal c3508M c3508S 1) c3508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3508tl c3508tr (by decide +kernel) c3508tl_closed c3508tr_closed
noncomputable def c3508 : VerifiedNonhalting4 := ⟨c3508M,
  GhostNGram.check_neverHalts c3508M c3508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3508t_closed)⟩
noncomputable def c3509M : Machine 4 := unpackMachine4 1135461557
noncomputable def c3509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc33fff43fd3ff7c3233f40f1f0f7cfc00c0cfcf0c7cfd
noncomputable def c3509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3509t⟩
theorem c3509t_closed : every (GhostNGram.checkLocal c3509M c3509S 1) c3509t.values = true := by
  decide +kernel
noncomputable def c3509 : VerifiedNonhalting4 := ⟨c3509M,
  GhostNGram.check_neverHalts c3509M c3509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3509t_closed)⟩
noncomputable def c3510M : Machine 4 := unpackMachine4 1132933237
noncomputable def c3510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfd30f83cc00c000c03300f1
noncomputable def c3510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3510t⟩
theorem c3510t_closed : every (GhostNGram.checkLocal c3510M c3510S 1) c3510t.values = true := by
  decide +kernel
noncomputable def c3510 : VerifiedNonhalting4 := ⟨c3510M,
  GhostNGram.check_neverHalts c3510M c3510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3510t_closed)⟩
noncomputable def c3511M : Machine 4 := unpackMachine4 3692933257
noncomputable def c3511tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfdf03f40ff103f3000f1f00f40ff03ffc003f0000c0f0f03cfc003cc
noncomputable def c3511tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cf3ff3cf0330cff83ffe3c33fcffd0fff433fd00ff7c3fd03ff4303e
noncomputable def c3511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c3511tl c3511tr
noncomputable def c3511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3511t⟩
theorem c3511tl_closed : every (GhostNGram.checkLocal c3511M c3511S 2) c3511tl.values = true := by
  decide +kernel
theorem c3511tr_closed : every (GhostNGram.checkLocal c3511M c3511S 2) c3511tr.values = true := by
  decide +kernel
theorem c3511t_closed : every (GhostNGram.checkLocal c3511M c3511S 2) c3511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c3511tl c3511tr (by decide +kernel) c3511tl_closed c3511tr_closed
noncomputable def c3511 : VerifiedNonhalting4 := ⟨c3511M,
  GhostNGram.check_neverHalts c3511M c3511S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3511t_closed)⟩
noncomputable def c3512M : Machine 4 := unpackMachine4 4972933257
noncomputable def c3512tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca0530480f3bc001533bcef01304cef3bc0000003bd6c00004eef5b00000000060000000f361400013bcd85005480f3bc0
noncomputable def c3512tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x600077cd000b79de694a985e779a5826179de694a981e779a5000177aca0400280079a5000a79de6960981e779a5
noncomputable def c3512tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31371905) c3512tll c3512tlr
noncomputable def c3512trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x826003cd37800280ef4ae000b3bbd2b8a9800f34de000a0001238a980000a9e001979ddf34a9800079d58260001e7560980000a9e
noncomputable def c3512trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1304de7784f015379de0fd304800784f4c1279de13c054800783f82613bcd37805480003834c2a0000e0c0549e7783f
noncomputable def c3512tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728079742174) c3512trl c3512trr
noncomputable def c3512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1642559437) c3512tl c3512tr
noncomputable def c3512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbcee79de77980f39dde03bc0038000), (unpackWindows 6 3 5 0x209815304c1202a40028000), c3512t⟩
theorem c3512tll_closed : every (GhostNGram.checkLocal c3512M c3512S 2) c3512tll.values = true := by
  decide +kernel
theorem c3512tlr_closed : every (GhostNGram.checkLocal c3512M c3512S 2) c3512tlr.values = true := by
  decide +kernel
theorem c3512tl_closed : every (GhostNGram.checkLocal c3512M c3512S 2) c3512tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31371905) c3512tll c3512tlr (by decide +kernel) c3512tll_closed c3512tlr_closed
theorem c3512trl_closed : every (GhostNGram.checkLocal c3512M c3512S 2) c3512trl.values = true := by
  decide +kernel
theorem c3512trr_closed : every (GhostNGram.checkLocal c3512M c3512S 2) c3512trr.values = true := by
  decide +kernel
theorem c3512tr_closed : every (GhostNGram.checkLocal c3512M c3512S 2) c3512tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728079742174) c3512trl c3512trr (by decide +kernel) c3512trl_closed c3512trr_closed
theorem c3512t_closed : every (GhostNGram.checkLocal c3512M c3512S 2) c3512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1642559437) c3512tl c3512tr (by decide +kernel) c3512tl_closed c3512tr_closed
noncomputable def c3512 : VerifiedNonhalting4 := ⟨c3512M,
  GhostNGram.check_neverHalts c3512M c3512S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3512t_closed)⟩
noncomputable def c3513M : Machine 4 := unpackMachine4 8812933257
noncomputable def c3513tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff1303c7c0f1f0f3003cc30f3000f13cc30330cccc30c3f0000c003f0f0fc3f30c
noncomputable def c3513tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0cf3c0ccf0cf3cffb303e0cffbf3fecc3f700fd0c3f7fff1cffc4fff1003f4303e
noncomputable def c3513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c3513tl c3513tr
noncomputable def c3513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c3513t⟩
theorem c3513tl_closed : every (GhostNGram.checkLocal c3513M c3513S 2) c3513tl.values = true := by
  decide +kernel
theorem c3513tr_closed : every (GhostNGram.checkLocal c3513M c3513S 2) c3513tr.values = true := by
  decide +kernel
theorem c3513t_closed : every (GhostNGram.checkLocal c3513M c3513S 2) c3513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c3513tl c3513tr (by decide +kernel) c3513tl_closed c3513tr_closed
noncomputable def c3513 : VerifiedNonhalting4 := ⟨c3513M,
  GhostNGram.check_neverHalts c3513M c3513S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3513t_closed)⟩
noncomputable def c3514M : Machine 4 := unpackMachine4 16492933257
noncomputable def c3514tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf30fff03c330f3f0000c0f0f000fc00ff0
noncomputable def c3514tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03f7f03d003f40ff103f30ffcc003c7c03d
noncomputable def c3514tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c3514tll c3514tlr
noncomputable def c3514tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fffcf0ff3cffc3ffe0c0f833fe3c0cc3ffd03ff7cffd0cff7f0fd00ff7c3fdfcff7fffd
noncomputable def c3514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c3514tl c3514tr
noncomputable def c3514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3514t⟩
theorem c3514tll_closed : every (GhostNGram.checkLocal c3514M c3514S 2) c3514tll.values = true := by
  decide +kernel
theorem c3514tlr_closed : every (GhostNGram.checkLocal c3514M c3514S 2) c3514tlr.values = true := by
  decide +kernel
theorem c3514tl_closed : every (GhostNGram.checkLocal c3514M c3514S 2) c3514tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c3514tll c3514tlr (by decide +kernel) c3514tll_closed c3514tlr_closed
theorem c3514tr_closed : every (GhostNGram.checkLocal c3514M c3514S 2) c3514tr.values = true := by
  decide +kernel
theorem c3514t_closed : every (GhostNGram.checkLocal c3514M c3514S 2) c3514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c3514tl c3514tr (by decide +kernel) c3514tl_closed c3514tr_closed
noncomputable def c3514 : VerifiedNonhalting4 := ⟨c3514M,
  GhostNGram.check_neverHalts c3514M c3514S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3514t_closed)⟩
noncomputable def c3515M : Machine 4 := unpackMachine4 17772933257
noncomputable def c3515tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4c5203bd760054bd6f5d80152f5ced11314bd73b44015203bd7600003d6f5b0015203ced100003d736140000000060000000f3614000003bd6c131480f3b44
noncomputable def c3515tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x18001df34a9b00077cd000ab7ae694a98adeb9a58a62b7ae6940029deb9a52a6277ae6940002deb2810000000ca040001deb281000a001e6962989deb9a5
noncomputable def c3515tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1311237404120) c3515tll c3515tlr
noncomputable def c3515trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8a620002a7800280ef4ae8a62001e754002800048e2a620002a78a9b2deb7cd8a6cb7adf3629b1deb7cd001877adf34a9b1deb7cd0018b7adf34a9880079d5
noncomputable def c3515trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x152b7ae2fd314adeb8bf4c52001e2fc0549deb8bf4c5277ae2fc05480003834c6a0000e0ca98bd6f4ae8a6203bd2b8002bd6f4ae8a62f5bd2b805480078bf
noncomputable def c3515tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728132154542) c3515trl c3515trr
noncomputable def c3515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2378069735373) c3515tl c3515tr
noncomputable def c3515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1eb780ef5bd677ac0038000), (unpackWindows 6 3 5 0x229895314c5202a40028000), c3515t⟩
theorem c3515tll_closed : every (GhostNGram.checkLocal c3515M c3515S 2) c3515tll.values = true := by
  decide +kernel
theorem c3515tlr_closed : every (GhostNGram.checkLocal c3515M c3515S 2) c3515tlr.values = true := by
  decide +kernel
theorem c3515tl_closed : every (GhostNGram.checkLocal c3515M c3515S 2) c3515tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1311237404120) c3515tll c3515tlr (by decide +kernel) c3515tll_closed c3515tlr_closed
theorem c3515trl_closed : every (GhostNGram.checkLocal c3515M c3515S 2) c3515trl.values = true := by
  decide +kernel
theorem c3515trr_closed : every (GhostNGram.checkLocal c3515M c3515S 2) c3515trr.values = true := by
  decide +kernel
theorem c3515tr_closed : every (GhostNGram.checkLocal c3515M c3515S 2) c3515tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728132154542) c3515trl c3515trr (by decide +kernel) c3515trl_closed c3515trr_closed
theorem c3515t_closed : every (GhostNGram.checkLocal c3515M c3515S 2) c3515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2378069735373) c3515tl c3515tr (by decide +kernel) c3515tl_closed c3515tr_closed
noncomputable def c3515 : VerifiedNonhalting4 := ⟨c3515M,
  GhostNGram.check_neverHalts c3515M c3515S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3515t_closed)⟩
noncomputable def c3516M : Machine 4 := unpackMachine4 2412933277
noncomputable def c3516tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1ff300f1c3c73cc00c30300f30fcc
noncomputable def c3516tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f0fef0cfc3e33f7cfd30f80fe
noncomputable def c3516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c3516tl c3516tr
noncomputable def c3516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3516t⟩
theorem c3516tl_closed : every (GhostNGram.checkLocal c3516M c3516S 1) c3516tl.values = true := by
  decide +kernel
theorem c3516tr_closed : every (GhostNGram.checkLocal c3516M c3516S 1) c3516tr.values = true := by
  decide +kernel
theorem c3516t_closed : every (GhostNGram.checkLocal c3516M c3516S 1) c3516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c3516tl c3516tr (by decide +kernel) c3516tl_closed c3516tr_closed
noncomputable def c3516 : VerifiedNonhalting4 := ⟨c3516M,
  GhostNGram.check_neverHalts c3516M c3516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3516t_closed)⟩
noncomputable def c3517M : Machine 4 := unpackMachine4 15212933277
noncomputable def c3517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f30f80fef0cc0f100c3c300f30cfd
noncomputable def c3517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3517t⟩
theorem c3517t_closed : every (GhostNGram.checkLocal c3517M c3517S 1) c3517t.values = true := by
  decide +kernel
noncomputable def c3517 : VerifiedNonhalting4 := ⟨c3517M,
  GhostNGram.check_neverHalts c3517M c3517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3517t_closed)⟩
noncomputable def c3518M : Machine 4 := unpackMachine4 4972933297
noncomputable def c3518tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3281000a001e2958e4c6b1ab802d31ac6ae12e4c6b1ab800191ac6ae12e480f1ab8639203c6ae000046b162c0000000060000000f161402d203c6ae000600f1ab8
noncomputable def c3518tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x725c001e3340c700078cd000078d56c400056355b15a5c001e33569756358a5725d58d62940c71e358a55a5c78d6295c971e358a5001758d62940c756358a5
noncomputable def c3518tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1508071589) c3518tll c3518tlr
noncomputable def c3518trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5480003834ba60000e0dc9746b14d600171ac535969746b14d6031d1ac535969700f14d6725c03c53580c7000099e5a5c0002679c97000099e001603c53580c700f14d6
noncomputable def c3518trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x639358d5d1c0065635747001878d5d1c0b4d6357474b9358d5d1c0b49e357474b9278d5d1d8e4800774702d2001dd1d2e480077470018001dd1d8e49e35747
noncomputable def c3518tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1711947121539) c3518trl c3518trr
noncomputable def c3518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089806) c3518tl c3518tr
noncomputable def c3518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2b1a9e358d6203c40038000), (unpackWindows 10 3 5 0xc7392e5a5c0030005b1c94b9205a40028000), c3518t⟩
theorem c3518tll_closed : every (GhostNGram.checkLocal c3518M c3518S 2) c3518tll.values = true := by
  decide +kernel
theorem c3518tlr_closed : every (GhostNGram.checkLocal c3518M c3518S 2) c3518tlr.values = true := by
  decide +kernel
theorem c3518tl_closed : every (GhostNGram.checkLocal c3518M c3518S 2) c3518tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1508071589) c3518tll c3518tlr (by decide +kernel) c3518tll_closed c3518tlr_closed
theorem c3518trl_closed : every (GhostNGram.checkLocal c3518M c3518S 2) c3518trl.values = true := by
  decide +kernel
theorem c3518trr_closed : every (GhostNGram.checkLocal c3518M c3518S 2) c3518trr.values = true := by
  decide +kernel
theorem c3518tr_closed : every (GhostNGram.checkLocal c3518M c3518S 2) c3518tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1711947121539) c3518trl c3518trr (by decide +kernel) c3518trl_closed c3518trr_closed
theorem c3518t_closed : every (GhostNGram.checkLocal c3518M c3518S 2) c3518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089806) c3518tl c3518tr (by decide +kernel) c3518tl_closed c3518tr_closed
noncomputable def c3518 : VerifiedNonhalting4 := ⟨c3518M,
  GhostNGram.check_neverHalts c3518M c3518S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3518t_closed)⟩
noncomputable def c3519M : Machine 4 := unpackMachine4 17772933297
noncomputable def c3519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30fbc3303c40300f30cfd
noncomputable def c3519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3519t⟩
theorem c3519t_closed : every (GhostNGram.checkLocal c3519M c3519S 1) c3519t.values = true := by
  decide +kernel
noncomputable def c3519 : VerifiedNonhalting4 := ⟨c3519M,
  GhostNGram.check_neverHalts c3519M c3519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3519t_closed)⟩
noncomputable def c3520M : Machine 4 := unpackMachine4 1132933337
noncomputable def c3520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfff33cfbc33fccccfd3ff43cc00c033003c4c3e
noncomputable def c3520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3520t⟩
theorem c3520t_closed : every (GhostNGram.checkLocal c3520M c3520S 1) c3520t.values = true := by
  decide +kernel
noncomputable def c3520 : VerifiedNonhalting4 := ⟨c3520M,
  GhostNGram.check_neverHalts c3520M c3520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3520t_closed)⟩
noncomputable def c3521M : Machine 4 := unpackMachine4 1133893357
noncomputable def c3521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd0cc40f133f43cc00c000c0c30031
noncomputable def c3521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f0cff33f3ccc3e3c08cc23f08f3e
noncomputable def c3521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c3521tl c3521tr
noncomputable def c3521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3521t⟩
theorem c3521tl_closed : every (GhostNGram.checkLocal c3521M c3521S 1) c3521tl.values = true := by
  decide +kernel
theorem c3521tr_closed : every (GhostNGram.checkLocal c3521M c3521S 1) c3521tr.values = true := by
  decide +kernel
theorem c3521t_closed : every (GhostNGram.checkLocal c3521M c3521S 1) c3521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c3521tl c3521tr (by decide +kernel) c3521tl_closed c3521tr_closed
noncomputable def c3521 : VerifiedNonhalting4 := ⟨c3521M,
  GhostNGram.check_neverHalts c3521M c3521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3521t_closed)⟩
noncomputable def c3522M : Machine 4 := unpackMachine4 1134693357
noncomputable def c3522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7fcc0cc40f10333ccc00c3c0cfc303cc
noncomputable def c3522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfc33fccfcf33fc8c3e33f4ffd33c8f3e
noncomputable def c3522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c3522tl c3522tr
noncomputable def c3522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3522t⟩
theorem c3522tl_closed : every (GhostNGram.checkLocal c3522M c3522S 1) c3522tl.values = true := by
  decide +kernel
theorem c3522tr_closed : every (GhostNGram.checkLocal c3522M c3522S 1) c3522tr.values = true := by
  decide +kernel
theorem c3522t_closed : every (GhostNGram.checkLocal c3522M c3522S 1) c3522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c3522tl c3522tr (by decide +kernel) c3522tl_closed c3522tr_closed
noncomputable def c3522 : VerifiedNonhalting4 := ⟨c3522M,
  GhostNGram.check_neverHalts c3522M c3522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3522t_closed)⟩
noncomputable def c3523M : Machine 4 := unpackMachine4 1135493357
noncomputable def c3523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3333c8ff230f80f100c03cc0cc4cfd
noncomputable def c3523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3523t⟩
theorem c3523t_closed : every (GhostNGram.checkLocal c3523M c3523S 1) c3523t.values = true := by
  decide +kernel
noncomputable def c3523 : VerifiedNonhalting4 := ⟨c3523M,
  GhostNGram.check_neverHalts c3523M c3523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3523t_closed)⟩
noncomputable def c3524M : Machine 4 := unpackMachine4 1133893377
noncomputable def c3524t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfff33cfbc33fcccffd0c080f100c03cc33f4c3e
noncomputable def c3524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3524t⟩
theorem c3524t_closed : every (GhostNGram.checkLocal c3524M c3524S 1) c3524t.values = true := by
  decide +kernel
noncomputable def c3524 : VerifiedNonhalting4 := ⟨c3524M,
  GhostNGram.check_neverHalts c3524M c3524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3524t_closed)⟩
noncomputable def c3525M : Machine 4 := unpackMachine4 1134213377
noncomputable def c3525t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3ffcfc3330f8f3efcccffd00080f100c03cc33f4302
noncomputable def c3525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3525t⟩
theorem c3525t_closed : every (GhostNGram.checkLocal c3525M c3525S 1) c3525t.values = true := by
  decide +kernel
noncomputable def c3525 : VerifiedNonhalting4 := ⟨c3525M,
  GhostNGram.check_neverHalts c3525M c3525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3525t_closed)⟩
noncomputable def c3526M : Machine 4 := unpackMachine4 1134373377
noncomputable def c3526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3ffcfc333cf8033fcccffd0c080f100c03cc33f4c3e
noncomputable def c3526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3526t⟩
theorem c3526t_closed : every (GhostNGram.checkLocal c3526M c3526S 1) c3526t.values = true := by
  decide +kernel
noncomputable def c3526 : VerifiedNonhalting4 := ⟨c3526M,
  GhostNGram.check_neverHalts c3526M c3526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3526t_closed)⟩
noncomputable def c3527M : Machine 4 := unpackMachine4 1135653377
noncomputable def c3527t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfff33cfbc33fcccffd0cc80f100c03cc33f4c3e
noncomputable def c3527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3527t⟩
theorem c3527t_closed : every (GhostNGram.checkLocal c3527M c3527S 1) c3527t.values = true := by
  decide +kernel
noncomputable def c3527 : VerifiedNonhalting4 := ⟨c3527M,
  GhostNGram.check_neverHalts c3527M c3527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3527t_closed)⟩
noncomputable def c3528M : Machine 4 := unpackMachine4 1135813377
noncomputable def c3528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0ccc3e3cfbf3303c8ffd0cc80f100c03cc33f43f2
noncomputable def c3528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3528t⟩
theorem c3528t_closed : every (GhostNGram.checkLocal c3528M c3528S 1) c3528t.values = true := by
  decide +kernel
noncomputable def c3528 : VerifiedNonhalting4 := ⟨c3528M,
  GhostNGram.check_neverHalts c3528M c3528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3528t_closed)⟩
noncomputable def c3529M : Machine 4 := unpackMachine4 1132933397
noncomputable def c3529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfff3f0cc333fcccffd30f80f100c03cc33f4f3e
noncomputable def c3529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3529t⟩
theorem c3529t_closed : every (GhostNGram.checkLocal c3529M c3529S 1) c3529t.values = true := by
  decide +kernel
noncomputable def c3529 : VerifiedNonhalting4 := ⟨c3529M,
  GhostNGram.check_neverHalts c3529M c3529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3529t_closed)⟩
noncomputable def c3530M : Machine 4 := unpackMachine4 1132933437
noncomputable def c3530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef0cccfdfff00f1f3f7cfc0ff3c3c00c3c3033f0ffc
noncomputable def c3530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3530t⟩
theorem c3530t_closed : every (GhostNGram.checkLocal c3530M c3530S 1) c3530t.values = true := by
  decide +kernel
noncomputable def c3530 : VerifiedNonhalting4 := ⟨c3530M,
  GhostNGram.check_neverHalts c3530M c3530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3530t_closed)⟩
noncomputable def c3531M : Machine 4 := unpackMachine4 1132933457
noncomputable def c3531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30fbc3303c40300ff0cfd
noncomputable def c3531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3531t⟩
theorem c3531t_closed : every (GhostNGram.checkLocal c3531M c3531S 1) c3531t.values = true := by
  decide +kernel
noncomputable def c3531 : VerifiedNonhalting4 := ⟨c3531M,
  GhostNGram.check_neverHalts c3531M c3531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3531t_closed)⟩
noncomputable def c3532M : Machine 4 := unpackMachine4 2412933477
noncomputable def c3532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fcfef0cfc3ef3f4c3e33fbcf103c4cf13ff0030c0c03fcfff0cfd
noncomputable def c3532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3532t⟩
theorem c3532t_closed : every (GhostNGram.checkLocal c3532M c3532S 1) c3532t.values = true := by
  decide +kernel
noncomputable def c3532 : VerifiedNonhalting4 := ⟨c3532M,
  GhostNGram.check_neverHalts c3532M c3532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3532t_closed)⟩
noncomputable def c3533M : Machine 4 := unpackMachine4 15212933477
noncomputable def c3533t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0fccfef3f4c3ef3fbffc03c43fc00c3c303ff0cfd
noncomputable def c3533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3533t⟩
theorem c3533t_closed : every (GhostNGram.checkLocal c3533M c3533S 1) c3533t.values = true := by
  decide +kernel
noncomputable def c3533 : VerifiedNonhalting4 := ⟨c3533M,
  GhostNGram.check_neverHalts c3533M c3533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3533t_closed)⟩
noncomputable def c3534M : Machine 4 := unpackMachine4 3692933497
noncomputable def c3534tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc00ff00ffc033f0000c030f03c3c0f3f0
noncomputable def c3534tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f4c0fdf03f4c03d03ff000f103fc7c03d
noncomputable def c3534tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1020) c3534tll c3534tlr
noncomputable def c3534trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0fbcffd0fff40ffd30ff7c3fd0cff4cffd
noncomputable def c3534trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3cf3cf0ff3cf0cf0fff8f0330c33c33cf
noncomputable def c3534tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c3534trl c3534trr
noncomputable def c3534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c3534tl c3534tr
noncomputable def c3534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3534t⟩
theorem c3534tll_closed : every (GhostNGram.checkLocal c3534M c3534S 2) c3534tll.values = true := by
  decide +kernel
theorem c3534tlr_closed : every (GhostNGram.checkLocal c3534M c3534S 2) c3534tlr.values = true := by
  decide +kernel
theorem c3534tl_closed : every (GhostNGram.checkLocal c3534M c3534S 2) c3534tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1020) c3534tll c3534tlr (by decide +kernel) c3534tll_closed c3534tlr_closed
theorem c3534trl_closed : every (GhostNGram.checkLocal c3534M c3534S 2) c3534trl.values = true := by
  decide +kernel
theorem c3534trr_closed : every (GhostNGram.checkLocal c3534M c3534S 2) c3534trr.values = true := by
  decide +kernel
theorem c3534tr_closed : every (GhostNGram.checkLocal c3534M c3534S 2) c3534tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c3534trl c3534trr (by decide +kernel) c3534trl_closed c3534trr_closed
theorem c3534t_closed : every (GhostNGram.checkLocal c3534M c3534S 2) c3534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c3534tl c3534tr (by decide +kernel) c3534tl_closed c3534tr_closed
noncomputable def c3534 : VerifiedNonhalting4 := ⟨c3534M,
  GhostNGram.check_neverHalts c3534M c3534S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3534t_closed)⟩
noncomputable def c3535M : Machine 4 := unpackMachine4 4972933497
noncomputable def c3535tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x6c6b1ab80000000ca052e4c6b1ab8001a03c6ae0054c6b1ab86b931ac6ae005480f1ab84b9203c6ae000000f16940000000060000046ab18000011ac5a51ae480f1ab8
noncomputable def c3535tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x158d56d4a9700078cd725d58d62940d756358a5000078d56d40d71e358a5000b58d6294a971e358a5000a001e2940029e358a5725c78d6294a9756358a5
noncomputable def c3535tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89535105) c3535tll c3535tlr
noncomputable def c3535trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x35d1ac53580548000383035c03c5358a9746b14d6725d1ac53580d7000099e2a5c03c5358002c6ab48e035c001e334002800048e725c0002679c9700f14d6
noncomputable def c3535trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6b9358d5d1c006d6357476b9278d5d1c0069e357474b9358d5d1dae48007747001a001dd1c054d63572f6ba60000e0c0549e3572f4b92001dd1d2e49e35747
noncomputable def c3535tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1299630261123) c3535trl c3535trr
noncomputable def c3535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1964679133389) c3535tl c3535tr
noncomputable def c3535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x158d4f1ac6b101e31aac0038000), (unpackWindows 9 3 5 0x1ae725c54b8006b5c94b9202a40028000), c3535t⟩
theorem c3535tll_closed : every (GhostNGram.checkLocal c3535M c3535S 2) c3535tll.values = true := by
  decide +kernel
theorem c3535tlr_closed : every (GhostNGram.checkLocal c3535M c3535S 2) c3535tlr.values = true := by
  decide +kernel
theorem c3535tl_closed : every (GhostNGram.checkLocal c3535M c3535S 2) c3535tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89535105) c3535tll c3535tlr (by decide +kernel) c3535tll_closed c3535tlr_closed
theorem c3535trl_closed : every (GhostNGram.checkLocal c3535M c3535S 2) c3535trl.values = true := by
  decide +kernel
theorem c3535trr_closed : every (GhostNGram.checkLocal c3535M c3535S 2) c3535trr.values = true := by
  decide +kernel
theorem c3535tr_closed : every (GhostNGram.checkLocal c3535M c3535S 2) c3535tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1299630261123) c3535trl c3535trr (by decide +kernel) c3535trl_closed c3535trr_closed
theorem c3535t_closed : every (GhostNGram.checkLocal c3535M c3535S 2) c3535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1964679133389) c3535tl c3535tr (by decide +kernel) c3535tl_closed c3535tr_closed
noncomputable def c3535 : VerifiedNonhalting4 := ⟨c3535M,
  GhostNGram.check_neverHalts c3535M c3535S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3535t_closed)⟩
noncomputable def c3536M : Machine 4 := unpackMachine4 17772933497
noncomputable def c3536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30fbc3ef0cc0f133f4ffc00c03fcfff3cfd
noncomputable def c3536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3536t⟩
theorem c3536t_closed : every (GhostNGram.checkLocal c3536M c3536S 1) c3536t.values = true := by
  decide +kernel
noncomputable def c3536 : VerifiedNonhalting4 := ⟨c3536M,
  GhostNGram.check_neverHalts c3536M c3536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3536t_closed)⟩
noncomputable def c3537M : Machine 4 := unpackMachine4 3692933537
noncomputable def c3537tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c03df03f40ffc003c40ff103fc0fff0000c0f0f03cfc003fc
noncomputable def c3537tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cf3ff3c3ffe3c0ccf0cf0fff4303ef0ff433fdf3ff433fe
noncomputable def c3537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c3537tl c3537tr
noncomputable def c3537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3537t⟩
theorem c3537tl_closed : every (GhostNGram.checkLocal c3537M c3537S 2) c3537tl.values = true := by
  decide +kernel
theorem c3537tr_closed : every (GhostNGram.checkLocal c3537M c3537S 2) c3537tr.values = true := by
  decide +kernel
theorem c3537t_closed : every (GhostNGram.checkLocal c3537M c3537S 2) c3537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c3537tl c3537tr (by decide +kernel) c3537tl_closed c3537tr_closed
noncomputable def c3537 : VerifiedNonhalting4 := ⟨c3537M,
  GhostNGram.check_neverHalts c3537M c3537S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3537t_closed)⟩
noncomputable def c3538M : Machine 4 := unpackMachine4 16492933537
noncomputable def c3538tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf103fc40ffc0fff0fffc00ff033fc000c00ff03c3f0f3fc
noncomputable def c3538tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3ff3fffc3ffe3c0ccf0ffffff4303e0c3f7f0fdfcff433fe
noncomputable def c3538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258109) c3538tl c3538tr
noncomputable def c3538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3538t⟩
theorem c3538tl_closed : every (GhostNGram.checkLocal c3538M c3538S 2) c3538tl.values = true := by
  decide +kernel
theorem c3538tr_closed : every (GhostNGram.checkLocal c3538M c3538S 2) c3538tr.values = true := by
  decide +kernel
theorem c3538t_closed : every (GhostNGram.checkLocal c3538M c3538S 2) c3538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258109) c3538tl c3538tr (by decide +kernel) c3538tl_closed c3538tr_closed
noncomputable def c3538 : VerifiedNonhalting4 := ⟨c3538M,
  GhostNGram.check_neverHalts c3538M c3538S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3538t_closed)⟩
noncomputable def c3539M : Machine 4 := unpackMachine4 3692933557
noncomputable def c3539tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0fd0c3f400f103fc7c03d3ffc003fc000c0f0f03cfc00ffc
noncomputable def c3539tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff3cf0333c33cf3cf0c0f833fe0cff7cffd0fff43ffe
noncomputable def c3539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c3539tl c3539tr
noncomputable def c3539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3539t⟩
theorem c3539tl_closed : every (GhostNGram.checkLocal c3539M c3539S 2) c3539tl.values = true := by
  decide +kernel
theorem c3539tr_closed : every (GhostNGram.checkLocal c3539M c3539S 2) c3539tr.values = true := by
  decide +kernel
theorem c3539t_closed : every (GhostNGram.checkLocal c3539M c3539S 2) c3539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c3539tl c3539tr (by decide +kernel) c3539tl_closed c3539tr_closed
noncomputable def c3539 : VerifiedNonhalting4 := ⟨c3539M,
  GhostNGram.check_neverHalts c3539M c3539S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3539t_closed)⟩
noncomputable def c3540M : Machine 4 := unpackMachine4 4972933557
noncomputable def c3540tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca052e4c6b1ab85b931ac6ae0055c6b1ab84b9203c6ae16e480f1ab80000000060000000f169400011ac5a5005580f1ab8
noncomputable def c3540tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2adc001e3340029e358ad000b58d62b5c9700078cd2adc78d6295c9756358a5000158b4a0400280078a5725c78d6294ab756358a5
noncomputable def c3540tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31642241) c3540tll c3540tlr
noncomputable def c3540trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4ba60000e0dc9746b14d62add1ac53580548000383000b1ac56d9c9700f14d6725c0002678ab7000099e000a03c56d8ab700f14d6
noncomputable def c3540trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x55d635747015678d5d1d2e4d6357475b9358d5d1d2e49e357474b92001dd1d6e480077470156001dd1d6e49e35747
noncomputable def c3540tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1574508168067) c3540trl c3540trr
noncomputable def c3540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089806) c3540tl c3540tr
noncomputable def c3540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2b1a9e358d6203c40038000), (unpackWindows 7 3 5 0x55b9c9700ab5b9297240028000), c3540t⟩
theorem c3540tll_closed : every (GhostNGram.checkLocal c3540M c3540S 2) c3540tll.values = true := by
  decide +kernel
theorem c3540tlr_closed : every (GhostNGram.checkLocal c3540M c3540S 2) c3540tlr.values = true := by
  decide +kernel
theorem c3540tl_closed : every (GhostNGram.checkLocal c3540M c3540S 2) c3540tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31642241) c3540tll c3540tlr (by decide +kernel) c3540tll_closed c3540tlr_closed
theorem c3540trl_closed : every (GhostNGram.checkLocal c3540M c3540S 2) c3540trl.values = true := by
  decide +kernel
theorem c3540trr_closed : every (GhostNGram.checkLocal c3540M c3540S 2) c3540trr.values = true := by
  decide +kernel
theorem c3540tr_closed : every (GhostNGram.checkLocal c3540M c3540S 2) c3540tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1574508168067) c3540trl c3540trr (by decide +kernel) c3540trl_closed c3540trr_closed
theorem c3540t_closed : every (GhostNGram.checkLocal c3540M c3540S 2) c3540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089806) c3540tl c3540tr (by decide +kernel) c3540tl_closed c3540tr_closed
noncomputable def c3540 : VerifiedNonhalting4 := ⟨c3540M,
  GhostNGram.check_neverHalts c3540M c3540S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3540t_closed)⟩
noncomputable def c3541M : Machine 4 := unpackMachine4 16492933557
noncomputable def c3541tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fdfc3f400f103fc7f03d3cff00ffc000c0f0fc00ff0fffc
noncomputable def c3541tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffcf0333c3fcf3ff0c0f833fefcff43ffdffff43ffe
noncomputable def c3541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c3541tl c3541tr
noncomputable def c3541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3541t⟩
theorem c3541tl_closed : every (GhostNGram.checkLocal c3541M c3541S 2) c3541tl.values = true := by
  decide +kernel
theorem c3541tr_closed : every (GhostNGram.checkLocal c3541M c3541S 2) c3541tr.values = true := by
  decide +kernel
theorem c3541t_closed : every (GhostNGram.checkLocal c3541M c3541S 2) c3541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c3541tl c3541tr (by decide +kernel) c3541tl_closed c3541tr_closed
noncomputable def c3541 : VerifiedNonhalting4 := ⟨c3541M,
  GhostNGram.check_neverHalts c3541M c3541S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3541t_closed)⟩
noncomputable def c3542M : Machine 4 := unpackMachine4 17772933557
noncomputable def c3542tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1e2d28101571ac6af16f5c6b1abc0000000ca0405580f1abc0000000060000000f169400011ac5a516f580f1abc
noncomputable def c3542tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2ade001e334ab7d6358ad7adf58d62b5eb79e358ad000a001e2940029e358ad2ade78d62b4002d6358ad
noncomputable def c3542tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90362497) c3542tll c3542tlr
noncomputable def c3542trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2adf1ac5758ab780f15d67ade03c575800280f15b6000a0001238ab7800099e7ade0002678002c6b15b6
noncomputable def c3542trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5bd758d5f1d6f59e357c7015758d5f1d6f580077c701520000e0d6f980003830156001df1c0559e357c7
noncomputable def c3542tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2110916335062) c3542trl c3542trr
noncomputable def c3542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2110842239181) c3542tl c3542tr
noncomputable def c3542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2b1a9e358d6203c40038000), (unpackWindows 6 3 5 0x1eb7956f5bd602ac0028000), c3542t⟩
theorem c3542tll_closed : every (GhostNGram.checkLocal c3542M c3542S 2) c3542tll.values = true := by
  decide +kernel
theorem c3542tlr_closed : every (GhostNGram.checkLocal c3542M c3542S 2) c3542tlr.values = true := by
  decide +kernel
theorem c3542tl_closed : every (GhostNGram.checkLocal c3542M c3542S 2) c3542tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90362497) c3542tll c3542tlr (by decide +kernel) c3542tll_closed c3542tlr_closed
theorem c3542trl_closed : every (GhostNGram.checkLocal c3542M c3542S 2) c3542trl.values = true := by
  decide +kernel
theorem c3542trr_closed : every (GhostNGram.checkLocal c3542M c3542S 2) c3542trr.values = true := by
  decide +kernel
theorem c3542tr_closed : every (GhostNGram.checkLocal c3542M c3542S 2) c3542tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2110916335062) c3542trl c3542trr (by decide +kernel) c3542trl_closed c3542trr_closed
theorem c3542t_closed : every (GhostNGram.checkLocal c3542M c3542S 2) c3542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2110842239181) c3542tl c3542tr (by decide +kernel) c3542tl_closed c3542tr_closed
noncomputable def c3542 : VerifiedNonhalting4 := ⟨c3542M,
  GhostNGram.check_neverHalts c3542M c3542S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3542t_closed)⟩
noncomputable def c3543M : Machine 4 := unpackMachine4 1133093577
noncomputable def c3543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc3c230f80f100c00fc0ff0cfd
noncomputable def c3543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3543t⟩
theorem c3543t_closed : every (GhostNGram.checkLocal c3543M c3543S 1) c3543t.values = true := by
  decide +kernel
noncomputable def c3543 : VerifiedNonhalting4 := ⟨c3543M,
  GhostNGram.check_neverHalts c3543M c3543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3543t_closed)⟩
noncomputable def c3544M : Machine 4 := unpackMachine4 1133893577
noncomputable def c3544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3ffcfc3330f8f3efccccfd3ff43fc00c033003c43c2
noncomputable def c3544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3544t⟩
theorem c3544t_closed : every (GhostNGram.checkLocal c3544M c3544S 1) c3544t.values = true := by
  decide +kernel
noncomputable def c3544 : VerifiedNonhalting4 := ⟨c3544M,
  GhostNGram.check_neverHalts c3544M c3544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3544t_closed)⟩
noncomputable def c3545M : Machine 4 := unpackMachine4 1134213577
noncomputable def c3545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0ccc3e3cfbf330c08ffd00080f100c03fc33f43c2
noncomputable def c3545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3545t⟩
theorem c3545t_closed : every (GhostNGram.checkLocal c3545M c3545S 1) c3545t.values = true := by
  decide +kernel
noncomputable def c3545 : VerifiedNonhalting4 := ⟨c3545M,
  GhostNGram.check_neverHalts c3545M c3545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3545t_closed)⟩
noncomputable def c3546M : Machine 4 := unpackMachine4 1134373577
noncomputable def c3546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3ffcc3333cfbc33fcccffd0f080f100c03fc33f4c3e
noncomputable def c3546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3546t⟩
theorem c3546t_closed : every (GhostNGram.checkLocal c3546M c3546S 1) c3546t.values = true := by
  decide +kernel
noncomputable def c3546 : VerifiedNonhalting4 := ⟨c3546M,
  GhostNGram.check_neverHalts c3546M c3546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3546t_closed)⟩
noncomputable def c3547M : Machine 4 := unpackMachine4 1134853577
noncomputable def c3547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc3f230f8cfd00c03fc03c4ffd
noncomputable def c3547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3547t⟩
theorem c3547t_closed : every (GhostNGram.checkLocal c3547M c3547S 1) c3547t.values = true := by
  decide +kernel
noncomputable def c3547 : VerifiedNonhalting4 := ⟨c3547M,
  GhostNGram.check_neverHalts c3547M c3547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3547t_closed)⟩
noncomputable def c3548M : Machine 4 := unpackMachine4 1135813577
noncomputable def c3548t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c330fc8c3e03c40300ff0cfd
noncomputable def c3548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3548t⟩
theorem c3548t_closed : every (GhostNGram.checkLocal c3548M c3548S 1) c3548t.values = true := by
  decide +kernel
noncomputable def c3548 : VerifiedNonhalting4 := ⟨c3548M,
  GhostNGram.check_neverHalts c3548M c3548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3548t_closed)⟩
noncomputable def c3549M : Machine 4 := unpackMachine4 3692933597
noncomputable def c3549tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0fd0c3f400f103fc7c03d3ffc003fc000c0f0f03cfc00ffc
noncomputable def c3549tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cf3ff3cf03303fccf0cf0c0f833fe0cff7cffd0fff43ffe
noncomputable def c3549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c3549tl c3549tr
noncomputable def c3549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3549t⟩
theorem c3549tl_closed : every (GhostNGram.checkLocal c3549M c3549S 2) c3549tl.values = true := by
  decide +kernel
theorem c3549tr_closed : every (GhostNGram.checkLocal c3549M c3549S 2) c3549tr.values = true := by
  decide +kernel
theorem c3549t_closed : every (GhostNGram.checkLocal c3549M c3549S 2) c3549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c3549tl c3549tr (by decide +kernel) c3549tl_closed c3549tr_closed
noncomputable def c3549 : VerifiedNonhalting4 := ⟨c3549M,
  GhostNGram.check_neverHalts c3549M c3549S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3549t_closed)⟩
noncomputable def c3550M : Machine 4 := unpackMachine4 10092933597
noncomputable def c3550tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e3cf8f3d33f4ffd03c43f100c00fc0ff0c3d
noncomputable def c3550tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccff3cc3f33ffbc33fccfff3
noncomputable def c3550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3550tl c3550tr
noncomputable def c3550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3550t⟩
theorem c3550tl_closed : every (GhostNGram.checkLocal c3550M c3550S 1) c3550tl.values = true := by
  decide +kernel
theorem c3550tr_closed : every (GhostNGram.checkLocal c3550M c3550S 1) c3550tr.values = true := by
  decide +kernel
theorem c3550t_closed : every (GhostNGram.checkLocal c3550M c3550S 1) c3550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3550tl c3550tr (by decide +kernel) c3550tl_closed c3550tr_closed
noncomputable def c3550 : VerifiedNonhalting4 := ⟨c3550M,
  GhostNGram.check_neverHalts c3550M c3550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3550t_closed)⟩
noncomputable def c3551M : Machine 4 := unpackMachine4 11372933597
noncomputable def c3551tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf8ffd30f83f100c03fc03c4cfd
noncomputable def c3551tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fc0ff33c3f33ffbc33f3cfff3
noncomputable def c3551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3551tl c3551tr
noncomputable def c3551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3551t⟩
theorem c3551tl_closed : every (GhostNGram.checkLocal c3551M c3551S 1) c3551tl.values = true := by
  decide +kernel
theorem c3551tr_closed : every (GhostNGram.checkLocal c3551M c3551S 1) c3551tr.values = true := by
  decide +kernel
theorem c3551t_closed : every (GhostNGram.checkLocal c3551M c3551S 1) c3551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3551tl c3551tr (by decide +kernel) c3551tl_closed c3551tr_closed
noncomputable def c3551 : VerifiedNonhalting4 := ⟨c3551M,
  GhostNGram.check_neverHalts c3551M c3551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3551t_closed)⟩
noncomputable def c3552M : Machine 4 := unpackMachine4 16492933597
noncomputable def c3552tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fd3c3f7f0fdfc0f400f103fc430fd0fff0f3fc03ff003fc000c0f0fc0cff0fffc
noncomputable def c3552tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffff03ffc3fff0cffc0ff33c3fcf3ff0fff8303e0cff8fffdfcff43ffdffff4f033
noncomputable def c3552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c3552tl c3552tr
noncomputable def c3552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3552t⟩
theorem c3552tl_closed : every (GhostNGram.checkLocal c3552M c3552S 2) c3552tl.values = true := by
  decide +kernel
theorem c3552tr_closed : every (GhostNGram.checkLocal c3552M c3552S 2) c3552tr.values = true := by
  decide +kernel
theorem c3552t_closed : every (GhostNGram.checkLocal c3552M c3552S 2) c3552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c3552tl c3552tr (by decide +kernel) c3552tl_closed c3552tr_closed
noncomputable def c3552 : VerifiedNonhalting4 := ⟨c3552M,
  GhostNGram.check_neverHalts c3552M c3552S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3552t_closed)⟩
noncomputable def c3553M : Machine 4 := unpackMachine4 24172933597
noncomputable def c3553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffc3f33ffbc33f0fccfd30f80f100c03fc0fc4cfe
noncomputable def c3553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3553t⟩
theorem c3553t_closed : every (GhostNGram.checkLocal c3553M c3553S 1) c3553t.values = true := by
  decide +kernel
noncomputable def c3553 : VerifiedNonhalting4 := ⟨c3553M,
  GhostNGram.check_neverHalts c3553M c3553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3553t_closed)⟩
noncomputable def c3554M : Machine 4 := unpackMachine4 3692941217
noncomputable def c3554tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbbe003cdab4af84d736adbbe00002a7400280079a52be003cdab400000f3595000135cd6540001e6b2810000000060000000032810000b9aca04af80000a9d
noncomputable def c3554tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1f779e6dbc1015eb9b6f04afbae6b9bdbbeeb9ae6f40579e6dbc12bee79ae6f6efb9e6b9bd2bee001e6f6efb80079bd000a79ae6f4002ae6b9bd
noncomputable def c3554tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3227749136045) c3554tll c3554tlr
noncomputable def c3554trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xafb80f37b6bbee03cded8002800048e000a03cdeb8002cd737ae7dde03cd774057cd735dd015e0056f05f778015bc1015e03cd775f77cd735dd
noncomputable def c3554trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x57ae6b84f7ddeb9ae13df77800784f015e79ae13df779e6b84f01520000e0df778000383bbef35cded8afb80007d6bbee0001f58057800784f
noncomputable def c3554tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 754787497910) c3554trl c3554trr
noncomputable def c3554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2162430499777) c3554tl c3554tr
noncomputable def c3554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26b980f35cd679ac0038000), (unpackWindows 6 3 5 0x2efb95f77dde02bc0028000), c3554t⟩
theorem c3554tll_closed : every (GhostNGram.checkLocal c3554M c3554S 2) c3554tll.values = true := by
  decide +kernel
theorem c3554tlr_closed : every (GhostNGram.checkLocal c3554M c3554S 2) c3554tlr.values = true := by
  decide +kernel
theorem c3554tl_closed : every (GhostNGram.checkLocal c3554M c3554S 2) c3554tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3227749136045) c3554tll c3554tlr (by decide +kernel) c3554tll_closed c3554tlr_closed
theorem c3554trl_closed : every (GhostNGram.checkLocal c3554M c3554S 2) c3554trl.values = true := by
  decide +kernel
theorem c3554trr_closed : every (GhostNGram.checkLocal c3554M c3554S 2) c3554trr.values = true := by
  decide +kernel
theorem c3554tr_closed : every (GhostNGram.checkLocal c3554M c3554S 2) c3554tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 754787497910) c3554trl c3554trr (by decide +kernel) c3554trl_closed c3554trr_closed
theorem c3554t_closed : every (GhostNGram.checkLocal c3554M c3554S 2) c3554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2162430499777) c3554tl c3554tr (by decide +kernel) c3554tl_closed c3554tr_closed
noncomputable def c3554 : VerifiedNonhalting4 := ⟨c3554M,
  GhostNGram.check_neverHalts c3554M c3554S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3554t_closed)⟩
noncomputable def c3555M : Machine 4 := unpackMachine4 4973101217
noncomputable def c3555tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc008ffdfff43fd33f7cfdcff40fd3fc7ff10fc403003c70f1cfc70fd
noncomputable def c3555tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcff03fc33303cccffffb3fe3ff8cfe30fb0fef3f8c33
noncomputable def c3555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c3555tl c3555tr
noncomputable def c3555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3555t⟩
theorem c3555tl_closed : every (GhostNGram.checkLocal c3555M c3555S 1) c3555tl.values = true := by
  decide +kernel
theorem c3555tr_closed : every (GhostNGram.checkLocal c3555M c3555S 1) c3555tr.values = true := by
  decide +kernel
theorem c3555t_closed : every (GhostNGram.checkLocal c3555M c3555S 1) c3555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c3555tl c3555tr (by decide +kernel) c3555tl_closed c3555tr_closed
noncomputable def c3555 : VerifiedNonhalting4 := ⟨c3555M,
  GhostNGram.check_neverHalts c3555M c3555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3555t_closed)⟩
noncomputable def c3556M : Machine 4 := unpackMachine4 4974701217
noncomputable def c3556tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff73fd3ff7cfdc3f4cfd0ff7ff1cfc4ff1c3c403030c00f10fc40fd
noncomputable def c3556tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3fc0ff0ccc0f333fffecff8ffe33fb03e30fb0fef3f8c33
noncomputable def c3556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3556tl c3556tr
noncomputable def c3556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3556t⟩
theorem c3556tl_closed : every (GhostNGram.checkLocal c3556M c3556S 1) c3556tl.values = true := by
  decide +kernel
theorem c3556tr_closed : every (GhostNGram.checkLocal c3556M c3556S 1) c3556tr.values = true := by
  decide +kernel
theorem c3556t_closed : every (GhostNGram.checkLocal c3556M c3556S 1) c3556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3556tl c3556tr (by decide +kernel) c3556tl_closed c3556tr_closed
noncomputable def c3556 : VerifiedNonhalting4 := ⟨c3556M,
  GhostNGram.check_neverHalts c3556M c3556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3556t_closed)⟩
noncomputable def c3557M : Machine 4 := unpackMachine4 8812941257
noncomputable def c3557tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff1fffc43ff1f03c40ff1cffc7f30c003c7330c000c0330c3cc30c0f1
noncomputable def c3557tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c33ff0cf3cffbf3fe3c0cc303ecc0f8c3fdcc3f403fdf0ff433fe
noncomputable def c3557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c3557tl c3557tr
noncomputable def c3557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c3557t⟩
theorem c3557tl_closed : every (GhostNGram.checkLocal c3557M c3557S 2) c3557tl.values = true := by
  decide +kernel
theorem c3557tr_closed : every (GhostNGram.checkLocal c3557M c3557S 2) c3557tr.values = true := by
  decide +kernel
theorem c3557t_closed : every (GhostNGram.checkLocal c3557M c3557S 2) c3557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c3557tl c3557tr (by decide +kernel) c3557tl_closed c3557tr_closed
noncomputable def c3557 : VerifiedNonhalting4 := ⟨c3557M,
  GhostNGram.check_neverHalts c3557M c3557S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3557t_closed)⟩
noncomputable def c3558M : Machine 4 := unpackMachine4 8812941357
noncomputable def c3558tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8cfd0ff4ffd03c43f100c0c0c3c3003d
noncomputable def c3558tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccffccfcf333f8ffef0cfff3
noncomputable def c3558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c3558tl c3558tr
noncomputable def c3558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3558t⟩
theorem c3558tl_closed : every (GhostNGram.checkLocal c3558M c3558S 1) c3558tl.values = true := by
  decide +kernel
theorem c3558tr_closed : every (GhostNGram.checkLocal c3558M c3558S 1) c3558tr.values = true := by
  decide +kernel
theorem c3558t_closed : every (GhostNGram.checkLocal c3558M c3558S 1) c3558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c3558tl c3558tr (by decide +kernel) c3558tl_closed c3558tr_closed
noncomputable def c3558 : VerifiedNonhalting4 := ⟨c3558M,
  GhostNGram.check_neverHalts c3558M c3558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3558t_closed)⟩
noncomputable def c3559M : Machine 4 := unpackMachine4 8812941377
noncomputable def c3559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f8f3e0ff4ffd00f83f103f4f0c00c0c0c03c4cfd
noncomputable def c3559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fff3f03ff0f3ccff333ff8c33f0cfcf3
noncomputable def c3559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3559tl c3559tr
noncomputable def c3559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3559t⟩
theorem c3559tl_closed : every (GhostNGram.checkLocal c3559M c3559S 1) c3559tl.values = true := by
  decide +kernel
theorem c3559tr_closed : every (GhostNGram.checkLocal c3559M c3559S 1) c3559tr.values = true := by
  decide +kernel
theorem c3559t_closed : every (GhostNGram.checkLocal c3559M c3559S 1) c3559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3559tl c3559tr (by decide +kernel) c3559tl_closed c3559tr_closed
noncomputable def c3559 : VerifiedNonhalting4 := ⟨c3559M,
  GhostNGram.check_neverHalts c3559M c3559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3559t_closed)⟩
noncomputable def c3560M : Machine 4 := unpackMachine4 8812941457
noncomputable def c3560tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7ab4a040002dab6950000000ca04b3cd5b09bcccf356c26f0000356d281ccf2b6c26f0002adb09bc2cf2b6c26f0b3c80f09bc0000000060000280f09bcccf203c26f0002d5b09bc
noncomputable def c3560tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x29ead5cd2cf27ab5734b3cb56d5cd9e667ab7304002b56d5cdccf2d5b5734059b56dcc19e66d5b73040598007cc1000003d5a540028007aa59e66001f3040599eadcc1
noncomputable def c3560tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89831061) c3560tll c3560tlr
noncomputable def c3560trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2cf2b6adedb33cadab7b6ccf20002e78002800048e2cf20002e78002adab7b6016603d5b94059d5ab6e59e6756adb94059adab6e52cf2001eb7733c8007add9e66b6adb9679980f56e5
noncomputable def c3560trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5780078579e5e001e15c0579ead82f015ed5b60be797b56d82f9e5e7ab60bf33c80f57b601520000e0c00280f57b62cf356adedb33cd5ab7b62cf203d5eda79b8000383
noncomputable def c3560tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 760919990) c3560trl c3560trr
noncomputable def c3560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3520965825997) c3560tl c3560tr
noncomputable def c3560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x3d4f56b56dab56b6ac0038000), (unpackWindows 6 3 5 0x333c96799e6602cc0028000), c3560t⟩
theorem c3560tll_closed : every (GhostNGram.checkLocal c3560M c3560S 2) c3560tll.values = true := by
  decide +kernel
theorem c3560tlr_closed : every (GhostNGram.checkLocal c3560M c3560S 2) c3560tlr.values = true := by
  decide +kernel
theorem c3560tl_closed : every (GhostNGram.checkLocal c3560M c3560S 2) c3560tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89831061) c3560tll c3560tlr (by decide +kernel) c3560tll_closed c3560tlr_closed
theorem c3560trl_closed : every (GhostNGram.checkLocal c3560M c3560S 2) c3560trl.values = true := by
  decide +kernel
theorem c3560trr_closed : every (GhostNGram.checkLocal c3560M c3560S 2) c3560trr.values = true := by
  decide +kernel
theorem c3560tr_closed : every (GhostNGram.checkLocal c3560M c3560S 2) c3560tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 760919990) c3560trl c3560trr (by decide +kernel) c3560trl_closed c3560trr_closed
theorem c3560t_closed : every (GhostNGram.checkLocal c3560M c3560S 2) c3560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3520965825997) c3560tl c3560tr (by decide +kernel) c3560tl_closed c3560tr_closed
noncomputable def c3560 : VerifiedNonhalting4 := ⟨c3560M,
  GhostNGram.check_neverHalts c3560M c3560S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3560t_closed)⟩
noncomputable def c3561M : Machine 4 := unpackMachine4 16492941217
noncomputable def c3561tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fdfcff7f0fd00ff433fdfc0f430fd000c000f103fc4f0fd
noncomputable def c3561tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffcf0333c3fcf3ff0c0f833fe0fff4fffdffff43ffe
noncomputable def c3561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c3561tl c3561tr
noncomputable def c3561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3561t⟩
theorem c3561tl_closed : every (GhostNGram.checkLocal c3561M c3561S 2) c3561tl.values = true := by
  decide +kernel
theorem c3561tr_closed : every (GhostNGram.checkLocal c3561M c3561S 2) c3561tr.values = true := by
  decide +kernel
theorem c3561t_closed : every (GhostNGram.checkLocal c3561M c3561S 2) c3561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c3561tl c3561tr (by decide +kernel) c3561tl_closed c3561tr_closed
noncomputable def c3561 : VerifiedNonhalting4 := ⟨c3561M,
  GhostNGram.check_neverHalts c3561M c3561S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3561t_closed)⟩
noncomputable def c3562M : Machine 4 := unpackMachine4 17772941217
noncomputable def c3562tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xad79e358b500011ac565400280078a5000a78d62d4000562b281000000006000000003281000078aca0400000f1595
noncomputable def c3562tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2b5e001e334056c6b1abd6bdb1ac6af405680f1abd000b58d62d4ad7d6358b57b5f58d62d5af680f1abd
noncomputable def c3562tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2119463819445) c3562tll c3562tlr
noncomputable def c3562trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2b5f1ac5b58ad780f16d67b5e03c5b5800280f16ae000a0001238ad7800099e7b5e0002678002c6b16ae
noncomputable def c3562trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6bdb58d5f1daf69e357c7015b58d5f1daf680077c701520000e0daf98000383015a001df1c0569e357c7
noncomputable def c3562tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2119506269910) c3562trl c3562trr
noncomputable def c3562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2119432173773) c3562tl c3562tr
noncomputable def c3562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2b1a9e358d6203c40038000), (unpackWindows 6 3 5 0x1ed795af6bda02b40028000), c3562t⟩
theorem c3562tll_closed : every (GhostNGram.checkLocal c3562M c3562S 2) c3562tll.values = true := by
  decide +kernel
theorem c3562tlr_closed : every (GhostNGram.checkLocal c3562M c3562S 2) c3562tlr.values = true := by
  decide +kernel
theorem c3562tl_closed : every (GhostNGram.checkLocal c3562M c3562S 2) c3562tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2119463819445) c3562tll c3562tlr (by decide +kernel) c3562tll_closed c3562tlr_closed
theorem c3562trl_closed : every (GhostNGram.checkLocal c3562M c3562S 2) c3562trl.values = true := by
  decide +kernel
theorem c3562trr_closed : every (GhostNGram.checkLocal c3562M c3562S 2) c3562trr.values = true := by
  decide +kernel
theorem c3562tr_closed : every (GhostNGram.checkLocal c3562M c3562S 2) c3562tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2119506269910) c3562trl c3562trr (by decide +kernel) c3562trl_closed c3562trr_closed
theorem c3562t_closed : every (GhostNGram.checkLocal c3562M c3562S 2) c3562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2119432173773) c3562tl c3562tr (by decide +kernel) c3562tl_closed c3562tr_closed
noncomputable def c3562 : VerifiedNonhalting4 := ⟨c3562M,
  GhostNGram.check_neverHalts c3562M c3562S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3562t_closed)⟩
noncomputable def c3563M : Machine 4 := unpackMachine4 21612941357
noncomputable def c3563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8cfd0ff4ffd03c43f100c0ccc3f3033d
noncomputable def c3563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc3ffcffcfffccfcf333f8ffef0cfff3
noncomputable def c3563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c3563tl c3563tr
noncomputable def c3563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3563t⟩
theorem c3563tl_closed : every (GhostNGram.checkLocal c3563M c3563S 1) c3563tl.values = true := by
  decide +kernel
theorem c3563tr_closed : every (GhostNGram.checkLocal c3563M c3563S 1) c3563tr.values = true := by
  decide +kernel
theorem c3563t_closed : every (GhostNGram.checkLocal c3563M c3563S 1) c3563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c3563tl c3563tr (by decide +kernel) c3563tl_closed c3563tr_closed
noncomputable def c3563 : VerifiedNonhalting4 := ⟨c3563M,
  GhostNGram.check_neverHalts c3563M c3563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3563t_closed)⟩
noncomputable def c3564M : Machine 4 := unpackMachine4 21612941377
noncomputable def c3564tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f8cfd0ff40f100c0ccc3f303f1
noncomputable def c3564tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fccf333f8ffef0ccff3
noncomputable def c3564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c3564tl c3564tr
noncomputable def c3564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3564t⟩
theorem c3564tl_closed : every (GhostNGram.checkLocal c3564M c3564S 1) c3564tl.values = true := by
  decide +kernel
theorem c3564tr_closed : every (GhostNGram.checkLocal c3564M c3564S 1) c3564tr.values = true := by
  decide +kernel
theorem c3564t_closed : every (GhostNGram.checkLocal c3564M c3564S 1) c3564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c3564tl c3564tr (by decide +kernel) c3564tl_closed c3564tr_closed
noncomputable def c3564 : VerifiedNonhalting4 := ⟨c3564M,
  GhostNGram.check_neverHalts c3564M c3564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3564t_closed)⟩
noncomputable def c3565M : Machine 4 := unpackMachine4 2412949237
noncomputable def c3565t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c3fecffbc33c3c4cfd00c300c03c4c3e
noncomputable def c3565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3565t⟩
theorem c3565t_closed : every (GhostNGram.checkLocal c3565M c3565S 1) c3565t.values = true := by
  decide +kernel
noncomputable def c3565 : VerifiedNonhalting4 := ⟨c3565M,
  GhostNGram.check_neverHalts c3565M c3565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3565t_closed)⟩
noncomputable def c3566M : Machine 4 := unpackMachine4 2412949297
noncomputable def c3566t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33333c3fecff8033c3c4cfd00c300c03c4c3e
noncomputable def c3566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3566t⟩
theorem c3566t_closed : every (GhostNGram.checkLocal c3566M c3566S 1) c3566t.values = true := by
  decide +kernel
noncomputable def c3566 : VerifiedNonhalting4 := ⟨c3566M,
  GhostNGram.check_neverHalts c3566M c3566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3566t_closed)⟩
noncomputable def c3567M : Machine 4 := unpackMachine4 2412949557
noncomputable def c3567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff0ccccf3ffbc3e0ffbffef3f7cf133f40f100c303c33c4c3e
noncomputable def c3567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3567t⟩
theorem c3567t_closed : every (GhostNGram.checkLocal c3567M c3567S 1) c3567t.values = true := by
  decide +kernel
noncomputable def c3567 : VerifiedNonhalting4 := ⟨c3567M,
  GhostNGram.check_neverHalts c3567M c3567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3567t_closed)⟩
noncomputable def c3568M : Machine 4 := unpackMachine4 6252949217
noncomputable def c3568t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300f333f3fe00cfc3333f4c3e00c00f1c3c43fe
noncomputable def c3568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3568t⟩
theorem c3568t_closed : every (GhostNGram.checkLocal c3568M c3568S 1) c3568t.values = true := by
  decide +kernel
noncomputable def c3568 : VerifiedNonhalting4 := ⟨c3568M,
  GhostNGram.check_neverHalts c3568M c3568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3568t_closed)⟩
noncomputable def c3569M : Machine 4 := unpackMachine4 8812949237
noncomputable def c3569tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc4ff133c7f0c03c7cf10c30c0cf0300f000c3030c3c0f0c
noncomputable def c3569tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fc333ffbffef03ccfef3f8c3e33f7cfdf0f83fe
noncomputable def c3569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c3569tl c3569tr
noncomputable def c3569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3569t⟩
theorem c3569tl_closed : every (GhostNGram.checkLocal c3569M c3569S 1) c3569tl.values = true := by
  decide +kernel
theorem c3569tr_closed : every (GhostNGram.checkLocal c3569M c3569S 1) c3569tr.values = true := by
  decide +kernel
theorem c3569t_closed : every (GhostNGram.checkLocal c3569M c3569S 1) c3569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c3569tl c3569tr (by decide +kernel) c3569tl_closed c3569tr_closed
noncomputable def c3569 : VerifiedNonhalting4 := ⟨c3569M,
  GhostNGram.check_neverHalts c3569M c3569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3569t_closed)⟩
noncomputable def c3570M : Machine 4 := unpackMachine4 8812949257
noncomputable def c3570t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c3fef0cccfd00c030c03c4c3e
noncomputable def c3570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3570t⟩
theorem c3570t_closed : every (GhostNGram.checkLocal c3570M c3570S 1) c3570t.values = true := by
  decide +kernel
noncomputable def c3570 : VerifiedNonhalting4 := ⟨c3570M,
  GhostNGram.check_neverHalts c3570M c3570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3570t_closed)⟩
noncomputable def c3571M : Machine 4 := unpackMachine4 8812949297
noncomputable def c3571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfd3fc7cf10fc7ff103c4f0cfc33c0c00c0c0c0c30cf1
noncomputable def c3571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33f0f3f0cc0f3f03cffefffbcfef0f8cfe0ffb033
noncomputable def c3571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3571tl c3571tr
noncomputable def c3571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3571t⟩
theorem c3571tl_closed : every (GhostNGram.checkLocal c3571M c3571S 1) c3571tl.values = true := by
  decide +kernel
theorem c3571tr_closed : every (GhostNGram.checkLocal c3571M c3571S 1) c3571tr.values = true := by
  decide +kernel
theorem c3571t_closed : every (GhostNGram.checkLocal c3571M c3571S 1) c3571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3571tl c3571tr (by decide +kernel) c3571tl_closed c3571tr_closed
noncomputable def c3571 : VerifiedNonhalting4 := ⟨c3571M,
  GhostNGram.check_neverHalts c3571M c3571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3571t_closed)⟩
noncomputable def c3572M : Machine 4 := unpackMachine4 8812949337
noncomputable def c3572t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcff3cfc33fccfff33cf8ffd30f80f100c030c33f43fe
noncomputable def c3572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3572t⟩
theorem c3572t_closed : every (GhostNGram.checkLocal c3572M c3572S 1) c3572t.values = true := by
  decide +kernel
noncomputable def c3572 : VerifiedNonhalting4 := ⟨c3572M,
  GhostNGram.check_neverHalts c3572M c3572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3572t_closed)⟩
noncomputable def c3573M : Machine 4 := unpackMachine4 8812949397
noncomputable def c3573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcfffccccffccc033f0cfcf33cf8ffd30f80f100c030c33f43fe
noncomputable def c3573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3573t⟩
theorem c3573t_closed : every (GhostNGram.checkLocal c3573M c3573S 1) c3573t.values = true := by
  decide +kernel
noncomputable def c3573 : VerifiedNonhalting4 := ⟨c3573M,
  GhostNGram.check_neverHalts c3573M c3573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3573t_closed)⟩
noncomputable def c3574M : Machine 4 := unpackMachine4 8812949457
noncomputable def c3574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4cf1f3c7f3c00c033c3cf00f1
noncomputable def c3574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc33333cffe30fbc3e0ffbffe
noncomputable def c3574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3574tl c3574tr
noncomputable def c3574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3574t⟩
theorem c3574tl_closed : every (GhostNGram.checkLocal c3574M c3574S 1) c3574tl.values = true := by
  decide +kernel
theorem c3574tr_closed : every (GhostNGram.checkLocal c3574M c3574S 1) c3574tr.values = true := by
  decide +kernel
theorem c3574t_closed : every (GhostNGram.checkLocal c3574M c3574S 1) c3574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3574tl c3574tr (by decide +kernel) c3574tl_closed c3574tr_closed
noncomputable def c3574 : VerifiedNonhalting4 := ⟨c3574M,
  GhostNGram.check_neverHalts c3574M c3574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3574t_closed)⟩
noncomputable def c3575M : Machine 4 := unpackMachine4 8812949537
noncomputable def c3575tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3e3cf8cfd03c43f13ff433c3cf03f000c00f030f00fc
noncomputable def c3575tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcffc3cccff33fcf3ffcfc330ff8ffefccfc0f
noncomputable def c3575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3575tl c3575tr
noncomputable def c3575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3575t⟩
theorem c3575tl_closed : every (GhostNGram.checkLocal c3575M c3575S 1) c3575tl.values = true := by
  decide +kernel
theorem c3575tr_closed : every (GhostNGram.checkLocal c3575M c3575S 1) c3575tr.values = true := by
  decide +kernel
theorem c3575t_closed : every (GhostNGram.checkLocal c3575M c3575S 1) c3575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3575tl c3575tr (by decide +kernel) c3575tl_closed c3575tr_closed
noncomputable def c3575 : VerifiedNonhalting4 := ⟨c3575M,
  GhostNGram.check_neverHalts c3575M c3575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3575t_closed)⟩
noncomputable def c3576M : Machine 4 := unpackMachine4 8812949557
noncomputable def c3576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcff3cfc33fccfff33cf8ffd30f80f100c033c33f43fe
noncomputable def c3576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3576t⟩
theorem c3576t_closed : every (GhostNGram.checkLocal c3576M c3576S 1) c3576t.values = true := by
  decide +kernel
noncomputable def c3576 : VerifiedNonhalting4 := ⟨c3576M,
  GhostNGram.check_neverHalts c3576M c3576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3576t_closed)⟩
noncomputable def c3577M : Machine 4 := unpackMachine4 8812949597
noncomputable def c3577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfe0ff8c3e33f4ffd3cf8f3c03c4c3c00c03300cf03f1
noncomputable def c3577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf033cccff33fff3f03c0f3f0cff33f3cff0f
noncomputable def c3577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3577tl c3577tr
noncomputable def c3577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3577t⟩
theorem c3577tl_closed : every (GhostNGram.checkLocal c3577M c3577S 1) c3577tl.values = true := by
  decide +kernel
theorem c3577tr_closed : every (GhostNGram.checkLocal c3577M c3577S 1) c3577tr.values = true := by
  decide +kernel
theorem c3577t_closed : every (GhostNGram.checkLocal c3577M c3577S 1) c3577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3577tl c3577tr (by decide +kernel) c3577tl_closed c3577tr_closed
noncomputable def c3577 : VerifiedNonhalting4 := ⟨c3577M,
  GhostNGram.check_neverHalts c3577M c3577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3577t_closed)⟩
noncomputable def c3578M : Machine 4 := unpackMachine4 10093909217
noncomputable def c3578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3fff3333ff330ffbc33f3ccc3e3ff40c20cf40300cc00f133f4f3e
noncomputable def c3578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3578t⟩
theorem c3578t_closed : every (GhostNGram.checkLocal c3578M c3578S 1) c3578t.values = true := by
  decide +kernel
noncomputable def c3578 : VerifiedNonhalting4 := ⟨c3578M,
  GhostNGram.check_neverHalts c3578M c3578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3578t_closed)⟩
noncomputable def c3579M : Machine 4 := unpackMachine4 10095509217
noncomputable def c3579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80fe03c8cfd3ff4c3e0cf403d30f40f100c03f00fc4f3d
noncomputable def c3579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333cf0ffc3fccf303fcf3ffcfc330ff8ffefccfc0f
noncomputable def c3579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3579tl c3579tr
noncomputable def c3579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3579t⟩
theorem c3579tl_closed : every (GhostNGram.checkLocal c3579M c3579S 1) c3579tl.values = true := by
  decide +kernel
theorem c3579tr_closed : every (GhostNGram.checkLocal c3579M c3579S 1) c3579tr.values = true := by
  decide +kernel
theorem c3579t_closed : every (GhostNGram.checkLocal c3579M c3579S 1) c3579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3579tl c3579tr (by decide +kernel) c3579tl_closed c3579tr_closed
noncomputable def c3579 : VerifiedNonhalting4 := ⟨c3579M,
  GhostNGram.check_neverHalts c3579M c3579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3579t_closed)⟩
noncomputable def c3580M : Machine 4 := unpackMachine4 11373909217
noncomputable def c3580tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33e3ff43c230f8cfd00c033003c43fd
noncomputable def c3580tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf3fcfff3333ccf30ffbc33fccfcf3
noncomputable def c3580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c3580tl c3580tr
noncomputable def c3580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3580t⟩
theorem c3580tl_closed : every (GhostNGram.checkLocal c3580M c3580S 1) c3580tl.values = true := by
  decide +kernel
theorem c3580tr_closed : every (GhostNGram.checkLocal c3580M c3580S 1) c3580tr.values = true := by
  decide +kernel
theorem c3580t_closed : every (GhostNGram.checkLocal c3580M c3580S 1) c3580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c3580tl c3580tr (by decide +kernel) c3580tl_closed c3580tr_closed
noncomputable def c3580 : VerifiedNonhalting4 := ⟨c3580M,
  GhostNGram.check_neverHalts c3580M c3580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3580t_closed)⟩
noncomputable def c3581M : Machine 4 := unpackMachine4 11375509217
noncomputable def c3581tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf8cfe0fc8c3e0cf8cfd0ff40f100c03f00fc4ffd
noncomputable def c3581tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fc0f333fccff3ccff33ffbc3333cfff3
noncomputable def c3581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c3581tl c3581tr
noncomputable def c3581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3581t⟩
theorem c3581tl_closed : every (GhostNGram.checkLocal c3581M c3581S 1) c3581tl.values = true := by
  decide +kernel
theorem c3581tr_closed : every (GhostNGram.checkLocal c3581M c3581S 1) c3581tr.values = true := by
  decide +kernel
theorem c3581t_closed : every (GhostNGram.checkLocal c3581M c3581S 1) c3581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c3581tl c3581tr (by decide +kernel) c3581tl_closed c3581tr_closed
noncomputable def c3581 : VerifiedNonhalting4 := ⟨c3581M,
  GhostNGram.check_neverHalts c3581M c3581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3581t_closed)⟩
noncomputable def c3582M : Machine 4 := unpackMachine4 12652949217
noncomputable def c3582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0c3cccff3cfc33fccfff30ff8c3e3cf8cfd00c00f13ff4033
noncomputable def c3582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3582t⟩
theorem c3582t_closed : every (GhostNGram.checkLocal c3582M c3582S 1) c3582t.values = true := by
  decide +kernel
noncomputable def c3582 : VerifiedNonhalting4 := ⟨c3582M,
  GhostNGram.check_neverHalts c3582M c3582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3582t_closed)⟩
noncomputable def c3583M : Machine 4 := unpackMachine4 15212949237
noncomputable def c3583t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3333fcffef0f83fefffbcfdf3c4cfd03c4030c0c3c0c33c4c3e
noncomputable def c3583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3583t⟩
theorem c3583t_closed : every (GhostNGram.checkLocal c3583M c3583S 1) c3583t.values = true := by
  decide +kernel
noncomputable def c3583 : VerifiedNonhalting4 := ⟨c3583M,
  GhostNGram.check_neverHalts c3583M c3583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3583t_closed)⟩
noncomputable def c3584M : Machine 4 := unpackMachine4 15212949297
noncomputable def c3584t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3333ffffe0ff8ffec0ccc3e33f7cfd33c4030f0300f1f3c7c3e
noncomputable def c3584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3584t⟩
theorem c3584t_closed : every (GhostNGram.checkLocal c3584M c3584S 1) c3584t.values = true := by
  decide +kernel
noncomputable def c3584 : VerifiedNonhalting4 := ⟨c3584M,
  GhostNGram.check_neverHalts c3584M c3584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3584t_closed)⟩
noncomputable def c3585M : Machine 4 := unpackMachine4 15212949337
noncomputable def c3585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fcc3e0ffbc33f0300f100c000c3030cfd
noncomputable def c3585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3585t⟩
theorem c3585t_closed : every (GhostNGram.checkLocal c3585M c3585S 1) c3585t.values = true := by
  decide +kernel
noncomputable def c3585 : VerifiedNonhalting4 := ⟨c3585M,
  GhostNGram.check_neverHalts c3585M c3585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3585t_closed)⟩
noncomputable def c3586M : Machine 4 := unpackMachine4 15212949357
noncomputable def c3586t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fccff03f83fef0ccc3d33f7c0c00c3c3003c4c3e
noncomputable def c3586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3586t⟩
theorem c3586t_closed : every (GhostNGram.checkLocal c3586M c3586S 1) c3586t.values = true := by
  decide +kernel
noncomputable def c3586 : VerifiedNonhalting4 := ⟨c3586M,
  GhostNGram.check_neverHalts c3586M c3586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3586t_closed)⟩
noncomputable def c3587M : Machine 4 := unpackMachine4 15212949377
noncomputable def c3587t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3fef0cccfd00c3c0c03c4c3e
noncomputable def c3587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3587t⟩
theorem c3587t_closed : every (GhostNGram.checkLocal c3587M c3587S 1) c3587t.values = true := by
  decide +kernel
noncomputable def c3587 : VerifiedNonhalting4 := ⟨c3587M,
  GhostNGram.check_neverHalts c3587M c3587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3587t_closed)⟩
noncomputable def c3588M : Machine 4 := unpackMachine4 15212949397
noncomputable def c3588t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3fef0ccc3f03c4cfd00c3c30f030c3e
noncomputable def c3588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3588t⟩
theorem c3588t_closed : every (GhostNGram.checkLocal c3588M c3588S 1) c3588t.values = true := by
  decide +kernel
noncomputable def c3588 : VerifiedNonhalting4 := ⟨c3588M,
  GhostNGram.check_neverHalts c3588M c3588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3588t_closed)⟩
noncomputable def c3589M : Machine 4 := unpackMachine4 15212949437
noncomputable def c3589t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffffe0ff8ffef0cccfdf3f7c3c00c3c3003c4c3e
noncomputable def c3589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3589t⟩
theorem c3589t_closed : every (GhostNGram.checkLocal c3589M c3589S 1) c3589t.values = true := by
  decide +kernel
noncomputable def c3589 : VerifiedNonhalting4 := ⟨c3589M,
  GhostNGram.check_neverHalts c3589M c3589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3589t_closed)⟩
noncomputable def c3590M : Machine 4 := unpackMachine4 15212949497
noncomputable def c3590t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff3ffbffef0cfcfd30f80f100c3c3c33f43fe
noncomputable def c3590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3590t⟩
theorem c3590t_closed : every (GhostNGram.checkLocal c3590M c3590S 1) c3590t.values = true := by
  decide +kernel
noncomputable def c3590 : VerifiedNonhalting4 := ⟨c3590M,
  GhostNGram.check_neverHalts c3590M c3590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3590t_closed)⟩
noncomputable def c3591M : Machine 4 := unpackMachine4 15212949537
noncomputable def c3591tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4cfd3ff3ffc03c4cfcf3f03f000c3c30f0f03fc
noncomputable def c3591tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff3ffbffe30f8cfe0ffbc33
noncomputable def c3591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3591tl c3591tr
noncomputable def c3591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3591t⟩
theorem c3591tl_closed : every (GhostNGram.checkLocal c3591M c3591S 1) c3591tl.values = true := by
  decide +kernel
theorem c3591tr_closed : every (GhostNGram.checkLocal c3591M c3591S 1) c3591tr.values = true := by
  decide +kernel
theorem c3591t_closed : every (GhostNGram.checkLocal c3591M c3591S 1) c3591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3591tl c3591tr (by decide +kernel) c3591tl_closed c3591tr_closed
noncomputable def c3591 : VerifiedNonhalting4 := ⟨c3591M,
  GhostNGram.check_neverHalts c3591M c3591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3591t_closed)⟩
noncomputable def c3592M : Machine 4 := unpackMachine4 15212949557
noncomputable def c3592t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3fef0cccfd00c3c3c03c4c3e
noncomputable def c3592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3592t⟩
theorem c3592t_closed : every (GhostNGram.checkLocal c3592M c3592S 1) c3592t.values = true := by
  decide +kernel
noncomputable def c3592 : VerifiedNonhalting4 := ⟨c3592M,
  GhostNGram.check_neverHalts c3592M c3592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3592t_closed)⟩
noncomputable def c3593M : Machine 4 := unpackMachine4 15212949577
noncomputable def c3593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffffe0ff8ffef0cccfef3f4c3e03c4030f0c3c3c33f7cfe
noncomputable def c3593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3593t⟩
theorem c3593t_closed : every (GhostNGram.checkLocal c3593M c3593S 1) c3593t.values = true := by
  decide +kernel
noncomputable def c3593 : VerifiedNonhalting4 := ⟨c3593M,
  GhostNGram.check_neverHalts c3593M c3593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3593t_closed)⟩
noncomputable def c3594M : Machine 4 := unpackMachine4 15212949597
noncomputable def c3594t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3fef0cccfd00c3c3c03c4c3e
noncomputable def c3594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3594t⟩
theorem c3594t_closed : every (GhostNGram.checkLocal c3594M c3594S 1) c3594t.values = true := by
  decide +kernel
noncomputable def c3594 : VerifiedNonhalting4 := ⟨c3594M,
  GhostNGram.check_neverHalts c3594M c3594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3594t_closed)⟩
noncomputable def c3595M : Machine 4 := unpackMachine4 16493109217
noncomputable def c3595tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00bc3d33f7cfd03c4cf100c3030f0c7cf1
noncomputable def c3595tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc33f0fccff0ff8ffef0f8cfef3fbffe
noncomputable def c3595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3595tl c3595tr
noncomputable def c3595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3595t⟩
theorem c3595tl_closed : every (GhostNGram.checkLocal c3595M c3595S 1) c3595tl.values = true := by
  decide +kernel
theorem c3595tr_closed : every (GhostNGram.checkLocal c3595M c3595S 1) c3595tr.values = true := by
  decide +kernel
theorem c3595t_closed : every (GhostNGram.checkLocal c3595M c3595S 1) c3595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3595tl c3595tr (by decide +kernel) c3595tl_closed c3595tr_closed
noncomputable def c3595 : VerifiedNonhalting4 := ⟨c3595M,
  GhostNGram.check_neverHalts c3595M c3595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3595t_closed)⟩
noncomputable def c3596M : Machine 4 := unpackMachine4 16494709217
noncomputable def c3596tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e33f7cfdf0c80f100c3c30f0c7c3d
noncomputable def c3596tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffffef3f83fe3ffbc33
noncomputable def c3596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3596tl c3596tr
noncomputable def c3596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3596t⟩
theorem c3596tl_closed : every (GhostNGram.checkLocal c3596M c3596S 1) c3596tl.values = true := by
  decide +kernel
theorem c3596tr_closed : every (GhostNGram.checkLocal c3596M c3596S 1) c3596tr.values = true := by
  decide +kernel
theorem c3596t_closed : every (GhostNGram.checkLocal c3596M c3596S 1) c3596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3596tl c3596tr (by decide +kernel) c3596tl_closed c3596tr_closed
noncomputable def c3596 : VerifiedNonhalting4 := ⟨c3596M,
  GhostNGram.check_neverHalts c3596M c3596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3596t_closed)⟩
noncomputable def c3597M : Machine 4 := unpackMachine4 17772949217
noncomputable def c3597t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff3ffbffef0ccc3ef0f8cfd00c00f1f3f43fe
noncomputable def c3597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3597t⟩
theorem c3597t_closed : every (GhostNGram.checkLocal c3597M c3597S 1) c3597t.values = true := by
  decide +kernel
noncomputable def c3597 : VerifiedNonhalting4 := ⟨c3597M,
  GhostNGram.check_neverHalts c3597M c3597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3597t_closed)⟩
noncomputable def c3598M : Machine 4 := unpackMachine4 19052949217
noncomputable def c3598t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfffffbc33f0fcc3e0ff8cfd00c00f1f3f4ffe
noncomputable def c3598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3598t⟩
theorem c3598t_closed : every (GhostNGram.checkLocal c3598M c3598S 1) c3598t.values = true := by
  decide +kernel
noncomputable def c3598 : VerifiedNonhalting4 := ⟨c3598M,
  GhostNGram.check_neverHalts c3598M c3598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3598t_closed)⟩
noncomputable def c3599M : Machine 4 := unpackMachine4 21612949237
noncomputable def c3599t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fcc3e0ffbc330f300f100c000c0330cfd
noncomputable def c3599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3599t⟩
theorem c3599t_closed : every (GhostNGram.checkLocal c3599M c3599S 1) c3599t.values = true := by
  decide +kernel
noncomputable def c3599 : VerifiedNonhalting4 := ⟨c3599M,
  GhostNGram.check_neverHalts c3599M c3599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3599t_closed)⟩
noncomputable def c3600M : Machine 4 := unpackMachine4 21612949337
noncomputable def c3600t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfffffcccfffccc3fef0cfcf330f8cfd3ff43cc00c033003c4f3e
noncomputable def c3600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3600t⟩
theorem c3600t_closed : every (GhostNGram.checkLocal c3600M c3600S 1) c3600t.values = true := by
  decide +kernel
noncomputable def c3600 : VerifiedNonhalting4 := ⟨c3600M,
  GhostNGram.check_neverHalts c3600M c3600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3600t_closed)⟩
noncomputable def c3601M : Machine 4 := unpackMachine4 21612949397
noncomputable def c3601t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfffffcccfffccfc330ccfcf33cf8ffd30f80f100c03cc33f43fe
noncomputable def c3601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3601t⟩
theorem c3601t_closed : every (GhostNGram.checkLocal c3601M c3601S 1) c3601t.values = true := by
  decide +kernel
noncomputable def c3601 : VerifiedNonhalting4 := ⟨c3601M,
  GhostNGram.check_neverHalts c3601M c3601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3601t_closed)⟩
noncomputable def c3602M : Machine 4 := unpackMachine4 21612949437
noncomputable def c3602tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc00c3c30f0f3cfc
noncomputable def c3602tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3333fcffef3f4c3e0ffbffe
noncomputable def c3602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3602tl c3602tr
noncomputable def c3602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3602t⟩
theorem c3602tl_closed : every (GhostNGram.checkLocal c3602M c3602S 1) c3602tl.values = true := by
  decide +kernel
theorem c3602tr_closed : every (GhostNGram.checkLocal c3602M c3602S 1) c3602tr.values = true := by
  decide +kernel
theorem c3602t_closed : every (GhostNGram.checkLocal c3602M c3602S 1) c3602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3602tl c3602tr (by decide +kernel) c3602tl_closed c3602tr_closed
noncomputable def c3602 : VerifiedNonhalting4 := ⟨c3602M,
  GhostNGram.check_neverHalts c3602M c3602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3602t_closed)⟩
noncomputable def c3603M : Machine 4 := unpackMachine4 21612949457
noncomputable def c3603t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3fef0cccfd00c03fc03c4c3e
noncomputable def c3603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3603t⟩
theorem c3603t_closed : every (GhostNGram.checkLocal c3603M c3603S 1) c3603t.values = true := by
  decide +kernel
noncomputable def c3603 : VerifiedNonhalting4 := ⟨c3603M,
  GhostNGram.check_neverHalts c3603M c3603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3603t_closed)⟩
noncomputable def c3604M : Machine 4 := unpackMachine4 21612949477
noncomputable def c3604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f80f133f7cfd0ff0ffc00c0cfcf3f3ffc
noncomputable def c3604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0cfc3f33fcffe33fbcfe0ffbffe
noncomputable def c3604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3604tl c3604tr
noncomputable def c3604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3604t⟩
theorem c3604tl_closed : every (GhostNGram.checkLocal c3604M c3604S 1) c3604tl.values = true := by
  decide +kernel
theorem c3604tr_closed : every (GhostNGram.checkLocal c3604M c3604S 1) c3604tr.values = true := by
  decide +kernel
theorem c3604t_closed : every (GhostNGram.checkLocal c3604M c3604S 1) c3604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3604tl c3604tr (by decide +kernel) c3604tl_closed c3604tr_closed
noncomputable def c3604 : VerifiedNonhalting4 := ⟨c3604M,
  GhostNGram.check_neverHalts c3604M c3604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3604t_closed)⟩
noncomputable def c3605M : Machine 4 := unpackMachine4 21612949497
noncomputable def c3605t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3fef0cccfd00c03fc03c4c3e
noncomputable def c3605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3605t⟩
theorem c3605t_closed : every (GhostNGram.checkLocal c3605M c3605S 1) c3605t.values = true := by
  decide +kernel
noncomputable def c3605 : VerifiedNonhalting4 := ⟨c3605M,
  GhostNGram.check_neverHalts c3605M c3605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3605t_closed)⟩
noncomputable def c3606M : Machine 4 := unpackMachine4 21612949537
noncomputable def c3606tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e03c43f133f43fc00c03f033f0ffc
noncomputable def c3606tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f0ff8ffef0cccff
noncomputable def c3606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3606tl c3606tr
noncomputable def c3606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3606t⟩
theorem c3606tl_closed : every (GhostNGram.checkLocal c3606M c3606S 1) c3606tl.values = true := by
  decide +kernel
theorem c3606tr_closed : every (GhostNGram.checkLocal c3606M c3606S 1) c3606tr.values = true := by
  decide +kernel
theorem c3606t_closed : every (GhostNGram.checkLocal c3606M c3606S 1) c3606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3606tl c3606tr (by decide +kernel) c3606tl_closed c3606tr_closed
noncomputable def c3606 : VerifiedNonhalting4 := ⟨c3606M,
  GhostNGram.check_neverHalts c3606M c3606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3606t_closed)⟩
noncomputable def c3607M : Machine 4 := unpackMachine4 21612949597
noncomputable def c3607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f83f133f4c3e0ff0ffc00c03f033f00f1
noncomputable def c3607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f3ffbc330fcccff
noncomputable def c3607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c3607tl c3607tr
noncomputable def c3607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3607t⟩
theorem c3607tl_closed : every (GhostNGram.checkLocal c3607M c3607S 1) c3607tl.values = true := by
  decide +kernel
theorem c3607tr_closed : every (GhostNGram.checkLocal c3607M c3607S 1) c3607tr.values = true := by
  decide +kernel
theorem c3607t_closed : every (GhostNGram.checkLocal c3607M c3607S 1) c3607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c3607tl c3607tr (by decide +kernel) c3607tl_closed c3607tr_closed
noncomputable def c3607 : VerifiedNonhalting4 := ⟨c3607M,
  GhostNGram.check_neverHalts c3607M c3607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3607t_closed)⟩
noncomputable def c3608M : Machine 4 := unpackMachine4 22893909217
noncomputable def c3608t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fffff333fff330ffbc33f3ccc3e3ff43c233f40300cc00f10ff4f3e
noncomputable def c3608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3608t⟩
theorem c3608t_closed : every (GhostNGram.checkLocal c3608M c3608S 1) c3608t.values = true := by
  decide +kernel
noncomputable def c3608 : VerifiedNonhalting4 := ⟨c3608M,
  GhostNGram.check_neverHalts c3608M c3608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3608t_closed)⟩
noncomputable def c3609M : Machine 4 := unpackMachine4 22895509217
noncomputable def c3609tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e0ff4ffd0fc83f100c03f003c4cfd
noncomputable def c3609tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f0ff8ffef0cccff
noncomputable def c3609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3609tl c3609tr
noncomputable def c3609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3609t⟩
theorem c3609tl_closed : every (GhostNGram.checkLocal c3609M c3609S 1) c3609tl.values = true := by
  decide +kernel
theorem c3609tr_closed : every (GhostNGram.checkLocal c3609M c3609S 1) c3609tr.values = true := by
  decide +kernel
theorem c3609t_closed : every (GhostNGram.checkLocal c3609M c3609S 1) c3609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3609tl c3609tr (by decide +kernel) c3609tl_closed c3609tr_closed
noncomputable def c3609 : VerifiedNonhalting4 := ⟨c3609M,
  GhostNGram.check_neverHalts c3609M c3609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3609t_closed)⟩
noncomputable def c3610M : Machine 4 := unpackMachine4 24172949217
noncomputable def c3610t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0ffbc3333f403003c4c3e
noncomputable def c3610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3610t⟩
theorem c3610t_closed : every (GhostNGram.checkLocal c3610M c3610S 1) c3610t.values = true := by
  decide +kernel
noncomputable def c3610 : VerifiedNonhalting4 := ⟨c3610M,
  GhostNGram.check_neverHalts c3610M c3610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3610t_closed)⟩
noncomputable def c3611M : Machine 4 := unpackMachine4 25452949217
noncomputable def c3611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff0fcfc3ff3fcffe33f83fe33f403003c43f130fbc33
noncomputable def c3611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3611t⟩
theorem c3611t_closed : every (GhostNGram.checkLocal c3611M c3611S 1) c3611t.values = true := by
  decide +kernel
noncomputable def c3611 : VerifiedNonhalting4 := ⟨c3611M,
  GhostNGram.check_neverHalts c3611M c3611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3611t_closed)⟩
noncomputable def c3612M : Machine 4 := unpackMachine4 2412957257
noncomputable def c3612tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff100f73f1f3c43f13fc40f1c3c40cc00c3030c330cf1
noncomputable def c3612tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cfc3cfc0fcf3fcfef0cfc3ef3f4c3e33f80f3
noncomputable def c3612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3612tl c3612tr
noncomputable def c3612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3612t⟩
theorem c3612tl_closed : every (GhostNGram.checkLocal c3612M c3612S 1) c3612tl.values = true := by
  decide +kernel
theorem c3612tr_closed : every (GhostNGram.checkLocal c3612M c3612S 1) c3612tr.values = true := by
  decide +kernel
theorem c3612t_closed : every (GhostNGram.checkLocal c3612M c3612S 1) c3612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3612tl c3612tr (by decide +kernel) c3612tl_closed c3612tr_closed
noncomputable def c3612 : VerifiedNonhalting4 := ⟨c3612M,
  GhostNGram.check_neverHalts c3612M c3612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3612t_closed)⟩
noncomputable def c3613M : Machine 4 := unpackMachine4 2412957477
noncomputable def c3613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3cf30fbc3303c403003f0cfd
noncomputable def c3613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3613t⟩
theorem c3613t_closed : every (GhostNGram.checkLocal c3613M c3613S 1) c3613t.values = true := by
  decide +kernel
noncomputable def c3613 : VerifiedNonhalting4 := ⟨c3613M,
  GhostNGram.check_neverHalts c3613M c3613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3613t_closed)⟩
noncomputable def c3614M : Machine 4 := unpackMachine4 3692957217
noncomputable def c3614tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cffd0fff433fd00ff7c3fd03ff400fdf03f40ff1000c000f1f00f430fd
noncomputable def c3614tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf3ff3c03cf3ffccf0cf3cf3c03f33cfccf0330cff83ffe3c3cc0ff3
noncomputable def c3614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c3614tl c3614tr
noncomputable def c3614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3614t⟩
theorem c3614tl_closed : every (GhostNGram.checkLocal c3614M c3614S 2) c3614tl.values = true := by
  decide +kernel
theorem c3614tr_closed : every (GhostNGram.checkLocal c3614M c3614S 2) c3614tr.values = true := by
  decide +kernel
theorem c3614t_closed : every (GhostNGram.checkLocal c3614M c3614S 2) c3614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c3614tl c3614tr (by decide +kernel) c3614tl_closed c3614tr_closed
noncomputable def c3614 : VerifiedNonhalting4 := ⟨c3614M,
  GhostNGram.check_neverHalts c3614M c3614S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3614t_closed)⟩
noncomputable def c3615M : Machine 4 := unpackMachine4 4973117217
noncomputable def c3615t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3c0fef0ccc0f33f700200c00f1c3c4c3e
noncomputable def c3615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3615t⟩
theorem c3615t_closed : every (GhostNGram.checkLocal c3615M c3615S 1) c3615t.values = true := by
  decide +kernel
noncomputable def c3615 : VerifiedNonhalting4 := ⟨c3615M,
  GhostNGram.check_neverHalts c3615M c3615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3615t_closed)⟩
noncomputable def c3616M : Machine 4 := unpackMachine4 4974717217
noncomputable def c3616tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f4ff1ffc40fdc3c43f100c0c3003c73f1
noncomputable def c3616tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfec0cb03e30f8ffdf3f43fdcff7ffd
noncomputable def c3616tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3616tll c3616tlr
noncomputable def c3616trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfccc33f0cc3f3cff8ffe33fbcfe0ffbffe
noncomputable def c3616trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cccfffccc0ff03fccf
noncomputable def c3616tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c3616trl c3616trr
noncomputable def c3616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c3616tl c3616tr
noncomputable def c3616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3616t⟩
theorem c3616tll_closed : every (GhostNGram.checkLocal c3616M c3616S 1) c3616tll.values = true := by
  decide +kernel
theorem c3616tlr_closed : every (GhostNGram.checkLocal c3616M c3616S 1) c3616tlr.values = true := by
  decide +kernel
theorem c3616tl_closed : every (GhostNGram.checkLocal c3616M c3616S 1) c3616tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3616tll c3616tlr (by decide +kernel) c3616tll_closed c3616tlr_closed
theorem c3616trl_closed : every (GhostNGram.checkLocal c3616M c3616S 1) c3616trl.values = true := by
  decide +kernel
theorem c3616trr_closed : every (GhostNGram.checkLocal c3616M c3616S 1) c3616trr.values = true := by
  decide +kernel
theorem c3616tr_closed : every (GhostNGram.checkLocal c3616M c3616S 1) c3616tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c3616trl c3616trr (by decide +kernel) c3616trl_closed c3616trr_closed
theorem c3616t_closed : every (GhostNGram.checkLocal c3616M c3616S 1) c3616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c3616tl c3616tr (by decide +kernel) c3616tl_closed c3616tr_closed
noncomputable def c3616 : VerifiedNonhalting4 := ⟨c3616M,
  GhostNGram.check_neverHalts c3616M c3616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3616t_closed)⟩
noncomputable def c3617M : Machine 4 := unpackMachine4 8812957217
noncomputable def c3617t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcc3cff0cff33f3ccffd30f80f100c033033f4f3e
noncomputable def c3617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3617t⟩
theorem c3617t_closed : every (GhostNGram.checkLocal c3617M c3617S 1) c3617t.values = true := by
  decide +kernel
noncomputable def c3617 : VerifiedNonhalting4 := ⟨c3617M,
  GhostNGram.check_neverHalts c3617M c3617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3617t_closed)⟩
noncomputable def c3618M : Machine 4 := unpackMachine4 11373917217
noncomputable def c3618t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcc3cff0cff33f3cc30230f8cfd00c00f13ff4f3e
noncomputable def c3618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3618t⟩
theorem c3618t_closed : every (GhostNGram.checkLocal c3618M c3618S 1) c3618t.values = true := by
  decide +kernel
noncomputable def c3618 : VerifiedNonhalting4 := ⟨c3618M,
  GhostNGram.check_neverHalts c3618M c3618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3618t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part178
