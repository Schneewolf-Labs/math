import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
noncomputable def c576M : Machine 4 := unpackMachine4 3970387217
noncomputable def c576tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332c0c8c32f0cb0c100c3001030703d
noncomputable def c576tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff00ccc3f30fcf23ccbf3233c8c03
noncomputable def c576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c576tl c576tr
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c576t⟩
theorem c576tl_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tl.values = true := by
  decide +kernel
theorem c576tr_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tr.values = true := by
  decide +kernel
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 1) c576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c576tl c576tr (by decide +kernel) c576tl_closed c576tr_closed
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 7810387337
noncomputable def c577t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f0cc8cf2330c0c100c000c303303d
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c577t⟩
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 1) c577t.values = true := by
  decide +kernel
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 7810387357
noncomputable def c578tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x320c0c800c1000f4c03d00004c001000c0000c0c033c001
noncomputable def c578tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c03ff0030c30c300f0c3c83003fc0c80332003c8f003
noncomputable def c578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c578tl c578tr
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c578t⟩
theorem c578tl_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tl.values = true := by
  decide +kernel
theorem c578tr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tr.values = true := by
  decide +kernel
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 2) c578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c578tl c578tr (by decide +kernel) c578tl_closed c578tr_closed
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 7810387397
noncomputable def c579t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33c8cc3003f03d00c0c0c0304332
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c579t⟩
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 1) c579t.values = true := by
  decide +kernel
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 7810387537
noncomputable def c580tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f43c1c0f733d3cf00fc00c03f030f00c1
noncomputable def c580tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33ccc30cc8cf23fc8fc3
noncomputable def c580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c580tl c580tr
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c580t⟩
theorem c580tl_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tl.values = true := by
  decide +kernel
theorem c580tr_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tr.values = true := by
  decide +kernel
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 1) c580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c580tl c580tr (by decide +kernel) c580tl_closed c580tr_closed
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 7810387557
noncomputable def c581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc3cccf330ccf20fcbc0f03f703dccf433c00c0c3c0304332
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c581t⟩
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 1) c581t.values = true := by
  decide +kernel
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 7810387597
noncomputable def c582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc3c0cf33c8cc3f03f03dccf4c3c00c03300304332
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c582t⟩
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 1) c582t.values = true := by
  decide +kernel
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 9109587217
noncomputable def c583t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03ff0f33c80ce330cc3dccf40c100c0330c0f4332
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c583t⟩
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 1) c583t.values = true := by
  decide +kernel
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 9141587217
noncomputable def c584tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff733d3cf70fd0f0703d00c03f00304c3d
noncomputable def c584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33ccc333c8ff203f8fc3
noncomputable def c584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c584tl c584tr
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c584t⟩
theorem c584tl_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tl.values = true := by
  decide +kernel
theorem c584tr_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tr.values = true := by
  decide +kernel
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 1) c584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c584tl c584tr (by decide +kernel) c584tl_closed c584tr_closed
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 14219987217
noncomputable def c585tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc8f32f0c803230c833233f70c1c0f700100c3c300307cfd
noncomputable def c585tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30fc3ff00ffce300ccc3cf3b0ce0f3800e33cbcf20338fce
noncomputable def c585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c585tl c585tr
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c585t⟩
theorem c585tl_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tl.values = true := by
  decide +kernel
theorem c585tr_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tr.values = true := by
  decide +kernel
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 1) c585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c585tl c585tr (by decide +kernel) c585tl_closed c585tr_closed
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 14248787217
noncomputable def c586t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fc3f3ffbcf20ffbffe0cc8cfdf3f40c100c3c30c0f4cf2
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c586t⟩
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 1) c586t.values = true := by
  decide +kernel
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 14251987217
noncomputable def c587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccbcfd30cbc32030703d00c3c30c004cfd
noncomputable def c587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffffef00ccc3f3f83fef3cbc3e33f8ffe
noncomputable def c587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c587tl c587tr
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c587t⟩
theorem c587tl_closed : every (GhostNGram.checkLocal c587M c587S 1) c587tl.values = true := by
  decide +kernel
theorem c587tr_closed : every (GhostNGram.checkLocal c587M c587S 1) c587tr.values = true := by
  decide +kernel
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 1) c587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c587tl c587tr (by decide +kernel) c587tl_closed c587tr_closed
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 16770387217
noncomputable def c588t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fc3f33cbcf2f00cc32f0c80c100c3001c0f4332
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c588t⟩
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 1) c588t.values = true := by
  decide +kernel
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 20610387237
noncomputable def c589t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fccc3f30ccf23ccbf32f3c8332c30703df330030c030ccc0307332
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c589t⟩
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 1) c589t.values = true := by
  decide +kernel
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 20610387297
noncomputable def c590tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff4332c3f43c1c0f43fd3f30ccc0f303f000c0cf03fc00c1
noncomputable def c590tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccfff3ff3ff03ff03ff0fccc30fc8ff23f0f0ff
noncomputable def c590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c590tl c590tr
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c590t⟩
theorem c590tl_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tl.values = true := by
  decide +kernel
theorem c590tr_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tr.values = true := by
  decide +kernel
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 1) c590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c590tl c590tr (by decide +kernel) c590tl_closed c590tr_closed
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 20610387337
noncomputable def c591t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ffcfc33233c8cc3030703d00c030c333333d
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c591t⟩
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 1) c591t.values = true := by
  decide +kernel
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 20610387397
noncomputable def c592tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff703dccf70fd3f300c100c00f033303c1
noncomputable def c592tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0cfff3ff3fcfc333c8ff2330fc3f
noncomputable def c592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c592tl c592tr
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c592t⟩
theorem c592tl_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tl.values = true := by
  decide +kernel
theorem c592tr_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tr.values = true := by
  decide +kernel
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 1) c592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c592tl c592tr (by decide +kernel) c592tl_closed c592tr_closed
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 20610387537
noncomputable def c593tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03043c1c0f43fc00c03f033f0ffc
noncomputable def c593tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fccc30cc8cf23fc8fc3
noncomputable def c593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c593tl c593tr
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c593t⟩
theorem c593tl_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tl.values = true := by
  decide +kernel
theorem c593tr_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tr.values = true := by
  decide +kernel
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 1) c593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c593tl c593tr (by decide +kernel) c593tl_closed c593tr_closed
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 20610387557
noncomputable def c594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff703dc3f43fd3ff00c100c0cfc0ff03c1
noncomputable def c594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff330cfc333c83f23fcbc3f
noncomputable def c594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c594tl c594tr
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c594t⟩
theorem c594tl_closed : every (GhostNGram.checkLocal c594M c594S 1) c594tl.values = true := by
  decide +kernel
theorem c594tr_closed : every (GhostNGram.checkLocal c594M c594S 1) c594tr.values = true := by
  decide +kernel
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 1) c594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c594tl c594tr (by decide +kernel) c594tl_closed c594tr_closed
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 20610387597
noncomputable def c595tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd0f0703dc3f4ffc00c03f033f00c1
noncomputable def c595tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff0ffcfc333c8ff2330fc3f
noncomputable def c595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c595tl c595tr
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c595t⟩
theorem c595tl_closed : every (GhostNGram.checkLocal c595M c595S 1) c595tl.values = true := by
  decide +kernel
theorem c595tr_closed : every (GhostNGram.checkLocal c595M c595S 1) c595tr.values = true := by
  decide +kernel
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 1) c595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c595tl c595tr (by decide +kernel) c595tl_closed c595tr_closed
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 21909587217
noncomputable def c596tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdc3f4cfdcff703d00c0330030733d
noncomputable def c596tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3fccc333c8ff20f38fc3
noncomputable def c596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c596tl c596tr
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c596t⟩
theorem c596tl_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tl.values = true := by
  decide +kernel
theorem c596tr_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tr.values = true := by
  decide +kernel
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 1) c596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c596tl c596tr (by decide +kernel) c596tl_closed c596tr_closed
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 21941587217
noncomputable def c597tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdc3f4cfdcff43c100c03f0030703d
noncomputable def c597tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fccc333c8ff20ff8fc3
noncomputable def c597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c597tl c597tr
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c597t⟩
theorem c597tl_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tl.values = true := by
  decide +kernel
theorem c597tr_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tr.values = true := by
  decide +kernel
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 1) c597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c597tl c597tr (by decide +kernel) c597tl_closed c597tr_closed
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 197443217
noncomputable def c598t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30ff32c038cc30ccb33200c00c1c304f32
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c598t⟩
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 1) c598t.values = true := by
  decide +kernel
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 200643217
noncomputable def c599t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc3c038f32fcc8c030cc8032c0c80c100c0001c307332
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c599t⟩
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 1) c599t.values = true := by
  decide +kernel
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 203843217
noncomputable def c600t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30f00e3ccbf32300f0320ccb0c100c00c100cb332
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c600t⟩
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 1) c600t.values = true := by
  decide +kernel
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 207043217
noncomputable def c601t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc3000ff32c038c03cccb0320ccb0c100c00c100c8f32
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c601t⟩
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 1) c601t.values = true := by
  decide +kernel
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 213451237
noncomputable def c602t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c332c0380c100c0c3000300cd
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c602t⟩
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 1) c602t.values = true := by
  decide +kernel
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 213451257
noncomputable def c603tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd33340c1c3040cd003300c00c0c30f0c0001
noncomputable def c603tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30f00e300ccc3ccc8f3200cb0320ccbf32
noncomputable def c603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c603tl c603tr
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c603t⟩
theorem c603tl_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tl.values = true := by
  decide +kernel
theorem c603tr_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tr.values = true := by
  decide +kernel
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 1) c603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c603tl c603tr (by decide +kernel) c603tl_closed c603tr_closed
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 213451277
noncomputable def c604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33370c103370cd003300c00c0c30f0c00c1
noncomputable def c604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30f00e300ccc3ccc8f3200cb0320ccbf32
noncomputable def c604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c604tl c604tr
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c604t⟩
theorem c604tl_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tl.values = true := by
  decide +kernel
theorem c604tr_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tr.values = true := by
  decide +kernel
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 1) c604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c604tl c604tr (by decide +kernel) c604tl_closed c604tr_closed
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 213451297
noncomputable def c605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf3370c103370cd003300c00c0c30f0c00c1
noncomputable def c605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30c003300ccc33ccbf32c0c8332cccb00e
noncomputable def c605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c605tl c605tr
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c605t⟩
theorem c605tl_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tl.values = true := by
  decide +kernel
theorem c605tr_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tr.values = true := by
  decide +kernel
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 1) c605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c605tl c605tr (by decide +kernel) c605tl_closed c605tr_closed
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 213451337
noncomputable def c606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c332c0380c100c0c3000300cd
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c606t⟩
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 1) c606t.values = true := by
  decide +kernel
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 213451357
noncomputable def c607tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0cd000c800cdf000400c130337000c000073030000c0303000030c001
noncomputable def c607tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc00c30c30c00f30033c00ff03200ccb3032f00c830323c0c8c00e
noncomputable def c607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c607tl c607tr
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c607t⟩
theorem c607tl_closed : every (GhostNGram.checkLocal c607M c607S 2) c607tl.values = true := by
  decide +kernel
theorem c607tr_closed : every (GhostNGram.checkLocal c607M c607S 2) c607tr.values = true := by
  decide +kernel
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 2) c607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c607tl c607tr (by decide +kernel) c607tl_closed c607tr_closed
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 213451377
noncomputable def c608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33403203370cd333700c0307c3000c0c3000330c1
noncomputable def c608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30f00e300fc03ccc8f3230cbc320ccbf32
noncomputable def c608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c608tl c608tr
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c608t⟩
theorem c608tl_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tl.values = true := by
  decide +kernel
theorem c608tr_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tr.values = true := by
  decide +kernel
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 1) c608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c608tl c608tr (by decide +kernel) c608tl_closed c608tr_closed
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 213451397
noncomputable def c609tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33403203370cd333700c0307c3000c0c3000330c1
noncomputable def c609tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30f003300fc03fccb00e0ccb3323cc8003
noncomputable def c609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c609tl c609tr
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c609t⟩
theorem c609tl_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tl.values = true := by
  decide +kernel
theorem c609tr_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tr.values = true := by
  decide +kernel
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 1) c609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c609tl c609tr (by decide +kernel) c609tl_closed c609tr_closed
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 213451437
noncomputable def c610t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c332c0380c100c0c3000f00cd
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c610t⟩
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 1) c610t.values = true := by
  decide +kernel
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 213451457
noncomputable def c611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330c332003b00e30040c100c0c3000f00cd
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c611t⟩
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 1) c611t.values = true := by
  decide +kernel
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 213451477
noncomputable def c612tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf3370c103370cd00f303c00c0c30f0c00c1
noncomputable def c612tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30cc03f00ccc33ccbf3230c8332cccb00e
noncomputable def c612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c612tl c612tr
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c612t⟩
theorem c612tl_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tl.values = true := by
  decide +kernel
theorem c612tr_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tr.values = true := by
  decide +kernel
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 1) c612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c612tl c612tr (by decide +kernel) c612tl_closed c612tr_closed
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 213451497
noncomputable def c613tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33370c103370cd00f303c00c0c30f0c00c1
noncomputable def c613tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3c038c03330cf32c0c8332cccbf32
noncomputable def c613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c613tl c613tr
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c613t⟩
theorem c613tl_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tl.values = true := by
  decide +kernel
theorem c613tr_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tr.values = true := by
  decide +kernel
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 1) c613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c613tl c613tr (by decide +kernel) c613tl_closed c613tr_closed
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 213451537
noncomputable def c614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0f3ce330f30e0ccb00ec3383c10cf00c103c003030c0f3000f00cd
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c614t⟩
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 1) c614t.values = true := by
  decide +kernel
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 213451557
noncomputable def c615t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c332c0380c100c0c3000f00cd
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c615t⟩
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 1) c615t.values = true := by
  decide +kernel
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 213451597
noncomputable def c616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330c00ec0380c303040cd00c0c3000f0332
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c616t⟩
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 1) c616t.values = true := by
  decide +kernel
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 213459217
noncomputable def c617tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd333400dc0340cd00040c100c0c30f0c30c1
noncomputable def c617tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30f00e300ccc3ccc8f3200cb0320ccbf32
noncomputable def c617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c617tl c617tr
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c617t⟩
theorem c617tl_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tl.values = true := by
  decide +kernel
theorem c617tr_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tr.values = true := by
  decide +kernel
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 1) c617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c617tl c617tr (by decide +kernel) c617tl_closed c617tr_closed
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 213467217
noncomputable def c618t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c00ec0380cd00c0c300304332
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c618t⟩
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 1) c618t.values = true := by
  decide +kernel
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 1493475217
noncomputable def c619t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f00e330c0cd00c0c300304332
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c619t⟩
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 1) c619t.values = true := by
  decide +kernel
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 2773475217
noncomputable def c620tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd00c80cdc334ccd00040c100c0c30f0c30c1
noncomputable def c620tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03ccc3f30c00ffccb00e0ccb3323cc8c03
noncomputable def c620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c620tl c620tr
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c620t⟩
theorem c620tl_closed : every (GhostNGram.checkLocal c620M c620S 1) c620tl.values = true := by
  decide +kernel
theorem c620tr_closed : every (GhostNGram.checkLocal c620M c620S 1) c620tr.values = true := by
  decide +kernel
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 1) c620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c620tl c620tr (by decide +kernel) c620tl_closed c620tr_closed
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 4053475217
noncomputable def c621tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb0cd3337ccd03070c100c0c30f0c00cd
noncomputable def c621tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03ccc3f30c00ffccb00e0ccb3323cc8c03
noncomputable def c621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c621tl c621tr
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c621t⟩
theorem c621tl_closed : every (GhostNGram.checkLocal c621M c621S 1) c621tl.values = true := by
  decide +kernel
theorem c621tr_closed : every (GhostNGram.checkLocal c621M c621S 1) c621tr.values = true := by
  decide +kernel
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 1) c621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c621tl c621tr (by decide +kernel) c621tl_closed c621tr_closed
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 5333475217
noncomputable def c622tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cb0cd3337ccd03070c100c0c30f0c00cd
noncomputable def c622tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03ccc3f30c00fc038003ccc8f32fcc8c03
noncomputable def c622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c622tl c622tr
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c622t⟩
theorem c622tl_closed : every (GhostNGram.checkLocal c622M c622S 1) c622tl.values = true := by
  decide +kernel
theorem c622tr_closed : every (GhostNGram.checkLocal c622M c622S 1) c622tr.values = true := by
  decide +kernel
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 1) c622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c622tl c622tr (by decide +kernel) c622tl_closed c622tr_closed
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 7893475217
noncomputable def c623t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f00e330c0cd00c0c300304332
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c623t⟩
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 1) c623t.values = true := by
  decide +kernel
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 9173475217
noncomputable def c624tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc032f00cbc0cd00334c0cd000c8c001f00073030000c030300000400c1
noncomputable def c624tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f000f3c00ff0030c30cc00e0c00ff032cc0c8f03200ccb3003
noncomputable def c624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c624tl c624tr
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c624t⟩
theorem c624tl_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tl.values = true := by
  decide +kernel
theorem c624tr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tr.values = true := by
  decide +kernel
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 2) c624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c624tl c624tr (by decide +kernel) c624tl_closed c624tr_closed
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 10453475217
noncomputable def c625tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8c323337ccd00cb0c10337c3000c0c3003070cd
noncomputable def c625tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03fc03330fcc3fccb00e0ccb3323cc8c03
noncomputable def c625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c625tl c625tr
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c625t⟩
theorem c625tl_closed : every (GhostNGram.checkLocal c625M c625S 1) c625tl.values = true := by
  decide +kernel
theorem c625tr_closed : every (GhostNGram.checkLocal c625M c625S 1) c625tr.values = true := by
  decide +kernel
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 1) c625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c625tl c625tr (by decide +kernel) c625tl_closed c625tr_closed
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 11733475217
noncomputable def c626tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c83323337ccd00cb0c10337c3000c0c3003070cd
noncomputable def c626tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03fc03330fcc3000f0033ccbf32c038c03
noncomputable def c626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c626tl c626tr
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c626t⟩
theorem c626tl_closed : every (GhostNGram.checkLocal c626M c626S 1) c626tl.values = true := by
  decide +kernel
theorem c626tr_closed : every (GhostNGram.checkLocal c626M c626S 1) c626tr.values = true := by
  decide +kernel
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 1) c626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c626tl c626tr (by decide +kernel) c626tl_closed c626tr_closed
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 14293475217
noncomputable def c627t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff00e330c0cd00c0c300304332
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c627t⟩
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 1) c627t.values = true := by
  decide +kernel
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 15573475217
noncomputable def c628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00ec038cc303040cd00c0c303004332
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c628t⟩
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 1) c628t.values = true := by
  decide +kernel
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 16853475217
noncomputable def c629tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303230cb0cd3337ccd03070c100c0c30f0c00cd
noncomputable def c629tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fccc3f30c03fc038c03ccc8f32fccbc03
noncomputable def c629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c629tl c629tr
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c629t⟩
theorem c629tl_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tl.values = true := by
  decide +kernel
theorem c629tr_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tr.values = true := by
  decide +kernel
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 1) c629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c629tl c629tr (by decide +kernel) c629tl_closed c629tr_closed
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 18133475217
noncomputable def c630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb0cd3337ccd03070c100c0c30f0c00cd
noncomputable def c630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f330fcc300ff00eccc8f32fcc8c03
noncomputable def c630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c630tl c630tr
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c630t⟩
theorem c630tl_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tl.values = true := by
  decide +kernel
theorem c630tr_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tr.values = true := by
  decide +kernel
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 1) c630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c630tl c630tr (by decide +kernel) c630tl_closed c630tr_closed
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 20693475217
noncomputable def c631t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcfc300ff3cecc3b0ce330c3320f040cd03c003030c0f30030700e
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c631t⟩
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 1) c631t.values = true := by
  decide +kernel
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 21973475217
noncomputable def c632t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff00e330c0cd00c0c300304332
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c632t⟩
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 1) c632t.values = true := by
  decide +kernel
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 23253475217
noncomputable def c633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f30fc33f330f30e033803f03c80cd0cc833000c0c30030700e
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c633t⟩
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 1) c633t.values = true := by
  decide +kernel
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 24533475217
noncomputable def c634t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff00e030ccc3033433200c0c30030400e
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c634t⟩
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 1) c634t.values = true := by
  decide +kernel
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 213491217
noncomputable def c635t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc30ccb00ecc380c100c0c300cc00cd
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c635t⟩
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 1) c635t.values = true := by
  decide +kernel
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 1493499217
noncomputable def c636tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1895e074ec78015c2900008bc08040004af02010000045e0758f502b8ac863d58ae2b200038008bb0000000006018f50000aa0000f5c4aec00000003201
noncomputable def c636tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b1e002157cec7d71255f000e000d84c003a2f0613000f2bc184c07662b893e01d8045df08076000040e00000190e080005e0438201d80ae24f807662577c2
noncomputable def c636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1015716863017) c636tl c636tr
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xc5700ae312b8117ae2a0056b894af045e000200018000), (unpackWindows 4 3 5 0x3b1e03b00038000), c636t⟩
theorem c636tl_closed : every (GhostNGram.checkLocal c636M c636S 2) c636tl.values = true := by
  decide +kernel
theorem c636tr_closed : every (GhostNGram.checkLocal c636M c636S 2) c636tr.values = true := by
  decide +kernel
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 2) c636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1015716863017) c636tl c636tr (by decide +kernel) c636tl_closed c636tr_closed
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 2773499217
noncomputable def c637tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x190e09074000038271d00000e0a39700003820000abc8804000015791d00000000600003800abb80000000c805d160000a29
noncomputable def c637tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xee8800a65f000e000dc4c003aaf271374720001d4ce83800040301dc0001438ee88014cb201dc055e32b2e38000403
noncomputable def c637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98845570) c637tl c637tr
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x15755e400280018000), (unpackWindows 10 3 5 0x1d1c9dd18e5c03b9c7420e8cb8e741c0038000), c637t⟩
theorem c637tl_closed : every (GhostNGram.checkLocal c637M c637S 2) c637tl.values = true := by
  decide +kernel
theorem c637tr_closed : every (GhostNGram.checkLocal c637M c637S 2) c637tr.values = true := by
  decide +kernel
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 2) c637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98845570) c637tl c637tr (by decide +kernel) c637tl_closed c637tr_closed
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 4053499217
noncomputable def c638tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc3200cc8c03200334c0cd030c83301ccc073030000c0303000c0400c1
noncomputable def c638tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc03f3c0fccc0c30c3cc30f3003cf00c0c0e303c8c00e330383303
noncomputable def c638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c638tl c638tr
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0xcc3300), c638t⟩
theorem c638tl_closed : every (GhostNGram.checkLocal c638M c638S 2) c638tl.values = true := by
  decide +kernel
theorem c638tr_closed : every (GhostNGram.checkLocal c638M c638S 2) c638tr.values = true := by
  decide +kernel
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 2) c638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c638tl c638tr (by decide +kernel) c638tl_closed c638tr_closed
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 5333499217
noncomputable def c639tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x6438241d00000e0a87400003828b280000e080002af220100000000600003800abb80000000c804000015791d
noncomputable def c639tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3ba2002997c003aaf2713745800028ad943800040301dc000143807701578ca3a0e000100c0038003713
noncomputable def c639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98845570) c639tl c639tr
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x15755e400280018000), (unpackWindows 10 3 5 0x22ca1dd101dce8b287420e8650e741c0038000), c639t⟩
theorem c639tl_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tl.values = true := by
  decide +kernel
theorem c639tr_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tr.values = true := by
  decide +kernel
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 2) c639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98845570) c639tl c639tr (by decide +kernel) c639tl_closed c639tr_closed
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 9173499217
noncomputable def c640t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3300f0cc0c30c3000380332303c8c00e0033400c1300343001000c0303000c040c32
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c640t⟩
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 2) c640t.values = true := by
  decide +kernel
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 10453499217
noncomputable def c641t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc30f300f303c8c00e0cc0c00cd030c80301000c03030003040332
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c641t⟩
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 2) c641t.values = true := by
  decide +kernel
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 11733499217
noncomputable def c642tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc8c332030c8c0cd300c8cc32003043301ccc073030000c0303000c0400cd
noncomputable def c642tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3300fcf03f30c3ccc0c30c33003f3003cf00ccc0e300380c0e0c00c3303
noncomputable def c642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c642tl c642tr
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0xcc3300), c642t⟩
theorem c642tl_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tl.values = true := by
  decide +kernel
theorem c642tr_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tr.values = true := by
  decide +kernel
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 2) c642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c642tl c642tr (by decide +kernel) c642tl_closed c642tr_closed
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 14293499217
noncomputable def c643tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3b1f89574b4003d750c310001245e07400022f02010000045e074ec78015d2d0000000c8040038008bb0000f8922ec18f58000aa000000000600000431218063d70c4aa800006243201
noncomputable def c643tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3b1e002177cec7e2485df000f890d84c07649177c2000e000d84c003a2f06130001a862478076000040e01d90c49038000486438201d92aea0f4000006438200017810e0807601177c2
noncomputable def c643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31678244925) c643tl c643tr
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x12ae815d6a18922e045f12a801586255d4117862480011890c0018000), (unpackWindows 4 3 5 0x3b1e03b00038000), c643t⟩
theorem c643tl_closed : every (GhostNGram.checkLocal c643M c643S 2) c643tl.values = true := by
  decide +kernel
theorem c643tr_closed : every (GhostNGram.checkLocal c643M c643S 2) c643tr.values = true := by
  decide +kernel
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 2) c643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31678244925) c643tl c643tr (by decide +kernel) c643tl_closed c643tr_closed
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 16853499217
noncomputable def c644tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5e4438241d00000e09b54000038200000190e080002af220100000000600003800abb80000000c804000015791d
noncomputable def c644tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3ba20029b7c0038003713000eabc9c4ea838000403745a0002aa807701578ca3a0e000100e2da8000403
noncomputable def c644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31943820558) c644tl c644tr
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x15755e400280018000), (unpackWindows 10 3 5 0x22da9dd101dce8b5b5420e8aa0e741c0038000), c644t⟩
theorem c644tl_closed : every (GhostNGram.checkLocal c644M c644S 2) c644tl.values = true := by
  decide +kernel
theorem c644tr_closed : every (GhostNGram.checkLocal c644M c644S 2) c644tr.values = true := by
  decide +kernel
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 2) c644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31943820558) c644tl c644tr (by decide +kernel) c644tl_closed c644tr_closed
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 18133499217
noncomputable def c645tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x6438241d00000e0a87400003828b680000e080002af220100000000600003800abb80000000c804000015791d
noncomputable def c645tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3ba20029b7c003aaf2713745a00028adb43800040301dc000143807701578ca3a0e000100c0038003713
noncomputable def c645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98845570) c645tl c645tr
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x15755e400280018000), (unpackWindows 10 3 5 0x22da1dd101dce8b687420e86d0e741c0038000), c645t⟩
theorem c645tl_closed : every (GhostNGram.checkLocal c645M c645S 2) c645tl.values = true := by
  decide +kernel
theorem c645tr_closed : every (GhostNGram.checkLocal c645M c645S 2) c645tr.values = true := by
  decide +kernel
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 2) c645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98845570) c645tl c645tr (by decide +kernel) c645tl_closed c645tr_closed
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 21973499217
noncomputable def c646tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c800cd303343301000c0303000c0400c1
noncomputable def c646tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0fc30c3cc0fccc0e303c8c00e030383303
noncomputable def c646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c646tl c646tr
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c646t⟩
theorem c646tl_closed : every (GhostNGram.checkLocal c646M c646S 2) c646tl.values = true := by
  decide +kernel
theorem c646tr_closed : every (GhostNGram.checkLocal c646M c646S 2) c646tr.values = true := by
  decide +kernel
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 2) c646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c646tl c646tr (by decide +kernel) c646tl_closed c646tr_closed
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 23253499217
noncomputable def c647tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x332303c800cd033340c320ccc00301000c030300f0c000c1
noncomputable def c647tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c3fcccfc30c30f30f303f30338ccce30038cc0e30c383303
noncomputable def c647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c647tl c647tr
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c647t⟩
theorem c647tl_closed : every (GhostNGram.checkLocal c647M c647S 2) c647tl.values = true := by
  decide +kernel
theorem c647tr_closed : every (GhostNGram.checkLocal c647M c647S 2) c647tr.values = true := by
  decide +kernel
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 2) c647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c647tl c647tr (by decide +kernel) c647tl_closed c647tr_closed
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 24533499217
noncomputable def c648tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccf2300380332033340c32303c80301003043c30000c030300ccc000cd
noncomputable def c648tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303fcccffcc0ff3c3fcccfc30c30f30cccce30c38c0ce0cc0c33c3
noncomputable def c648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52238) c648tl c648tr
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c648t⟩
theorem c648tl_closed : every (GhostNGram.checkLocal c648M c648S 2) c648tl.values = true := by
  decide +kernel
theorem c648tr_closed : every (GhostNGram.checkLocal c648M c648S 2) c648tr.values = true := by
  decide +kernel
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 2) c648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52238) c648tl c648tr (by decide +kernel) c648tl_closed c648tr_closed
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 213507217
noncomputable def c649t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcc30ccb00e030403030c00cd
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c649t⟩
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 1) c649t.values = true := by
  decide +kernel
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 1493515217
noncomputable def c650tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc03c3030cc00c30000c0c0300c0c0cc30
noncomputable def c650tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff043cc10cf0400c1333c0c3f033fc030c1
noncomputable def c650tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49392) c650tll c650tlr
noncomputable def c650tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3c3c0f0cc3c3cc300c0c30c30c03c0f0e00c38c30e300380332003c80cf233038cf0e
noncomputable def c650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c650tl c650tr
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c650t⟩
theorem c650tll_closed : every (GhostNGram.checkLocal c650M c650S 2) c650tll.values = true := by
  decide +kernel
theorem c650tlr_closed : every (GhostNGram.checkLocal c650M c650S 2) c650tlr.values = true := by
  decide +kernel
theorem c650tl_closed : every (GhostNGram.checkLocal c650M c650S 2) c650tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49392) c650tll c650tlr (by decide +kernel) c650tll_closed c650tlr_closed
theorem c650tr_closed : every (GhostNGram.checkLocal c650M c650S 2) c650tr.values = true := by
  decide +kernel
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 2) c650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c650tl c650tr (by decide +kernel) c650tl_closed c650tr_closed
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 2773515217
noncomputable def c651tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc8332ccc8c32f337032f0cb0cdc3040cdc00403030c3c300304ccd
noncomputable def c651tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3f30f3c3cc0f330fcc30c3cf030c0f303300c0f2c3cb00ef00ff03
noncomputable def c651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c651tl c651tr
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c651t⟩
theorem c651tl_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tl.values = true := by
  decide +kernel
theorem c651tr_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tr.values = true := by
  decide +kernel
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 1) c651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c651tl c651tr (by decide +kernel) c651tl_closed c651tr_closed
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 4053515217
noncomputable def c652tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccbf320ccbccdc0cb332c3370c10337c3000c0c300304ccd
noncomputable def c652tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f0c3fcc3303f30ffc0f3033c0cc03c3cb00e0c0ccc3
noncomputable def c652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c652tl c652tr
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c652t⟩
theorem c652tl_closed : every (GhostNGram.checkLocal c652M c652S 1) c652tl.values = true := by
  decide +kernel
theorem c652tr_closed : every (GhostNGram.checkLocal c652M c652S 1) c652tr.values = true := by
  decide +kernel
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 1) c652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c652tl c652tr (by decide +kernel) c652tl_closed c652tr_closed
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 5333515217
noncomputable def c653tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30cc800f200ccb0032300cb0332c033700c1003373030000c0303000304c0cd
noncomputable def c653tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03f300f0c30c3303ccc0f30c3c0c0f300300c0cc003303c8c00e0c00cc303
noncomputable def c653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c653tl c653tr
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c653t⟩
theorem c653tl_closed : every (GhostNGram.checkLocal c653M c653S 2) c653tl.values = true := by
  decide +kernel
theorem c653tr_closed : every (GhostNGram.checkLocal c653M c653S 2) c653tr.values = true := by
  decide +kernel
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 2) c653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c653tl c653tr (by decide +kernel) c653tl_closed c653tr_closed
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 9173515217
noncomputable def c654tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03200cc800cd30334003200304000d000c03030cc0c0c00d
noncomputable def c654tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300fcc03c3303ccc0c30c30c00f3003303c8c00e0000c0303
noncomputable def c654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c654tl c654tr
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c654t⟩
theorem c654tl_closed : every (GhostNGram.checkLocal c654M c654S 2) c654tl.values = true := by
  decide +kernel
theorem c654tr_closed : every (GhostNGram.checkLocal c654M c654S 2) c654tr.values = true := by
  decide +kernel
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 2) c654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c654tl c654tr (by decide +kernel) c654tl_closed c654tr_closed
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 10453515217
noncomputable def c655t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3303c00ec038303033433200c0c3003040f2
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c655t⟩
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 1) c655t.values = true := by
  decide +kernel
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 11733515217
noncomputable def c656tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03370cd33340c100c0c30f0c30c1
noncomputable def c656tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0380f2c3c8f32c0c8332cccbf32
noncomputable def c656tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c656tll c656tlr
noncomputable def c656trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3cc0cf03fc0fc03000f003300c303
noncomputable def c656trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f30f3c3fc0f003f00f303c30f
noncomputable def c656tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c656trl c656trr
noncomputable def c656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c656tl c656tr
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c656t⟩
theorem c656tll_closed : every (GhostNGram.checkLocal c656M c656S 1) c656tll.values = true := by
  decide +kernel
theorem c656tlr_closed : every (GhostNGram.checkLocal c656M c656S 1) c656tlr.values = true := by
  decide +kernel
theorem c656tl_closed : every (GhostNGram.checkLocal c656M c656S 1) c656tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c656tll c656tlr (by decide +kernel) c656tll_closed c656tlr_closed
theorem c656trl_closed : every (GhostNGram.checkLocal c656M c656S 1) c656trl.values = true := by
  decide +kernel
theorem c656trr_closed : every (GhostNGram.checkLocal c656M c656S 1) c656trr.values = true := by
  decide +kernel
theorem c656tr_closed : every (GhostNGram.checkLocal c656M c656S 1) c656tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c656trl c656trr (by decide +kernel) c656trl_closed c656trr_closed
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 1) c656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c656tl c656tr (by decide +kernel) c656tl_closed c656tr_closed
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 16853515217
noncomputable def c657tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340cdc3340c100c0c30f0c30c1
noncomputable def c657tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cbf3203cb332c0cbc320cc8f32
noncomputable def c657tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c657tll c657tlr
noncomputable def c657tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cffc3ff30cc3f0cfff03cc0cf03f00fcf2c038c030c0ccc3
noncomputable def c657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c657tl c657tr
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c657t⟩
theorem c657tll_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tll.values = true := by
  decide +kernel
theorem c657tlr_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tlr.values = true := by
  decide +kernel
theorem c657tl_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c657tll c657tlr (by decide +kernel) c657tll_closed c657tlr_closed
theorem c657tr_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tr.values = true := by
  decide +kernel
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 1) c657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c657tl c657tr (by decide +kernel) c657tl_closed c657tr_closed
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 18133515217
noncomputable def c658tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf23ccbf320ccbccdc0cb332c3370c10337c3000c0c300304ccd
noncomputable def c658tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f0cffcc330ff33ffc0f3033c0fc03c038c030c0ccc3
noncomputable def c658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c658tl c658tr
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c658t⟩
theorem c658tl_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tl.values = true := by
  decide +kernel
theorem c658tr_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tr.values = true := by
  decide +kernel
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 1) c658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c658tl c658tr (by decide +kernel) c658tl_closed c658tr_closed
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
noncomputable def c659M : Machine 4 := unpackMachine4 21973515217
noncomputable def c659t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ff00e0c0ccc3033433200c0c3003040f2
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c659t⟩
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 1) c659t.values = true := by
  decide +kernel
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 23253515217
noncomputable def c660t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f0c0f30e0338cc303c80cd0cc833000c0c30030700e
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c660t⟩
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 1) c660t.values = true := by
  decide +kernel
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 24533515217
noncomputable def c661t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfccc303383030f0f00e0cc80f2030403030c0330033730e
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c661t⟩
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 1) c661t.values = true := by
  decide +kernel
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 213531237
noncomputable def c662tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3073f03030f0cccc0f3000c303030c30f0
noncomputable def c662tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0f0cecf38cc3c03830e3f040fd0ccb30e
noncomputable def c662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c662tl c662tr
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c662t⟩
theorem c662tl_closed : every (GhostNGram.checkLocal c662M c662S 1) c662tl.values = true := by
  decide +kernel
theorem c662tr_closed : every (GhostNGram.checkLocal c662M c662S 1) c662tr.values = true := by
  decide +kernel
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 1) c662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c662tl c662tr (by decide +kernel) c662tl_closed c662tr_closed
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 213531257
noncomputable def c663tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdc3040fdc3f7c0cc007c3000c0c3030300c1
noncomputable def c663tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30f00e300fc03ccc8f3230cbc320ccbf32
noncomputable def c663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c663tl c663tr
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c663t⟩
theorem c663tl_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tl.values = true := by
  decide +kernel
theorem c663tr_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tr.values = true := by
  decide +kernel
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 1) c663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c663tl c663tr (by decide +kernel) c663tl_closed c663tr_closed
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 213531277
noncomputable def c664tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f70c103f70fd3033c0c00c0c30f0c00c1
noncomputable def c664tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3c038c03330cf32c0c8332cccbf32
noncomputable def c664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c664tl c664tr
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c664t⟩
theorem c664tl_closed : every (GhostNGram.checkLocal c664M c664S 1) c664tl.values = true := by
  decide +kernel
theorem c664tr_closed : every (GhostNGram.checkLocal c664M c664S 1) c664tr.values = true := by
  decide +kernel
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 1) c664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c664tl c664tr (by decide +kernel) c664tl_closed c664tr_closed
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 213531297
noncomputable def c665tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f70c103f70fd3033c0c00c0c30f0c00c1
noncomputable def c665tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30f003300ccc33ccbf32c0c8332cccb00e
noncomputable def c665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c665tl c665tr
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c665t⟩
theorem c665tl_closed : every (GhostNGram.checkLocal c665M c665S 1) c665tl.values = true := by
  decide +kernel
theorem c665tr_closed : every (GhostNGram.checkLocal c665M c665S 1) c665tr.values = true := by
  decide +kernel
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 1) c665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c665tl c665tr (by decide +kernel) c665tl_closed c665tr_closed
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 213531337
noncomputable def c666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc303f4332c038c0c00c0c3000300c1
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c666t⟩
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 1) c666t.values = true := by
  decide +kernel
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 213531357
noncomputable def c667t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc303f4332c0380c100c0c30303003d
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c667t⟩
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 1) c667t.values = true := by
  decide +kernel
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 213531377
noncomputable def c668t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc30cc800ec0380c100c0c3030300fd
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c668t⟩
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 1) c668t.values = true := by
  decide +kernel
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 213531437
noncomputable def c669t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc038cc333f7cfd0ccbc3c0307c3000c0c3030f00fd
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c669t⟩
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 1) c669t.values = true := by
  decide +kernel
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 213531457
noncomputable def c670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e330c00e03f4332c038c01f00403c00c0c3030f00c1
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c670t⟩
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 1) c670t.values = true := by
  decide +kernel
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 213531477
noncomputable def c671tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f70c103f70fd30f3c3c00c0c30f0c00c1
noncomputable def c671tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30cc03f00ccc33ccbf32f0c8332cccb00e
noncomputable def c671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c671tl c671tr
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c671t⟩
theorem c671tl_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tl.values = true := by
  decide +kernel
theorem c671tr_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tr.values = true := by
  decide +kernel
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 1) c671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c671tl c671tr (by decide +kernel) c671tl_closed c671tr_closed
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 213531497
noncomputable def c672tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f70c103f70fd30f3c3c00c0c30f0c00c1
noncomputable def c672tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30cc03f00ccc33ccbf32c0c8332cccb00e
noncomputable def c672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c672tl c672tr
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c672t⟩
theorem c672tl_closed : every (GhostNGram.checkLocal c672M c672S 1) c672tl.values = true := by
  decide +kernel
theorem c672tr_closed : every (GhostNGram.checkLocal c672M c672S 1) c672tr.values = true := by
  decide +kernel
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 1) c672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c672tl c672tr (by decide +kernel) c672tl_closed c672tr_closed
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 213531537
noncomputable def c673tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304f3c03f03f000c0c303cc0c3c
noncomputable def c673tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0f3ce330f30e03f4332c03b0ce
noncomputable def c673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c673tl c673tr
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c673t⟩
theorem c673tl_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tl.values = true := by
  decide +kernel
theorem c673tr_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tr.values = true := by
  decide +kernel
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 1) c673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c673tl c673tr (by decide +kernel) c673tl_closed c673tr_closed
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 213531557
noncomputable def c674t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c332c0380c100c0c3030f00fd
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c674t⟩
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 1) c674t.values = true := by
  decide +kernel
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 213531577
noncomputable def c675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x338cc30ccb00ecc38f3c030433000c0c3030f00fd
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c675t⟩
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 1) c675t.values = true := by
  decide +kernel
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 213539237
noncomputable def c676t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e330c0fd0ccb00ef0040c100c0c300030c3d
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c676t⟩
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 1) c676t.values = true := by
  decide +kernel
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 213539257
noncomputable def c677tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3f7c3d03f70c1f0040c130f40013033c0c003003030c3c30c033001
noncomputable def c677tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30fc03330fc0ec038c0e300cf320ccb33230cbcfd00cb032f0cbf32
noncomputable def c677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c677tl c677tr
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c677t⟩
theorem c677tl_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tl.values = true := by
  decide +kernel
theorem c677tr_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tr.values = true := by
  decide +kernel
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 1) c677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c677tl c677tr (by decide +kernel) c677tl_closed c677tr_closed
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 213539277
noncomputable def c678tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f70fd30f40c1c307c3df03300c3033c3000c0c300033c01
noncomputable def c678tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30fc0ec038c0e300f3323ccb032f3f40320ccbf32
noncomputable def c678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c678tl c678tr
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c678t⟩
theorem c678tl_closed : every (GhostNGram.checkLocal c678M c678S 1) c678tl.values = true := by
  decide +kernel
theorem c678tr_closed : every (GhostNGram.checkLocal c678M c678S 1) c678tr.values = true := by
  decide +kernel
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 1) c678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c678tl c678tr (by decide +kernel) c678tl_closed c678tr_closed
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 213539297
noncomputable def c679tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfd03f70fd30f40c1c307c3df03300c3033c3000c0c300033c01
noncomputable def c679tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc3c00fc0e000cc03c038f32fcc833200cb032ccc8c0e
noncomputable def c679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c679tl c679tr
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c679t⟩
theorem c679tl_closed : every (GhostNGram.checkLocal c679M c679S 1) c679tl.values = true := by
  decide +kernel
theorem c679tr_closed : every (GhostNGram.checkLocal c679M c679S 1) c679tr.values = true := by
  decide +kernel
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 1) c679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c679tl c679tr (by decide +kernel) c679tl_closed c679tr_closed
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 213539337
noncomputable def c680t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e330c0fd0ccb00ef0040c100c0c300030c3d
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c680t⟩
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 1) c680t.values = true := by
  decide +kernel
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 213539357
noncomputable def c681tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f7303dcc004f00100304c00c000073030000c03030000303001
noncomputable def c681tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330030c30c300ecc038300300cc8000e303f40032300c8c00e
noncomputable def c681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c681tl c681tr
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c681t⟩
theorem c681tl_closed : every (GhostNGram.checkLocal c681M c681S 2) c681tl.values = true := by
  decide +kernel
theorem c681tr_closed : every (GhostNGram.checkLocal c681M c681S 2) c681tr.values = true := by
  decide +kernel
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 2) c681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c681tl c681tr (by decide +kernel) c681tl_closed c681tr_closed
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 213539377
noncomputable def c682tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf03f40032003f4303dcc0f4c0fd3c004c00cf00333030000c030300003000c1
noncomputable def c682tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc00c30c3cc00f300e0c00cf0033003bf03200ccb3032f00c830323c0c8300e
noncomputable def c682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c682tl c682tr
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c682t⟩
theorem c682tl_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tl.values = true := by
  decide +kernel
theorem c682tr_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tr.values = true := by
  decide +kernel
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 2) c682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c682tl c682tr (by decide +kernel) c682tl_closed c682tr_closed
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 213539397
noncomputable def c683tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f400c10c0f7303d00030c00c000c03030cc0c0f001
noncomputable def c683tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc30c00030c00f300330038300e000c8c03200ccb300e
noncomputable def c683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c683tl c683tr
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c683t⟩
theorem c683tl_closed : every (GhostNGram.checkLocal c683M c683S 2) c683tl.values = true := by
  decide +kernel
theorem c683tr_closed : every (GhostNGram.checkLocal c683M c683S 2) c683tr.values = true := by
  decide +kernel
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 2) c683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c683tl c683tr (by decide +kernel) c683tl_closed c683tr_closed
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 213539437
noncomputable def c684t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e330c0fd0ccb00ef0040c100c0c3000f0c3d
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c684t⟩
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 1) c684t.values = true := by
  decide +kernel
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 213539457
noncomputable def c685t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e330c00e03f4332c03bc01030403c00c0c303004c3d
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c685t⟩
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 1) c685t.values = true := by
  decide +kernel
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 213539477
noncomputable def c686tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfd03f70fd30f40c1c307c3df0f303c30f3c3000c0c3000f3c01
noncomputable def c686tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc3300cc0ef03bc03fccb3323ccbc32c0c8c320ccb00e
noncomputable def c686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c686tl c686tr
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c686t⟩
theorem c686tl_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tl.values = true := by
  decide +kernel
theorem c686tr_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tr.values = true := by
  decide +kernel
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 1) c686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c686tl c686tr (by decide +kernel) c686tl_closed c686tr_closed
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 213539497
noncomputable def c687tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f70fd30f40c1c307c3df0f303c30f3c3000c0c3000f3c01
noncomputable def c687tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30cc03303bc0ef00cf32fcc8332f3f7032cccb00e
noncomputable def c687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c687tl c687tr
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c687t⟩
theorem c687tl_closed : every (GhostNGram.checkLocal c687M c687S 1) c687tl.values = true := by
  decide +kernel
theorem c687tr_closed : every (GhostNGram.checkLocal c687M c687S 1) c687tr.values = true := by
  decide +kernel
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 1) c687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c687tl c687tr (by decide +kernel) c687tl_closed c687tr_closed
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 213539537
noncomputable def c688tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1ff07f010307cc103c003c00c0c303cc3c01
noncomputable def c688tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc33f0cf0ec33b3cec038c0e3cf40fd0ccb30e
noncomputable def c688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c688tl c688tr
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c688t⟩
theorem c688tl_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tl.values = true := by
  decide +kernel
theorem c688tr_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tr.values = true := by
  decide +kernel
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 1) c688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c688tl c688tr (by decide +kernel) c688tl_closed c688tr_closed
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 213539557
noncomputable def c689t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e330c0fd0ccb00ef0040c100c0c3000f0c3d
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c689t⟩
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 1) c689t.values = true := by
  decide +kernel
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 213539597
noncomputable def c690t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3330f00e0cc800e30380c130f403c00c0c30f0040fd
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c690t⟩
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 1) c690t.values = true := by
  decide +kernel
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 213547237
noncomputable def c691t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc30ccb00e30380c100c0c3000300fd
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c691t⟩
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 1) c691t.values = true := by
  decide +kernel
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
noncomputable def c692M : Machine 4 := unpackMachine4 213547257
noncomputable def c692tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfdc3f4cfdc30700103040fdf03300c3033c3000c0c300030001
noncomputable def c692tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc3300cc0ef03bc03fccb3323ccbc32c0c8c320ccb00e
noncomputable def c692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c692tl c692tr
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c692t⟩
theorem c692tl_closed : every (GhostNGram.checkLocal c692M c692S 1) c692tl.values = true := by
  decide +kernel
theorem c692tr_closed : every (GhostNGram.checkLocal c692M c692S 1) c692tr.values = true := by
  decide +kernel
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 1) c692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c692tl c692tr (by decide +kernel) c692tl_closed c692tr_closed
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 213547277
noncomputable def c693tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4cfd03070c103f700c3033c3000c0c300033c0c
noncomputable def c693tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc3303bc0e300cf32fcc833200cb032cccb00e
noncomputable def c693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c693tl c693tr
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c693t⟩
theorem c693tl_closed : every (GhostNGram.checkLocal c693M c693S 1) c693tl.values = true := by
  decide +kernel
theorem c693tr_closed : every (GhostNGram.checkLocal c693M c693S 1) c693tr.values = true := by
  decide +kernel
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 1) c693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c693tl c693tr (by decide +kernel) c693tl_closed c693tr_closed
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 213547297
noncomputable def c694tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f40fd03070c1c3f700c3033c3000c0c300033c0c
noncomputable def c694tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30f003f038003300ff32c03b332c0c83323cc8c0e
noncomputable def c694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c694tl c694tr
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c694t⟩
theorem c694tl_closed : every (GhostNGram.checkLocal c694M c694S 1) c694tl.values = true := by
  decide +kernel
theorem c694tr_closed : every (GhostNGram.checkLocal c694M c694S 1) c694tr.values = true := by
  decide +kernel
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 1) c694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c694tl c694tr (by decide +kernel) c694tl_closed c694tr_closed
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 213547337
noncomputable def c695t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc30ccb00e30380c100c0c3000300fd
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c695t⟩
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 1) c695t.values = true := by
  decide +kernel
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 213547357
noncomputable def c696tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f43001cc00400c100030c00c000c03030cc0c00001
noncomputable def c696tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc30f300e0c00f300300038c00e000c8c03200cc8300e
noncomputable def c696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c696tl c696tr
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c696t⟩
theorem c696tl_closed : every (GhostNGram.checkLocal c696M c696S 2) c696tl.values = true := by
  decide +kernel
theorem c696tr_closed : every (GhostNGram.checkLocal c696M c696S 2) c696tr.values = true := by
  decide +kernel
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 2) c696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c696tl c696tr (by decide +kernel) c696tl_closed c696tr_closed
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 213547377
noncomputable def c697tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc032f00cbc0fd003f4c0fd000c8c00cf00333030000c030300003000c1
noncomputable def c697tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc00c30c30c00f30033c00cc00e0c03bf032cc0c8f03200ccb300e
noncomputable def c697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c697tl c697tr
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c697t⟩
theorem c697tl_closed : every (GhostNGram.checkLocal c697M c697S 2) c697tl.values = true := by
  decide +kernel
theorem c697tr_closed : every (GhostNGram.checkLocal c697M c697S 2) c697tr.values = true := by
  decide +kernel
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 2) c697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c697tl c697tr (by decide +kernel) c697tl_closed c697tr_closed
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 213547397
noncomputable def c698tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x320030400fd303f4000c000c03030cc0c0c00c
noncomputable def c698tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc30c3003cc00f300e00cc8c00e0c0380003
noncomputable def c698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c698tl c698tr
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c698t⟩
theorem c698tl_closed : every (GhostNGram.checkLocal c698M c698S 2) c698tl.values = true := by
  decide +kernel
theorem c698tr_closed : every (GhostNGram.checkLocal c698M c698S 2) c698tr.values = true := by
  decide +kernel
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 2) c698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c698tl c698tr (by decide +kernel) c698tl_closed c698tr_closed
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 213547437
noncomputable def c699t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc30ccb00e30380c100c0c3000f00fd
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c699t⟩
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 1) c699t.values = true := by
  decide +kernel
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 213547457
noncomputable def c700t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e330c332003b00e30040c100c0c3000f00fd
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c700t⟩
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 1) c700t.values = true := by
  decide +kernel
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
noncomputable def c701M : Machine 4 := unpackMachine4 213547477
noncomputable def c701tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f40fd03070c1c3f703c30f3c3000c0c3000f3c3c
noncomputable def c701tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30cc03303bc0ef00cf32fcc833230cbc32cccb00e
noncomputable def c701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c701tl c701tr
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c701t⟩
theorem c701tl_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tl.values = true := by
  decide +kernel
theorem c701tr_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tr.values = true := by
  decide +kernel
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 1) c701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c701tl c701tr (by decide +kernel) c701tl_closed c701tr_closed
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 213547497
noncomputable def c702tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4cfd03070c103f703c30f3c3000c0c3000f3c3c
noncomputable def c702tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc3f038c03f00ff32c03b332c0c83323cc8c0e
noncomputable def c702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c702tl c702tr
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c702t⟩
theorem c702tl_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tl.values = true := by
  decide +kernel
theorem c702tr_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tr.values = true := by
  decide +kernel
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 1) c702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c702tl c702tr (by decide +kernel) c702tl_closed c702tr_closed
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 213547537
noncomputable def c703tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c10f040f000c0c303cc003c
noncomputable def c703tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0f3ce330cf0ec038c0ecc3b0ce
noncomputable def c703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c703tl c703tr
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c703t⟩
theorem c703tl_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tl.values = true := by
  decide +kernel
theorem c703tr_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tr.values = true := by
  decide +kernel
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 1) c703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c703tl c703tr (by decide +kernel) c703tl_closed c703tr_closed
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
noncomputable def c704M : Machine 4 := unpackMachine4 213547557
noncomputable def c704t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc30ccb00e30380c100c0c3000f00fd
noncomputable def c704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c704t⟩
theorem c704t_closed : every (GhostNGram.checkLocal c704M c704S 1) c704t.values = true := by
  decide +kernel
noncomputable def c704 : VerifiedNonhalting4 := ⟨c704M,
  GhostNGram.check_neverHalts c704M c704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c704t_closed)⟩
noncomputable def c705M : Machine 4 := unpackMachine4 213547597
noncomputable def c705t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3330c00ec038c0e03040fd00c0c3000f0332
noncomputable def c705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c705t⟩
theorem c705t_closed : every (GhostNGram.checkLocal c705M c705S 1) c705t.values = true := by
  decide +kernel
noncomputable def c705 : VerifiedNonhalting4 := ⟨c705M,
  GhostNGram.check_neverHalts c705M c705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c705t_closed)⟩
noncomputable def c706M : Machine 4 := unpackMachine4 1493555217
noncomputable def c706tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f073f00304cc1ccc0f3000c303030c30f0
noncomputable def c706tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3ccc33f0cc0fcc3b0ce0ccb00e0c3b3ce
noncomputable def c706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c706tl c706tr
noncomputable def c706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c706t⟩
theorem c706tl_closed : every (GhostNGram.checkLocal c706M c706S 1) c706tl.values = true := by
  decide +kernel
theorem c706tr_closed : every (GhostNGram.checkLocal c706M c706S 1) c706tr.values = true := by
  decide +kernel
theorem c706t_closed : every (GhostNGram.checkLocal c706M c706S 1) c706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c706tl c706tr (by decide +kernel) c706tl_closed c706tr_closed
noncomputable def c706 : VerifiedNonhalting4 := ⟨c706M,
  GhostNGram.check_neverHalts c706M c706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c706t_closed)⟩
noncomputable def c707M : Machine 4 := unpackMachine4 2773555217
noncomputable def c707tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8c32c3f4cfdf3f40c1c307c3000c0c30c0040fd
noncomputable def c707tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03fc03330fcc3fccb00e0ccb3323cc8c03
noncomputable def c707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c707tl c707tr
noncomputable def c707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c707t⟩
theorem c707tl_closed : every (GhostNGram.checkLocal c707M c707S 1) c707tl.values = true := by
  decide +kernel
theorem c707tr_closed : every (GhostNGram.checkLocal c707M c707S 1) c707tr.values = true := by
  decide +kernel
theorem c707t_closed : every (GhostNGram.checkLocal c707M c707S 1) c707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c707tl c707tr (by decide +kernel) c707tl_closed c707tr_closed
noncomputable def c707 : VerifiedNonhalting4 := ⟨c707M,
  GhostNGram.check_neverHalts c707M c707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c707t_closed)⟩
noncomputable def c708M : Machine 4 := unpackMachine4 4053555217
noncomputable def c708tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb0fd33f7cfd03070c100c0c30f0c00fd
noncomputable def c708tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f330fcc3303f00eccc8f32fcc8c03
noncomputable def c708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c708tl c708tr
noncomputable def c708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c708t⟩
theorem c708tl_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tl.values = true := by
  decide +kernel
theorem c708tr_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tr.values = true := by
  decide +kernel
theorem c708t_closed : every (GhostNGram.checkLocal c708M c708S 1) c708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c708tl c708tr (by decide +kernel) c708tl_closed c708tr_closed
noncomputable def c708 : VerifiedNonhalting4 := ⟨c708M,
  GhostNGram.check_neverHalts c708M c708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c708t_closed)⟩
noncomputable def c709M : Machine 4 := unpackMachine4 5333555217
noncomputable def c709tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cb0fd33f7cfd03070c100c0c30f0c00fd
noncomputable def c709tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ccc3f30cc0fc03b003ccc8f32fcc8c03
noncomputable def c709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c709tl c709tr
noncomputable def c709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c709t⟩
theorem c709tl_closed : every (GhostNGram.checkLocal c709M c709S 1) c709tl.values = true := by
  decide +kernel
theorem c709tr_closed : every (GhostNGram.checkLocal c709M c709S 1) c709tr.values = true := by
  decide +kernel
theorem c709t_closed : every (GhostNGram.checkLocal c709M c709S 1) c709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c709tl c709tr (by decide +kernel) c709tl_closed c709tr_closed
noncomputable def c709 : VerifiedNonhalting4 := ⟨c709M,
  GhostNGram.check_neverHalts c709M c709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c709t_closed)⟩
noncomputable def c710M : Machine 4 := unpackMachine4 9173555217
noncomputable def c710tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4cfd30f7c3d03f70c100f7c3000c0c30030703d
noncomputable def c710tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ff00ccc3f30ff32c03b332c0c83323cc8c03
noncomputable def c710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c710tl c710tr
noncomputable def c710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c710t⟩
theorem c710tl_closed : every (GhostNGram.checkLocal c710M c710S 1) c710tl.values = true := by
  decide +kernel
theorem c710tr_closed : every (GhostNGram.checkLocal c710M c710S 1) c710tr.values = true := by
  decide +kernel
theorem c710t_closed : every (GhostNGram.checkLocal c710M c710S 1) c710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c710tl c710tr (by decide +kernel) c710tl_closed c710tr_closed
noncomputable def c710 : VerifiedNonhalting4 := ⟨c710M,
  GhostNGram.check_neverHalts c710M c710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c710t_closed)⟩
noncomputable def c711M : Machine 4 := unpackMachine4 10453555217
noncomputable def c711t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f003b00e330c0fd00c0c300304332
noncomputable def c711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c711t⟩
theorem c711t_closed : every (GhostNGram.checkLocal c711M c711S 1) c711t.values = true := by
  decide +kernel
noncomputable def c711 : VerifiedNonhalting4 := ⟨c711M,
  GhostNGram.check_neverHalts c711M c711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c711t_closed)⟩
noncomputable def c712M : Machine 4 := unpackMachine4 11733555217
noncomputable def c712tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x332ccc803233f7cfdc0cb0c103f7c3000c0c3003070fd
noncomputable def c712tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ff30c00fc03cc03f00c003fccb00ec00ccc3
noncomputable def c712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c712tl c712tr
noncomputable def c712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c712t⟩
theorem c712tl_closed : every (GhostNGram.checkLocal c712M c712S 1) c712tl.values = true := by
  decide +kernel
theorem c712tr_closed : every (GhostNGram.checkLocal c712M c712S 1) c712tr.values = true := by
  decide +kernel
theorem c712t_closed : every (GhostNGram.checkLocal c712M c712S 1) c712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c712tl c712tr (by decide +kernel) c712tl_closed c712tr_closed
noncomputable def c712 : VerifiedNonhalting4 := ⟨c712M,
  GhostNGram.check_neverHalts c712M c712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c712t_closed)⟩
noncomputable def c713M : Machine 4 := unpackMachine4 14293555217
noncomputable def c713t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f0ccb00e330c0fd33f7c3000c0c300307cfd
noncomputable def c713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c713t⟩
theorem c713t_closed : every (GhostNGram.checkLocal c713M c713S 1) c713t.values = true := by
  decide +kernel
noncomputable def c713 : VerifiedNonhalting4 := ⟨c713M,
  GhostNGram.check_neverHalts c713M c713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c713t_closed)⟩
noncomputable def c714M : Machine 4 := unpackMachine4 16853555217
noncomputable def c714tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3032f0cb0fd33f7cfd03070c100c0c30f0c00fd
noncomputable def c714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccc3f30cc3fc038c03ccc8f32fccbc03
noncomputable def c714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c714tl c714tr
noncomputable def c714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c714t⟩
theorem c714tl_closed : every (GhostNGram.checkLocal c714M c714S 1) c714tl.values = true := by
  decide +kernel
theorem c714tr_closed : every (GhostNGram.checkLocal c714M c714S 1) c714tr.values = true := by
  decide +kernel
theorem c714t_closed : every (GhostNGram.checkLocal c714M c714S 1) c714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c714tl c714tr (by decide +kernel) c714tl_closed c714tr_closed
noncomputable def c714 : VerifiedNonhalting4 := ⟨c714M,
  GhostNGram.check_neverHalts c714M c714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c714t_closed)⟩
noncomputable def c715M : Machine 4 := unpackMachine4 18133555217
noncomputable def c715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb0fd33f7cfd03070c100c0c30f0c00fd
noncomputable def c715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccc3f30cc3fc038c03ccc8f32fccbc03
noncomputable def c715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c715tl c715tr
noncomputable def c715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c715t⟩
theorem c715tl_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tl.values = true := by
  decide +kernel
theorem c715tr_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tr.values = true := by
  decide +kernel
theorem c715t_closed : every (GhostNGram.checkLocal c715M c715S 1) c715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c715tl c715tr (by decide +kernel) c715tl_closed c715tr_closed
noncomputable def c715 : VerifiedNonhalting4 := ⟨c715M,
  GhostNGram.check_neverHalts c715M c715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c715t_closed)⟩
noncomputable def c716M : Machine 4 := unpackMachine4 21973555217
noncomputable def c716t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff00e330c0fd00c0c300304332
noncomputable def c716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c716t⟩
theorem c716t_closed : every (GhostNGram.checkLocal c716M c716S 1) c716t.values = true := by
  decide +kernel
noncomputable def c716 : VerifiedNonhalting4 := ⟨c716M,
  GhostNGram.check_neverHalts c716M c716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c716t_closed)⟩
noncomputable def c717M : Machine 4 := unpackMachine4 23253555217
noncomputable def c717t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3fcc380ce330c0fd0cc833000c0c30030700e
noncomputable def c717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c717t⟩
theorem c717t_closed : every (GhostNGram.checkLocal c717M c717S 1) c717t.values = true := by
  decide +kernel
noncomputable def c717 : VerifiedNonhalting4 := ⟨c717M,
  GhostNGram.check_neverHalts c717M c717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c717t_closed)⟩
noncomputable def c718M : Machine 4 := unpackMachine4 24533555217
noncomputable def c718t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfc0ff0f0c0ce330cc3fc0380fd0cc833000c0c30030730e
noncomputable def c718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c718t⟩
theorem c718t_closed : every (GhostNGram.checkLocal c718M c718S 1) c718t.values = true := by
  decide +kernel
noncomputable def c718 : VerifiedNonhalting4 := ⟨c718M,
  GhostNGram.check_neverHalts c718M c718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c718t_closed)⟩
noncomputable def c719M : Machine 4 := unpackMachine4 213571217
noncomputable def c719t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330cfc3c33b00ecc3b3ce03f40c10f04f3000c0c300fc0332
noncomputable def c719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c719t⟩
theorem c719t_closed : every (GhostNGram.checkLocal c719M c719S 1) c719t.values = true := by
  decide +kernel
noncomputable def c719 : VerifiedNonhalting4 := ⟨c719M,
  GhostNGram.check_neverHalts c719M c719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c719t_closed)⟩
noncomputable def c720M : Machine 4 := unpackMachine4 213579217
noncomputable def c720t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc33f0f0cec03b30ecf383c103f4f3000c0c300304332
noncomputable def c720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c720t⟩
theorem c720t_closed : every (GhostNGram.checkLocal c720M c720S 1) c720t.values = true := by
  decide +kernel
noncomputable def c720 : VerifiedNonhalting4 := ⟨c720M,
  GhostNGram.check_neverHalts c720M c720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c720t_closed)⟩
noncomputable def c721M : Machine 4 := unpackMachine4 2773587217
noncomputable def c721tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3cbf03200ccbc032f03f4c0323c0c800fd300f7c03df000400300c0c3303000304c0fd
noncomputable def c721tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc33c30cf3c33cf00ffc00c30c3fc03cc00e3cfcbf3f20cfc8f0f2fc3c803f2ccfcb3003
noncomputable def c721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c721tl c721tr
noncomputable def c721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c721t⟩
theorem c721tl_closed : every (GhostNGram.checkLocal c721M c721S 2) c721tl.values = true := by
  decide +kernel
theorem c721tr_closed : every (GhostNGram.checkLocal c721M c721S 2) c721tr.values = true := by
  decide +kernel
theorem c721t_closed : every (GhostNGram.checkLocal c721M c721S 2) c721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c721tl c721tr (by decide +kernel) c721tl_closed c721tr_closed
noncomputable def c721 : VerifiedNonhalting4 := ⟨c721M,
  GhostNGram.check_neverHalts c721M c721S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c721t_closed)⟩
noncomputable def c722M : Machine 4 := unpackMachine4 4053587217
noncomputable def c722t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0fcb00e330c0fd00c0c300304332
noncomputable def c722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c722t⟩
theorem c722t_closed : every (GhostNGram.checkLocal c722M c722S 1) c722t.values = true := by
  decide +kernel
noncomputable def c722 : VerifiedNonhalting4 := ⟨c722M,
  GhostNGram.check_neverHalts c722M c722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c722t_closed)⟩
noncomputable def c723M : Machine 4 := unpackMachine4 5333587217
noncomputable def c723tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303f400fdc03f400c1000c03030cc0c300c1
noncomputable def c723tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0fcbc33200fcb0332000c8c03200cc8c332
noncomputable def c723tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c723tll c723tlr
noncomputable def c723trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00cc00ec000cf3f2f0fc833f2ccfcbf3f2
noncomputable def c723trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc33f30cf3c33fc00f0c30f30c33003c30cf
noncomputable def c723tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208899) c723trl c723trr
noncomputable def c723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c723tl c723tr
noncomputable def c723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c723t⟩
theorem c723tll_closed : every (GhostNGram.checkLocal c723M c723S 2) c723tll.values = true := by
  decide +kernel
theorem c723tlr_closed : every (GhostNGram.checkLocal c723M c723S 2) c723tlr.values = true := by
  decide +kernel
theorem c723tl_closed : every (GhostNGram.checkLocal c723M c723S 2) c723tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c723tll c723tlr (by decide +kernel) c723tll_closed c723tlr_closed
theorem c723trl_closed : every (GhostNGram.checkLocal c723M c723S 2) c723trl.values = true := by
  decide +kernel
theorem c723trr_closed : every (GhostNGram.checkLocal c723M c723S 2) c723trr.values = true := by
  decide +kernel
theorem c723tr_closed : every (GhostNGram.checkLocal c723M c723S 2) c723tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208899) c723trl c723trr (by decide +kernel) c723trl_closed c723trr_closed
theorem c723t_closed : every (GhostNGram.checkLocal c723M c723S 2) c723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c723tl c723tr (by decide +kernel) c723tl_closed c723tr_closed
noncomputable def c723 : VerifiedNonhalting4 := ⟨c723M,
  GhostNGram.check_neverHalts c723M c723S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c723t_closed)⟩
noncomputable def c724M : Machine 4 := unpackMachine4 9173587217
noncomputable def c724t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf303cf0fcc383f2c038cc30cc833d03f40c100c0c3000f40f2
noncomputable def c724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c724t⟩
theorem c724t_closed : every (GhostNGram.checkLocal c724M c724S 1) c724t.values = true := by
  decide +kernel
noncomputable def c724 : VerifiedNonhalting4 := ⟨c724M,
  GhostNGram.check_neverHalts c724M c724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c724t_closed)⟩
noncomputable def c725M : Machine 4 := unpackMachine4 10453587217
noncomputable def c725t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3333f00e0c3b30e03f433200c0c3003043f2
noncomputable def c725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c725t⟩
theorem c725t_closed : every (GhostNGram.checkLocal c725M c725S 1) c725t.values = true := by
  decide +kernel
noncomputable def c725 : VerifiedNonhalting4 := ⟨c725M,
  GhostNGram.check_neverHalts c725M c725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c725t_closed)⟩
noncomputable def c726M : Machine 4 := unpackMachine4 11733587217
noncomputable def c726t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f0c33cc00e0300c30c3003f40332000c030300030403f2
noncomputable def c726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c726t⟩
theorem c726t_closed : every (GhostNGram.checkLocal c726M c726S 2) c726t.values = true := by
  decide +kernel
noncomputable def c726 : VerifiedNonhalting4 := ⟨c726M,
  GhostNGram.check_neverHalts c726M c726S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c726t_closed)⟩
noncomputable def c727M : Machine 4 := unpackMachine4 18133587217
noncomputable def c727tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc833f2300cbc03200cc800fd303f73030000c0303000307c0fd
noncomputable def c727tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fffc3fcf03ffc0fc30ffcc00ff0033cfcbf3f23003830c3
noncomputable def c727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c727tl c727tr
noncomputable def c727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c727t⟩
theorem c727tl_closed : every (GhostNGram.checkLocal c727M c727S 2) c727tl.values = true := by
  decide +kernel
theorem c727tr_closed : every (GhostNGram.checkLocal c727M c727S 2) c727tr.values = true := by
  decide +kernel
theorem c727t_closed : every (GhostNGram.checkLocal c727M c727S 2) c727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c727tl c727tr (by decide +kernel) c727tl_closed c727tr_closed
noncomputable def c727 : VerifiedNonhalting4 := ⟨c727M,
  GhostNGram.check_neverHalts c727M c727S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c727t_closed)⟩
noncomputable def c728M : Machine 4 := unpackMachine4 21973587217
noncomputable def c728t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcfc333ff3cecc3b0ce330c3f20ff4332030403030c0f3003f700e
noncomputable def c728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c728t⟩
theorem c728t_closed : every (GhostNGram.checkLocal c728M c728S 1) c728t.values = true := by
  decide +kernel
noncomputable def c728 : VerifiedNonhalting4 := ⟨c728M,
  GhostNGram.check_neverHalts c728M c728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c728t_closed)⟩
noncomputable def c729M : Machine 4 := unpackMachine4 23253587217
noncomputable def c729tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80fd0cc8f3000c0c300cc00c1
noncomputable def c729tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcfc333ff3cecc3b0ce0f38cc3
noncomputable def c729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c729tl c729tr
noncomputable def c729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c729t⟩
theorem c729tl_closed : every (GhostNGram.checkLocal c729M c729S 1) c729tl.values = true := by
  decide +kernel
theorem c729tr_closed : every (GhostNGram.checkLocal c729M c729S 1) c729tr.values = true := by
  decide +kernel
theorem c729t_closed : every (GhostNGram.checkLocal c729M c729S 1) c729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c729tl c729tr (by decide +kernel) c729tl_closed c729tr_closed
noncomputable def c729 : VerifiedNonhalting4 := ⟨c729M,
  GhostNGram.check_neverHalts c729M c729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c729t_closed)⟩
noncomputable def c730M : Machine 4 := unpackMachine4 24533587217
noncomputable def c730tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc383320fcb00e3cc00c100c0c300cc00fd
noncomputable def c730tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3f0ccff0ffccc3c3383cecf383c3
noncomputable def c730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c730tl c730tr
noncomputable def c730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c730t⟩
theorem c730tl_closed : every (GhostNGram.checkLocal c730M c730S 1) c730tl.values = true := by
  decide +kernel
theorem c730tr_closed : every (GhostNGram.checkLocal c730M c730S 1) c730tr.values = true := by
  decide +kernel
theorem c730t_closed : every (GhostNGram.checkLocal c730M c730S 1) c730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c730tl c730tr (by decide +kernel) c730tl_closed c730tr_closed
noncomputable def c730 : VerifiedNonhalting4 := ⟨c730M,
  GhostNGram.check_neverHalts c730M c730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c730t_closed)⟩
noncomputable def c731M : Machine 4 := unpackMachine4 213595217
noncomputable def c731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc30f0f00ecc380ce03040fd00c0c300cc0332
noncomputable def c731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c731t⟩
theorem c731t_closed : every (GhostNGram.checkLocal c731M c731S 1) c731t.values = true := by
  decide +kernel
noncomputable def c731 : VerifiedNonhalting4 := ⟨c731M,
  GhostNGram.check_neverHalts c731M c731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c731t_closed)⟩
noncomputable def c732M : Machine 4 := unpackMachine4 216643217
noncomputable def c732t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330030c30cc00e00cc8000e0c00c00c1000c83001000c00001cc004c032
noncomputable def c732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c732t⟩
theorem c732t_closed : every (GhostNGram.checkLocal c732M c732S 2) c732t.values = true := by
  decide +kernel
noncomputable def c732 : VerifiedNonhalting4 := ⟨c732M,
  GhostNGram.check_neverHalts c732M c732S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c732t_closed)⟩
noncomputable def c733M : Machine 4 := unpackMachine4 219843217
noncomputable def c733t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3f00ccc3c038f32fcc8c030cc8c32f0cb0c100c00c1c0cb332
noncomputable def c733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c733t⟩
theorem c733t_closed : every (GhostNGram.checkLocal c733M c733S 1) c733t.values = true := by
  decide +kernel
noncomputable def c733 : VerifiedNonhalting4 := ⟨c733M,
  GhostNGram.check_neverHalts c733M c733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c733t_closed)⟩
noncomputable def c734M : Machine 4 := unpackMachine4 223043217
noncomputable def c734t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30cc03fccb00ef00c332cccb0c100c00c1c0c8f32
noncomputable def c734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c734t⟩
theorem c734t_closed : every (GhostNGram.checkLocal c734M c734S 1) c734t.values = true := by
  decide +kernel
noncomputable def c734 : VerifiedNonhalting4 := ⟨c734M,
  GhostNGram.check_neverHalts c734M c734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c734t_closed)⟩
noncomputable def c735M : Machine 4 := unpackMachine4 229451237
noncomputable def c735t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc3fccb3323ccb03ec3370c1033400c00c0c300304332
noncomputable def c735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c735t⟩
theorem c735t_closed : every (GhostNGram.checkLocal c735M c735S 1) c735t.values = true := by
  decide +kernel
noncomputable def c735 : VerifiedNonhalting4 := ⟨c735M,
  GhostNGram.check_neverHalts c735M c735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c735t_closed)⟩
noncomputable def c736M : Machine 4 := unpackMachine4 229451257
noncomputable def c736tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3040cdc33400100c0c3000300c1
noncomputable def c736tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30cc03330ff320ccb3323ccb03e
noncomputable def c736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c736tl c736tr
noncomputable def c736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c736t⟩
theorem c736tl_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tl.values = true := by
  decide +kernel
theorem c736tr_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tr.values = true := by
  decide +kernel
theorem c736t_closed : every (GhostNGram.checkLocal c736M c736S 1) c736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c736tl c736tr (by decide +kernel) c736tl_closed c736tr_closed
noncomputable def c736 : VerifiedNonhalting4 := ⟨c736M,
  GhostNGram.check_neverHalts c736M c736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c736t_closed)⟩
noncomputable def c737M : Machine 4 := unpackMachine4 229451277
noncomputable def c737tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80cdc3340c100c0c3000330c1
noncomputable def c737tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30cc03330ff320ccb3323ccb03e
noncomputable def c737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c737tl c737tr
noncomputable def c737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c737t⟩
theorem c737tl_closed : every (GhostNGram.checkLocal c737M c737S 1) c737tl.values = true := by
  decide +kernel
theorem c737tr_closed : every (GhostNGram.checkLocal c737M c737S 1) c737tr.values = true := by
  decide +kernel
theorem c737t_closed : every (GhostNGram.checkLocal c737M c737S 1) c737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c737tl c737tr (by decide +kernel) c737tl_closed c737tr_closed
noncomputable def c737 : VerifiedNonhalting4 := ⟨c737M,
  GhostNGram.check_neverHalts c737M c737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c737t_closed)⟩
noncomputable def c738M : Machine 4 := unpackMachine4 229451297
noncomputable def c738tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303203370cd00c80c100c0c3000330c1
noncomputable def c738tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30cc03330f03eccc8f32fcc8003
noncomputable def c738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c738tl c738tr
noncomputable def c738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c738t⟩
theorem c738tl_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tl.values = true := by
  decide +kernel
theorem c738tr_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tr.values = true := by
  decide +kernel
theorem c738t_closed : every (GhostNGram.checkLocal c738M c738S 1) c738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c738tl c738tr (by decide +kernel) c738tl_closed c738tr_closed
noncomputable def c738 : VerifiedNonhalting4 := ⟨c738M,
  GhostNGram.check_neverHalts c738M c738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c738t_closed)⟩
noncomputable def c739M : Machine 4 := unpackMachine4 229451337
noncomputable def c739tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0ccc0f30fcc3c3000c303030c0330
noncomputable def c739tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc1c3300c1c30730c003300c0c300cc
noncomputable def c739tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15600) c739tll c739tlr
noncomputable def c739trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332cf34fcdff37ccd03370cd33343cd
noncomputable def c739trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc33cfbf3e330c33e3ccbf32c0fb33e
noncomputable def c739tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c739trl c739trr
noncomputable def c739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c739tl c739tr
noncomputable def c739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c739t⟩
theorem c739tll_closed : every (GhostNGram.checkLocal c739M c739S 1) c739tll.values = true := by
  decide +kernel
theorem c739tlr_closed : every (GhostNGram.checkLocal c739M c739S 1) c739tlr.values = true := by
  decide +kernel
theorem c739tl_closed : every (GhostNGram.checkLocal c739M c739S 1) c739tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15600) c739tll c739tlr (by decide +kernel) c739tll_closed c739tlr_closed
theorem c739trl_closed : every (GhostNGram.checkLocal c739M c739S 1) c739trl.values = true := by
  decide +kernel
theorem c739trr_closed : every (GhostNGram.checkLocal c739M c739S 1) c739trr.values = true := by
  decide +kernel
theorem c739tr_closed : every (GhostNGram.checkLocal c739M c739S 1) c739tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c739trl c739trr (by decide +kernel) c739trl_closed c739trr_closed
theorem c739t_closed : every (GhostNGram.checkLocal c739M c739S 1) c739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c739tl c739tr (by decide +kernel) c739tl_closed c739tr_closed
noncomputable def c739 : VerifiedNonhalting4 := ⟨c739M,
  GhostNGram.check_neverHalts c739M c739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c739t_closed)⟩
noncomputable def c740M : Machine 4 := unpackMachine4 229451357
noncomputable def c740tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cb0c103370cd000700100c0c3000300c1
noncomputable def c740tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30cc03f00ccc33ccbf32f0c8332cccb03e
noncomputable def c740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c740tl c740tr
noncomputable def c740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c740t⟩
theorem c740tl_closed : every (GhostNGram.checkLocal c740M c740S 1) c740tl.values = true := by
  decide +kernel
theorem c740tr_closed : every (GhostNGram.checkLocal c740M c740S 1) c740tr.values = true := by
  decide +kernel
theorem c740t_closed : every (GhostNGram.checkLocal c740M c740S 1) c740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c740tl c740tr (by decide +kernel) c740tl_closed c740tr_closed
noncomputable def c740 : VerifiedNonhalting4 := ⟨c740M,
  GhostNGram.check_neverHalts c740M c740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c740t_closed)⟩
noncomputable def c741M : Machine 4 := unpackMachine4 229451377
noncomputable def c741tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80cdc3340c100c0c3000330c1
noncomputable def c741tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30cc03330ff320ccb3323ccb03e
noncomputable def c741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c741tl c741tr
noncomputable def c741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c741t⟩
theorem c741tl_closed : every (GhostNGram.checkLocal c741M c741S 1) c741tl.values = true := by
  decide +kernel
theorem c741tr_closed : every (GhostNGram.checkLocal c741M c741S 1) c741tr.values = true := by
  decide +kernel
theorem c741t_closed : every (GhostNGram.checkLocal c741M c741S 1) c741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c741tl c741tr (by decide +kernel) c741tl_closed c741tr_closed
noncomputable def c741 : VerifiedNonhalting4 := ⟨c741M,
  GhostNGram.check_neverHalts c741M c741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c741t_closed)⟩
noncomputable def c742M : Machine 4 := unpackMachine4 229451397
noncomputable def c742tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303203370cd00c80c100c0c3000330c1
noncomputable def c742tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3c00cc03330f03eccc8f32fcc8003
noncomputable def c742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c742tl c742tr
noncomputable def c742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c742t⟩
theorem c742tl_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tl.values = true := by
  decide +kernel
theorem c742tr_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tr.values = true := by
  decide +kernel
theorem c742t_closed : every (GhostNGram.checkLocal c742M c742S 1) c742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c742tl c742tr (by decide +kernel) c742tl_closed c742tr_closed
noncomputable def c742 : VerifiedNonhalting4 := ⟨c742M,
  GhostNGram.check_neverHalts c742M c742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c742t_closed)⟩
noncomputable def c743M : Machine 4 := unpackMachine4 229451437
noncomputable def c743t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc3fccb3323ccb03ec3370c1033403c00c0c300304332
noncomputable def c743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c743t⟩
theorem c743t_closed : every (GhostNGram.checkLocal c743M c743S 1) c743t.values = true := by
  decide +kernel
noncomputable def c743 : VerifiedNonhalting4 := ⟨c743M,
  GhostNGram.check_neverHalts c743M c743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c743t_closed)⟩
noncomputable def c744M : Machine 4 := unpackMachine4 229451457
noncomputable def c744t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30f03e330ff32ccc8f3200fb0cdc3040cd300403030c003c0304332
noncomputable def c744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c744t⟩
theorem c744t_closed : every (GhostNGram.checkLocal c744M c744S 1) c744t.values = true := by
  decide +kernel
noncomputable def c744 : VerifiedNonhalting4 := ⟨c744M,
  GhostNGram.check_neverHalts c744M c744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c744t_closed)⟩
noncomputable def c745M : Machine 4 := unpackMachine4 229451477
noncomputable def c745tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3203370cdc0c80c100c0c3000f30c1
noncomputable def c745tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03330f03eccc8f32fcc8c03
noncomputable def c745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c745tl c745tr
noncomputable def c745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c745t⟩
theorem c745tl_closed : every (GhostNGram.checkLocal c745M c745S 1) c745tl.values = true := by
  decide +kernel
theorem c745tr_closed : every (GhostNGram.checkLocal c745M c745S 1) c745tr.values = true := by
  decide +kernel
theorem c745t_closed : every (GhostNGram.checkLocal c745M c745S 1) c745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c745tl c745tr (by decide +kernel) c745tl_closed c745tr_closed
noncomputable def c745 : VerifiedNonhalting4 := ⟨c745M,
  GhostNGram.check_neverHalts c745M c745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c745t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part138
