import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
noncomputable def c3944M : Machine 4 := unpackMachine4 11125443397
noncomputable def c3944tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c13f33fcc0304ccc00c00f00333ccc
noncomputable def c3944tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e3fcbff200f8cf2f0c8332fccbcf2
noncomputable def c3944tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3944tll c3944tlr
noncomputable def c3944trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33f0cc3333ccfffe3cfbf3ef3f8c33
noncomputable def c3944trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33fc0ff3ccff3ffcc30f
noncomputable def c3944tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c3944trl c3944trr
noncomputable def c3944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3944tl c3944tr
noncomputable def c3944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3944t⟩
theorem c3944tll_closed : every (GhostNGram.checkLocal c3944M c3944S 1) c3944tll.values = true := by
  decide +kernel
theorem c3944tlr_closed : every (GhostNGram.checkLocal c3944M c3944S 1) c3944tlr.values = true := by
  decide +kernel
theorem c3944tl_closed : every (GhostNGram.checkLocal c3944M c3944S 1) c3944tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3944tll c3944tlr (by decide +kernel) c3944tll_closed c3944tlr_closed
theorem c3944trl_closed : every (GhostNGram.checkLocal c3944M c3944S 1) c3944trl.values = true := by
  decide +kernel
theorem c3944trr_closed : every (GhostNGram.checkLocal c3944M c3944S 1) c3944trr.values = true := by
  decide +kernel
theorem c3944tr_closed : every (GhostNGram.checkLocal c3944M c3944S 1) c3944tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c3944trl c3944trr (by decide +kernel) c3944trl_closed c3944trr_closed
theorem c3944t_closed : every (GhostNGram.checkLocal c3944M c3944S 1) c3944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3944tl c3944tr (by decide +kernel) c3944tl_closed c3944tr_closed
noncomputable def c3944 : VerifiedNonhalting4 := ⟨c3944M,
  GhostNGram.check_neverHalts c3944M c3944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3944t_closed)⟩
noncomputable def c3945M : Machine 4 := unpackMachine4 16245443397
noncomputable def c3945tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f04cc10f04fcc00c00f033300c1
noncomputable def c3945tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccf33fcfcfef0f833efcfbffe
noncomputable def c3945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3945tl c3945tr
noncomputable def c3945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3945t⟩
theorem c3945tl_closed : every (GhostNGram.checkLocal c3945M c3945S 1) c3945tl.values = true := by
  decide +kernel
theorem c3945tr_closed : every (GhostNGram.checkLocal c3945M c3945S 1) c3945tr.values = true := by
  decide +kernel
theorem c3945t_closed : every (GhostNGram.checkLocal c3945M c3945S 1) c3945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3945tl c3945tr (by decide +kernel) c3945tl_closed c3945tr_closed
noncomputable def c3945 : VerifiedNonhalting4 := ⟨c3945M,
  GhostNGram.check_neverHalts c3945M c3945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3945t_closed)⟩
noncomputable def c3946M : Machine 4 := unpackMachine4 21365443397
noncomputable def c3946t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc33ffffbf3ef3f8cf30cc80c10f04ccc00c00f03f33c3e
noncomputable def c3946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3946t⟩
theorem c3946t_closed : every (GhostNGram.checkLocal c3946M c3946S 1) c3946t.values = true := by
  decide +kernel
noncomputable def c3946 : VerifiedNonhalting4 := ⟨c3946M,
  GhostNGram.check_neverHalts c3946M c3946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3946t_closed)⟩
noncomputable def c3947M : Machine 4 := unpackMachine4 22645443397
noncomputable def c3947t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff3e33cc33200c0ccc0307c3e
noncomputable def c3947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3947t⟩
theorem c3947t_closed : every (GhostNGram.checkLocal c3947M c3947S 1) c3947t.values = true := by
  decide +kernel
noncomputable def c3947 : VerifiedNonhalting4 := ⟨c3947M,
  GhostNGram.check_neverHalts c3947M c3947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3947t_closed)⟩
noncomputable def c3948M : Machine 4 := unpackMachine4 23925443397
noncomputable def c3948tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e0f0433203c8fcc00c03f033300c1
noncomputable def c3948tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcc3f0cfccf303fbcfefff8ff3
noncomputable def c3948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c3948tl c3948tr
noncomputable def c3948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3948t⟩
theorem c3948tl_closed : every (GhostNGram.checkLocal c3948M c3948S 1) c3948tl.values = true := by
  decide +kernel
theorem c3948tr_closed : every (GhostNGram.checkLocal c3948M c3948S 1) c3948tr.values = true := by
  decide +kernel
theorem c3948t_closed : every (GhostNGram.checkLocal c3948M c3948S 1) c3948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c3948tl c3948tr (by decide +kernel) c3948tl_closed c3948tr_closed
noncomputable def c3948 : VerifiedNonhalting4 := ⟨c3948M,
  GhostNGram.check_neverHalts c3948M c3948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3948t_closed)⟩
noncomputable def c3949M : Machine 4 := unpackMachine4 885451437
noncomputable def c3949tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc304cfcf3f00c100f303c00c0c30f0c3c3c
noncomputable def c3949tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cff32f0f8cf30ccb332c334ccdf334f32
noncomputable def c3949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c3949tl c3949tr
noncomputable def c3949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3949t⟩
theorem c3949tl_closed : every (GhostNGram.checkLocal c3949M c3949S 1) c3949tl.values = true := by
  decide +kernel
theorem c3949tr_closed : every (GhostNGram.checkLocal c3949M c3949S 1) c3949tr.values = true := by
  decide +kernel
theorem c3949t_closed : every (GhostNGram.checkLocal c3949M c3949S 1) c3949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c3949tl c3949tr (by decide +kernel) c3949tl_closed c3949tr_closed
noncomputable def c3949 : VerifiedNonhalting4 := ⟨c3949M,
  GhostNGram.check_neverHalts c3949M c3949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3949t_closed)⟩
noncomputable def c3950M : Machine 4 := unpackMachine4 885459437
noncomputable def c3950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf3340c1c30700d33f3cfc00c3c30f0f0001
noncomputable def c3950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cfc3e30cfc33ccc8f32c0cbc320ccbf32
noncomputable def c3950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3950tl c3950tr
noncomputable def c3950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3950t⟩
theorem c3950tl_closed : every (GhostNGram.checkLocal c3950M c3950S 1) c3950tl.values = true := by
  decide +kernel
theorem c3950tr_closed : every (GhostNGram.checkLocal c3950M c3950S 1) c3950tr.values = true := by
  decide +kernel
theorem c3950t_closed : every (GhostNGram.checkLocal c3950M c3950S 1) c3950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3950tl c3950tr (by decide +kernel) c3950tl_closed c3950tr_closed
noncomputable def c3950 : VerifiedNonhalting4 := ⟨c3950M,
  GhostNGram.check_neverHalts c3950M c3950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3950t_closed)⟩
noncomputable def c3951M : Machine 4 := unpackMachine4 885467437
noncomputable def c3951tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccd03043c13ff0cfcf3f3ffcffc03f03fc0cf000c3c30f3c3c3c
noncomputable def c3951tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff3cffbcfe0ffbffe03fb03ef0fbfcd0f34fcd0ccb0fe
noncomputable def c3951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3951tl c3951tr
noncomputable def c3951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3951t⟩
theorem c3951tl_closed : every (GhostNGram.checkLocal c3951M c3951S 1) c3951tl.values = true := by
  decide +kernel
theorem c3951tr_closed : every (GhostNGram.checkLocal c3951M c3951S 1) c3951tr.values = true := by
  decide +kernel
theorem c3951t_closed : every (GhostNGram.checkLocal c3951M c3951S 1) c3951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3951tl c3951tr (by decide +kernel) c3951tl_closed c3951tr_closed
noncomputable def c3951 : VerifiedNonhalting4 := ⟨c3951M,
  GhostNGram.check_neverHalts c3951M c3951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3951t_closed)⟩
noncomputable def c3952M : Machine 4 := unpackMachine4 885491437
noncomputable def c3952tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f3cfc3cf3c3c0cf3f3c3fc0cf0f3c033000c3c30fcc3ff0
noncomputable def c3952tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff3f3fbc3efcfbffeff343cd3f34ccdfff00c1f334332
noncomputable def c3952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c3952tl c3952tr
noncomputable def c3952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3952t⟩
theorem c3952tl_closed : every (GhostNGram.checkLocal c3952M c3952S 1) c3952tl.values = true := by
  decide +kernel
theorem c3952tr_closed : every (GhostNGram.checkLocal c3952M c3952S 1) c3952tr.values = true := by
  decide +kernel
theorem c3952t_closed : every (GhostNGram.checkLocal c3952M c3952S 1) c3952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c3952tl c3952tr (by decide +kernel) c3952tl_closed c3952tr_closed
noncomputable def c3952 : VerifiedNonhalting4 := ⟨c3952M,
  GhostNGram.check_neverHalts c3952M c3952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3952t_closed)⟩
noncomputable def c3953M : Machine 4 := unpackMachine4 885507437
noncomputable def c3953tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffcf3f0ffc03f0f3cfcf0cfc30f3cf0ffc3f3000c3c3003c3c3c
noncomputable def c3953tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff3f3f8f3efcfbffef0fbfcd0ccbccd0f04ccd3f3433e
noncomputable def c3953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3953tl c3953tr
noncomputable def c3953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3953t⟩
theorem c3953tl_closed : every (GhostNGram.checkLocal c3953M c3953S 1) c3953tl.values = true := by
  decide +kernel
theorem c3953tr_closed : every (GhostNGram.checkLocal c3953M c3953S 1) c3953tr.values = true := by
  decide +kernel
theorem c3953t_closed : every (GhostNGram.checkLocal c3953M c3953S 1) c3953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3953tl c3953tr (by decide +kernel) c3953tl_closed c3953tr_closed
noncomputable def c3953 : VerifiedNonhalting4 := ⟨c3953M,
  GhostNGram.check_neverHalts c3953M c3953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3953t_closed)⟩
noncomputable def c3954M : Machine 4 := unpackMachine4 885531437
noncomputable def c3954t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e33cccfdf3f433233f3cfc00c3c30f0f00c1
noncomputable def c3954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3954t⟩
theorem c3954t_closed : every (GhostNGram.checkLocal c3954M c3954S 1) c3954t.values = true := by
  decide +kernel
noncomputable def c3954 : VerifiedNonhalting4 := ⟨c3954M,
  GhostNGram.check_neverHalts c3954M c3954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3954t_closed)⟩
noncomputable def c3955M : Machine 4 := unpackMachine4 885539437
noncomputable def c3955t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ccc3ef0fbcfdf0f4cfd0ccbc0133f3cfcf0f0030f0c0c3c03f00c1
noncomputable def c3955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3955t⟩
theorem c3955t_closed : every (GhostNGram.checkLocal c3955M c3955S 1) c3955t.values = true := by
  decide +kernel
noncomputable def c3955 : VerifiedNonhalting4 := ⟨c3955M,
  GhostNGram.check_neverHalts c3955M c3955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3955t_closed)⟩
noncomputable def c3956M : Machine 4 := unpackMachine4 885547437
noncomputable def c3956t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e33cccfdf3f433233f3cfc00c3c30f0f00c1
noncomputable def c3956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3956t⟩
theorem c3956t_closed : every (GhostNGram.checkLocal c3956M c3956S 1) c3956t.values = true := by
  decide +kernel
noncomputable def c3956 : VerifiedNonhalting4 := ⟨c3956M,
  GhostNGram.check_neverHalts c3956M c3956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3956t_closed)⟩
noncomputable def c3957M : Machine 4 := unpackMachine4 885571437
noncomputable def c3957t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f8cf3f3f40c133f43323ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c3957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3957t⟩
theorem c3957t_closed : every (GhostNGram.checkLocal c3957M c3957S 1) c3957t.values = true := by
  decide +kernel
noncomputable def c3957 : VerifiedNonhalting4 := ⟨c3957M,
  GhostNGram.check_neverHalts c3957M c3957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3957t_closed)⟩
noncomputable def c3958M : Machine 4 := unpackMachine4 885579437
noncomputable def c3958tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7ffc03043c133f3cfc00c3c30f0f0ffc
noncomputable def c3958tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3f3fbffe33cc3320ff4ffdfff7c3e
noncomputable def c3958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3958tl c3958tr
noncomputable def c3958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3958t⟩
theorem c3958tl_closed : every (GhostNGram.checkLocal c3958M c3958S 1) c3958tl.values = true := by
  decide +kernel
theorem c3958tr_closed : every (GhostNGram.checkLocal c3958M c3958S 1) c3958tr.values = true := by
  decide +kernel
theorem c3958t_closed : every (GhostNGram.checkLocal c3958M c3958S 1) c3958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3958tl c3958tr (by decide +kernel) c3958tl_closed c3958tr_closed
noncomputable def c3958 : VerifiedNonhalting4 := ⟨c3958M,
  GhostNGram.check_neverHalts c3958M c3958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3958t_closed)⟩
noncomputable def c3959M : Machine 4 := unpackMachine4 885587437
noncomputable def c3959tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3043fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c3959tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccffefff8cf3f0fbcfe33f7cfd0cc83fe
noncomputable def c3959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c3959tl c3959tr
noncomputable def c3959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3959t⟩
theorem c3959tl_closed : every (GhostNGram.checkLocal c3959M c3959S 1) c3959tl.values = true := by
  decide +kernel
theorem c3959tr_closed : every (GhostNGram.checkLocal c3959M c3959S 1) c3959tr.values = true := by
  decide +kernel
theorem c3959t_closed : every (GhostNGram.checkLocal c3959M c3959S 1) c3959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c3959tl c3959tr (by decide +kernel) c3959tl_closed c3959tr_closed
noncomputable def c3959 : VerifiedNonhalting4 := ⟨c3959M,
  GhostNGram.check_neverHalts c3959M c3959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3959t_closed)⟩
noncomputable def c3960M : Machine 4 := unpackMachine4 885451457
noncomputable def c3960tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fc33f333ccfc303c03f30f033c333000c303003c3cf0
noncomputable def c3960tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c13f07cc1c304cc10f04c013c04ffc0ff33fcfff00c1
noncomputable def c3960tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c3960tll c3960tlr
noncomputable def c3960trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33323ccbfcdcf34fcd0cc8ccdf334f0d3037c0dfc343cd
noncomputable def c3960trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcccf3f3fbffef3cf33e3cfbc3e00fb03e0cfbf3e
noncomputable def c3960tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3960trl c3960trr
noncomputable def c3960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c3960tl c3960tr
noncomputable def c3960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c3960t⟩
theorem c3960tll_closed : every (GhostNGram.checkLocal c3960M c3960S 1) c3960tll.values = true := by
  decide +kernel
theorem c3960tlr_closed : every (GhostNGram.checkLocal c3960M c3960S 1) c3960tlr.values = true := by
  decide +kernel
theorem c3960tl_closed : every (GhostNGram.checkLocal c3960M c3960S 1) c3960tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c3960tll c3960tlr (by decide +kernel) c3960tll_closed c3960tlr_closed
theorem c3960trl_closed : every (GhostNGram.checkLocal c3960M c3960S 1) c3960trl.values = true := by
  decide +kernel
theorem c3960trr_closed : every (GhostNGram.checkLocal c3960M c3960S 1) c3960trr.values = true := by
  decide +kernel
theorem c3960tr_closed : every (GhostNGram.checkLocal c3960M c3960S 1) c3960tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3960trl c3960trr (by decide +kernel) c3960trl_closed c3960trr_closed
theorem c3960t_closed : every (GhostNGram.checkLocal c3960M c3960S 1) c3960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c3960tl c3960tr (by decide +kernel) c3960tl_closed c3960tr_closed
noncomputable def c3960 : VerifiedNonhalting4 := ⟨c3960M,
  GhostNGram.check_neverHalts c3960M c3960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3960t_closed)⟩
noncomputable def c3961M : Machine 4 := unpackMachine4 885459457
noncomputable def c3961t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cccf3f0c8332f0f80c1f037cfc00c0cfcc004c32
noncomputable def c3961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3961t⟩
theorem c3961t_closed : every (GhostNGram.checkLocal c3961M c3961S 1) c3961t.values = true := by
  decide +kernel
noncomputable def c3961 : VerifiedNonhalting4 := ⟨c3961M,
  GhostNGram.check_neverHalts c3961M c3961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3961t_closed)⟩
noncomputable def c3962M : Machine 4 := unpackMachine4 885467457
noncomputable def c3962tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbc0dc0c80c100c0cfcf3f30c1
noncomputable def c3962tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cfc3eccc8f32fcc8c33
noncomputable def c3962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3962tl c3962tr
noncomputable def c3962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3962t⟩
theorem c3962tl_closed : every (GhostNGram.checkLocal c3962M c3962S 1) c3962tl.values = true := by
  decide +kernel
theorem c3962tr_closed : every (GhostNGram.checkLocal c3962M c3962S 1) c3962tr.values = true := by
  decide +kernel
theorem c3962t_closed : every (GhostNGram.checkLocal c3962M c3962S 1) c3962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3962tl c3962tr (by decide +kernel) c3962tl_closed c3962tr_closed
noncomputable def c3962 : VerifiedNonhalting4 := ⟨c3962M,
  GhostNGram.check_neverHalts c3962M c3962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3962t_closed)⟩
noncomputable def c3963M : Machine 4 := unpackMachine4 885475457
noncomputable def c3963tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbc0d30c80c100c0cfcf3f30c1
noncomputable def c3963tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cfc3eccc8f32fccb033
noncomputable def c3963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3963tl c3963tr
noncomputable def c3963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3963t⟩
theorem c3963tl_closed : every (GhostNGram.checkLocal c3963M c3963S 1) c3963tl.values = true := by
  decide +kernel
theorem c3963tr_closed : every (GhostNGram.checkLocal c3963M c3963S 1) c3963tr.values = true := by
  decide +kernel
theorem c3963t_closed : every (GhostNGram.checkLocal c3963M c3963S 1) c3963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3963tl c3963tr (by decide +kernel) c3963tl_closed c3963tr_closed
noncomputable def c3963 : VerifiedNonhalting4 := ⟨c3963M,
  GhostNGram.check_neverHalts c3963M c3963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3963t_closed)⟩
noncomputable def c3964M : Machine 4 := unpackMachine4 885491457
noncomputable def c3964tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff07cc10f07f01f004f010304ffc03f0cfc30f003003c003c3cf0c01
noncomputable def c3964tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3fff8cf3fcfbc3e3cfbcfe00fbfcd0ccbf0df034f0df334c3e
noncomputable def c3964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c3964tl c3964tr
noncomputable def c3964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3964t⟩
theorem c3964tl_closed : every (GhostNGram.checkLocal c3964M c3964S 1) c3964tl.values = true := by
  decide +kernel
theorem c3964tr_closed : every (GhostNGram.checkLocal c3964M c3964S 1) c3964tr.values = true := by
  decide +kernel
theorem c3964t_closed : every (GhostNGram.checkLocal c3964M c3964S 1) c3964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c3964tl c3964tr (by decide +kernel) c3964tl_closed c3964tr_closed
noncomputable def c3964 : VerifiedNonhalting4 := ⟨c3964M,
  GhostNGram.check_neverHalts c3964M c3964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3964t_closed)⟩
noncomputable def c3965M : Machine 4 := unpackMachine4 885499457
noncomputable def c3965t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf330cfc330cc8032f0cbc3e30340c10037cfc00c0cfc0007c0d
noncomputable def c3965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3965t⟩
theorem c3965t_closed : every (GhostNGram.checkLocal c3965M c3965S 1) c3965t.values = true := by
  decide +kernel
noncomputable def c3965 : VerifiedNonhalting4 := ⟨c3965M,
  GhostNGram.check_neverHalts c3965M c3965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3965t_closed)⟩
noncomputable def c3966M : Machine 4 := unpackMachine4 885507457
noncomputable def c3966tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0dfc343c13037c0d33f0ffc00c00f003f00c1
noncomputable def c3966tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcff3ef3fbffe30fbc3eff3433200f8f3e
noncomputable def c3966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3966tl c3966tr
noncomputable def c3966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3966t⟩
theorem c3966tl_closed : every (GhostNGram.checkLocal c3966M c3966S 1) c3966tl.values = true := by
  decide +kernel
theorem c3966tr_closed : every (GhostNGram.checkLocal c3966M c3966S 1) c3966tr.values = true := by
  decide +kernel
theorem c3966t_closed : every (GhostNGram.checkLocal c3966M c3966S 1) c3966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3966tl c3966tr (by decide +kernel) c3966tl_closed c3966tr_closed
noncomputable def c3966 : VerifiedNonhalting4 := ⟨c3966M,
  GhostNGram.check_neverHalts c3966M c3966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3966t_closed)⟩
noncomputable def c3967M : Machine 4 := unpackMachine4 885531457
noncomputable def c3967t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ccc3ef0fbcfdf0f4cfd0cc80c1f3f3c0103f0030f0c3c3c33f0c3d
noncomputable def c3967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3967t⟩
theorem c3967t_closed : every (GhostNGram.checkLocal c3967M c3967S 1) c3967t.values = true := by
  decide +kernel
noncomputable def c3967 : VerifiedNonhalting4 := ⟨c3967M,
  GhostNGram.check_neverHalts c3967M c3967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3967t_closed)⟩
noncomputable def c3968M : Machine 4 := unpackMachine4 885539457
noncomputable def c3968t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f8cf3f0f433230fbc010304cfc00c00fcf3f0c3d
noncomputable def c3968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3968t⟩
theorem c3968t_closed : every (GhostNGram.checkLocal c3968M c3968S 1) c3968t.values = true := by
  decide +kernel
noncomputable def c3968 : VerifiedNonhalting4 := ⟨c3968M,
  GhostNGram.check_neverHalts c3968M c3968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3968t_closed)⟩
noncomputable def c3969M : Machine 4 := unpackMachine4 885547457
noncomputable def c3969t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc332f0fbc330307c3d00c0cfcf3f3c32
noncomputable def c3969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3969t⟩
theorem c3969t_closed : every (GhostNGram.checkLocal c3969M c3969S 1) c3969t.values = true := by
  decide +kernel
noncomputable def c3969 : VerifiedNonhalting4 := ⟨c3969M,
  GhostNGram.check_neverHalts c3969M c3969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3969t_closed)⟩
noncomputable def c3970M : Machine 4 := unpackMachine4 885555457
noncomputable def c3970t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc332f0fbc330307c3d00c0cfcf3f3c32
noncomputable def c3970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3970t⟩
theorem c3970t_closed : every (GhostNGram.checkLocal c3970M c3970S 1) c3970t.values = true := by
  decide +kernel
noncomputable def c3970 : VerifiedNonhalting4 := ⟨c3970M,
  GhostNGram.check_neverHalts c3970M c3970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3970t_closed)⟩
noncomputable def c3971M : Machine 4 := unpackMachine4 885571457
noncomputable def c3971t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30ccbc3e030403033f3c3d
noncomputable def c3971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3971t⟩
theorem c3971t_closed : every (GhostNGram.checkLocal c3971M c3971S 1) c3971t.values = true := by
  decide +kernel
noncomputable def c3971 : VerifiedNonhalting4 := ⟨c3971M,
  GhostNGram.check_neverHalts c3971M c3971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3971t_closed)⟩
noncomputable def c3972M : Machine 4 := unpackMachine4 885579457
noncomputable def c3972tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f40c100c0cfc3ff03c1
noncomputable def c3972tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcfffe33cfc3e3ff7ffd0ccbcfe
noncomputable def c3972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3972tl c3972tr
noncomputable def c3972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3972t⟩
theorem c3972tl_closed : every (GhostNGram.checkLocal c3972M c3972S 1) c3972tl.values = true := by
  decide +kernel
theorem c3972tr_closed : every (GhostNGram.checkLocal c3972M c3972S 1) c3972tr.values = true := by
  decide +kernel
theorem c3972t_closed : every (GhostNGram.checkLocal c3972M c3972S 1) c3972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3972tl c3972tr (by decide +kernel) c3972tl_closed c3972tr_closed
noncomputable def c3972 : VerifiedNonhalting4 := ⟨c3972M,
  GhostNGram.check_neverHalts c3972M c3972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3972t_closed)⟩
noncomputable def c3973M : Machine 4 := unpackMachine4 885587457
noncomputable def c3973tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f43c1f0f4cfd0ff0ffc00c03f033f00c1
noncomputable def c3973tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccffefff8cf333fbcfefff4332f0f83fe
noncomputable def c3973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3973tl c3973tr
noncomputable def c3973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3973t⟩
theorem c3973tl_closed : every (GhostNGram.checkLocal c3973M c3973S 1) c3973tl.values = true := by
  decide +kernel
theorem c3973tr_closed : every (GhostNGram.checkLocal c3973M c3973S 1) c3973tr.values = true := by
  decide +kernel
theorem c3973t_closed : every (GhostNGram.checkLocal c3973M c3973S 1) c3973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3973tl c3973tr (by decide +kernel) c3973tl_closed c3973tr_closed
noncomputable def c3973 : VerifiedNonhalting4 := ⟨c3973M,
  GhostNGram.check_neverHalts c3973M c3973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3973t_closed)⟩
noncomputable def c3974M : Machine 4 := unpackMachine4 885443477
noncomputable def c3974t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0f8cf3030403033f0332
noncomputable def c3974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3974t⟩
theorem c3974t_closed : every (GhostNGram.checkLocal c3974M c3974S 1) c3974t.values = true := by
  decide +kernel
noncomputable def c3974 : VerifiedNonhalting4 := ⟨c3974M,
  GhostNGram.check_neverHalts c3974M c3974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3974t_closed)⟩
noncomputable def c3975M : Machine 4 := unpackMachine4 2165443497
noncomputable def c3975tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xc2d20000e0800a8071e6149d20000e0800071e32010570000e3c0000000320101f6000f98778b806ddcc3ef038f2ef0003800ddccbef0000163000000001803ef00000600000478f18000003e3ea70003f1eddcc
noncomputable def c3975tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xde2e01c67cc07dc78fc37002a01f30fc07d8000c37000e000e64c003f1e3993c5f6000f0dd6938000483000e01f1fb8e938000483c5e6000db180003c6438201e60001a38079c78f68e000038f1f5b7858000483
noncomputable def c3975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c3975tl c3975tr
noncomputable def c3975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x38f003e00718f1fc78c0018000), (unpackWindows 13 3 5 0x62fb01f77de0fbc6f17002bbc2f0b4a4e95a4e749c0038000), c3975t⟩
theorem c3975tl_closed : every (GhostNGram.checkLocal c3975M c3975S 2) c3975tl.values = true := by
  decide +kernel
theorem c3975tr_closed : every (GhostNGram.checkLocal c3975M c3975S 2) c3975tr.values = true := by
  decide +kernel
theorem c3975t_closed : every (GhostNGram.checkLocal c3975M c3975S 2) c3975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c3975tl c3975tr (by decide +kernel) c3975tl_closed c3975tr_closed
noncomputable def c3975 : VerifiedNonhalting4 := ⟨c3975M,
  GhostNGram.check_neverHalts c3975M c3975S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3975t_closed)⟩
noncomputable def c3976M : Machine 4 := unpackMachine4 3445443497
noncomputable def c3976t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfc0f0ccbc3ef0cc0c130cbcfc00c0cfcc007c32
noncomputable def c3976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3976t⟩
theorem c3976t_closed : every (GhostNGram.checkLocal c3976M c3976S 1) c3976t.values = true := by
  decide +kernel
noncomputable def c3976 : VerifiedNonhalting4 := ⟨c3976M,
  GhostNGram.check_neverHalts c3976M c3976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3976t_closed)⟩
noncomputable def c3977M : Machine 4 := unpackMachine4 4725443497
noncomputable def c3977tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccb032f0c80c100c0cfcf3f30c1
noncomputable def c3977tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf3f3ccc333ccbf32f0fbc33
noncomputable def c3977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3977tl c3977tr
noncomputable def c3977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3977t⟩
theorem c3977tl_closed : every (GhostNGram.checkLocal c3977M c3977S 1) c3977tl.values = true := by
  decide +kernel
theorem c3977tr_closed : every (GhostNGram.checkLocal c3977M c3977S 1) c3977tr.values = true := by
  decide +kernel
theorem c3977t_closed : every (GhostNGram.checkLocal c3977M c3977S 1) c3977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3977tl c3977tr (by decide +kernel) c3977tl_closed c3977tr_closed
noncomputable def c3977 : VerifiedNonhalting4 := ⟨c3977M,
  GhostNGram.check_neverHalts c3977M c3977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3977t_closed)⟩
noncomputable def c3978M : Machine 4 := unpackMachine4 11125443497
noncomputable def c3978tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0f83c10cc803e33f0ffc00c00f003f00c1
noncomputable def c3978tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f3c3ff0f33ccff3fcfbcfefff8c0f
noncomputable def c3978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c3978tl c3978tr
noncomputable def c3978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3978t⟩
theorem c3978tl_closed : every (GhostNGram.checkLocal c3978M c3978S 1) c3978tl.values = true := by
  decide +kernel
theorem c3978tr_closed : every (GhostNGram.checkLocal c3978M c3978S 1) c3978tr.values = true := by
  decide +kernel
theorem c3978t_closed : every (GhostNGram.checkLocal c3978M c3978S 1) c3978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c3978tl c3978tr (by decide +kernel) c3978tl_closed c3978tr_closed
noncomputable def c3978 : VerifiedNonhalting4 := ⟨c3978M,
  GhostNGram.check_neverHalts c3978M c3978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3978t_closed)⟩
noncomputable def c3979M : Machine 4 := unpackMachine4 16245443497
noncomputable def c3979t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f30fbc3e33cfc010304cfc00c00fcf3f0332
noncomputable def c3979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3979t⟩
theorem c3979t_closed : every (GhostNGram.checkLocal c3979M c3979S 1) c3979t.values = true := by
  decide +kernel
noncomputable def c3979 : VerifiedNonhalting4 := ⟨c3979M,
  GhostNGram.check_neverHalts c3979M c3979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3979t_closed)⟩
noncomputable def c3980M : Machine 4 := unpackMachine4 23925443497
noncomputable def c3980tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f83c10ccbc3e0ff0ffc00c03f033f00c1
noncomputable def c3980tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff33ccff30ff8ffefffbc3f
noncomputable def c3980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c3980tl c3980tr
noncomputable def c3980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3980t⟩
theorem c3980tl_closed : every (GhostNGram.checkLocal c3980M c3980S 1) c3980tl.values = true := by
  decide +kernel
theorem c3980tr_closed : every (GhostNGram.checkLocal c3980M c3980S 1) c3980tr.values = true := by
  decide +kernel
theorem c3980t_closed : every (GhostNGram.checkLocal c3980M c3980S 1) c3980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c3980tl c3980tr (by decide +kernel) c3980tl_closed c3980tr_closed
noncomputable def c3980 : VerifiedNonhalting4 := ⟨c3980M,
  GhostNGram.check_neverHalts c3980M c3980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3980t_closed)⟩
noncomputable def c3981M : Machine 4 := unpackMachine4 885443537
noncomputable def c3981t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fcfcfe0ccbc3efff8ffc0304cfc00c03f00ff03c1
noncomputable def c3981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3981t⟩
theorem c3981t_closed : every (GhostNGram.checkLocal c3981M c3981S 1) c3981t.values = true := by
  decide +kernel
noncomputable def c3981 : VerifiedNonhalting4 := ⟨c3981M,
  GhostNGram.check_neverHalts c3981M c3981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3981t_closed)⟩
noncomputable def c3982M : Machine 4 := unpackMachine4 885451557
noncomputable def c3982t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff3f3f8332f0fbffe0f04ffc0304cfc00c00fc0ff03cd
noncomputable def c3982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3982t⟩
theorem c3982t_closed : every (GhostNGram.checkLocal c3982M c3982S 1) c3982t.values = true := by
  decide +kernel
noncomputable def c3982 : VerifiedNonhalting4 := ⟨c3982M,
  GhostNGram.check_neverHalts c3982M c3982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3982t_closed)⟩
noncomputable def c3983M : Machine 4 := unpackMachine4 885459557
noncomputable def c3983tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf34fcd03370cd0f340c1c307cfc00c0cfc000400d
noncomputable def c3983tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3f0f8c33f0cf3323ccbc3200cb0320ccbf32
noncomputable def c3983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c3983tl c3983tr
noncomputable def c3983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3983t⟩
theorem c3983tl_closed : every (GhostNGram.checkLocal c3983M c3983S 1) c3983tl.values = true := by
  decide +kernel
theorem c3983tr_closed : every (GhostNGram.checkLocal c3983M c3983S 1) c3983tr.values = true := by
  decide +kernel
theorem c3983t_closed : every (GhostNGram.checkLocal c3983M c3983S 1) c3983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c3983tl c3983tr (by decide +kernel) c3983tl_closed c3983tr_closed
noncomputable def c3983 : VerifiedNonhalting4 := ⟨c3983M,
  GhostNGram.check_neverHalts c3983M c3983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3983t_closed)⟩
noncomputable def c3984M : Machine 4 := unpackMachine4 885467557
noncomputable def c3984t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3fff8cf3f3fbc3e03f83fe0f340c10f04cfc00c03f03ff0332
noncomputable def c3984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3984t⟩
theorem c3984t_closed : every (GhostNGram.checkLocal c3984M c3984S 1) c3984t.values = true := by
  decide +kernel
noncomputable def c3984 : VerifiedNonhalting4 := ⟨c3984M,
  GhostNGram.check_neverHalts c3984M c3984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3984t_closed)⟩
noncomputable def c3985M : Machine 4 := unpackMachine4 885491557
noncomputable def c3985t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fcfcfef0fbf3efff80c10f34cfc00c03303ff0332
noncomputable def c3985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3985t⟩
theorem c3985t_closed : every (GhostNGram.checkLocal c3985M c3985S 1) c3985t.values = true := by
  decide +kernel
noncomputable def c3985 : VerifiedNonhalting4 := ⟨c3985M,
  GhostNGram.check_neverHalts c3985M c3985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3985t_closed)⟩
noncomputable def c3986M : Machine 4 := unpackMachine4 885507557
noncomputable def c3986t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcfc3ef3fbffe03043cd00c0cfc3ff0332
noncomputable def c3986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3986t⟩
theorem c3986t_closed : every (GhostNGram.checkLocal c3986M c3986S 1) c3986t.values = true := by
  decide +kernel
noncomputable def c3986 : VerifiedNonhalting4 := ⟨c3986M,
  GhostNGram.check_neverHalts c3986M c3986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3986t_closed)⟩
noncomputable def c3987M : Machine 4 := unpackMachine4 885531557
noncomputable def c3987t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30ccbc3e030403033f03fd
noncomputable def c3987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3987t⟩
theorem c3987t_closed : every (GhostNGram.checkLocal c3987M c3987S 1) c3987t.values = true := by
  decide +kernel
noncomputable def c3987 : VerifiedNonhalting4 := ⟨c3987M,
  GhostNGram.check_neverHalts c3987M c3987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3987t_closed)⟩
noncomputable def c3988M : Machine 4 := unpackMachine4 885539557
noncomputable def c3988tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d33f7c0103043c1f3f0ffc00c00fc33f3ffc
noncomputable def c3988tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcfcfefff8cf30cc8c3e0ff4ffdfff7c3e
noncomputable def c3988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3988tl c3988tr
noncomputable def c3988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3988t⟩
theorem c3988tl_closed : every (GhostNGram.checkLocal c3988M c3988S 1) c3988tl.values = true := by
  decide +kernel
theorem c3988tr_closed : every (GhostNGram.checkLocal c3988M c3988S 1) c3988tr.values = true := by
  decide +kernel
theorem c3988t_closed : every (GhostNGram.checkLocal c3988M c3988S 1) c3988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3988tl c3988tr (by decide +kernel) c3988tl_closed c3988tr_closed
noncomputable def c3988 : VerifiedNonhalting4 := ⟨c3988M,
  GhostNGram.check_neverHalts c3988M c3988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3988t_closed)⟩
noncomputable def c3989M : Machine 4 := unpackMachine4 885547557
noncomputable def c3989t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3fff8cf3f3fbc3e33f8ffe0ff40c10f043fc00c0cfc3ff0332
noncomputable def c3989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3989t⟩
theorem c3989t_closed : every (GhostNGram.checkLocal c3989M c3989S 1) c3989t.values = true := by
  decide +kernel
noncomputable def c3989 : VerifiedNonhalting4 := ⟨c3989M,
  GhostNGram.check_neverHalts c3989M c3989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3989t_closed)⟩
noncomputable def c3990M : Machine 4 := unpackMachine4 885571557
noncomputable def c3990t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fcfcfe0ccbc3efff80c10f04cfc00c03f03ff03fd
noncomputable def c3990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3990t⟩
theorem c3990t_closed : every (GhostNGram.checkLocal c3990M c3990S 1) c3990t.values = true := by
  decide +kernel
noncomputable def c3990 : VerifiedNonhalting4 := ⟨c3990M,
  GhostNGram.check_neverHalts c3990M c3990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3990t_closed)⟩
noncomputable def c3991M : Machine 4 := unpackMachine4 885579557
noncomputable def c3991t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff3f0fbcfefff83c10ff4ffc00c0cfc0304332
noncomputable def c3991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3991t⟩
theorem c3991t_closed : every (GhostNGram.checkLocal c3991M c3991S 1) c3991t.values = true := by
  decide +kernel
noncomputable def c3991 : VerifiedNonhalting4 := ⟨c3991M,
  GhostNGram.check_neverHalts c3991M c3991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3991t_closed)⟩
noncomputable def c3992M : Machine 4 := unpackMachine4 885595557
noncomputable def c3992t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcccf30fccffe33fbcfefff83320f043fd3ff003033f03fc0307c3e
noncomputable def c3992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3992t⟩
theorem c3992t_closed : every (GhostNGram.checkLocal c3992M c3992S 1) c3992t.values = true := by
  decide +kernel
noncomputable def c3992 : VerifiedNonhalting4 := ⟨c3992M,
  GhostNGram.check_neverHalts c3992M c3992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3992t_closed)⟩
noncomputable def c3993M : Machine 4 := unpackMachine4 885443577
noncomputable def c3993t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fcc3fef0fbcfefff80c10f04cfc00c03f03ff0332
noncomputable def c3993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3993t⟩
theorem c3993t_closed : every (GhostNGram.checkLocal c3993M c3993S 1) c3993t.values = true := by
  decide +kernel
noncomputable def c3993 : VerifiedNonhalting4 := ⟨c3993M,
  GhostNGram.check_neverHalts c3993M c3993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3993t_closed)⟩
noncomputable def c3994M : Machine 4 := unpackMachine4 2165443597
noncomputable def c3994t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c3f33fcfffef3f8ffe33cfc3e03043320ff003003f0cfc3ff0cfe
noncomputable def c3994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3994t⟩
theorem c3994t_closed : every (GhostNGram.checkLocal c3994M c3994S 1) c3994t.values = true := by
  decide +kernel
noncomputable def c3994 : VerifiedNonhalting4 := ⟨c3994M,
  GhostNGram.check_neverHalts c3994M c3994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3994t_closed)⟩
noncomputable def c3995M : Machine 4 := unpackMachine4 4725443597
noncomputable def c3995t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf33ccff30ff80fef3fbffe0cc80c10f04cfc00c03f03ff3c3e
noncomputable def c3995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3995t⟩
theorem c3995t_closed : every (GhostNGram.checkLocal c3995M c3995S 1) c3995t.values = true := by
  decide +kernel
noncomputable def c3995 : VerifiedNonhalting4 := ⟨c3995M,
  GhostNGram.check_neverHalts c3995M c3995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3995t_closed)⟩
noncomputable def c3996M : Machine 4 := unpackMachine4 8565443597
noncomputable def c3996t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff30f3fffefcfbcfe33cc0c10cc8cfc00c03303ff3c3e
noncomputable def c3996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3996t⟩
theorem c3996t_closed : every (GhostNGram.checkLocal c3996M c3996S 1) c3996t.values = true := by
  decide +kernel
noncomputable def c3996 : VerifiedNonhalting4 := ⟨c3996M,
  GhostNGram.check_neverHalts c3996M c3996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3996t_closed)⟩
noncomputable def c3997M : Machine 4 := unpackMachine4 11125443597
noncomputable def c3997t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff30f3fcfefff8cf3030433200c0cfc3ff3c3e
noncomputable def c3997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3997t⟩
theorem c3997t_closed : every (GhostNGram.checkLocal c3997M c3997S 1) c3997t.values = true := by
  decide +kernel
noncomputable def c3997 : VerifiedNonhalting4 := ⟨c3997M,
  GhostNGram.check_neverHalts c3997M c3997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3997t_closed)⟩
noncomputable def c3998M : Machine 4 := unpackMachine4 14965443597
noncomputable def c3998t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3fff0f8cf3030403033f0332
noncomputable def c3998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3998t⟩
theorem c3998t_closed : every (GhostNGram.checkLocal c3998M c3998S 1) c3998t.values = true := by
  decide +kernel
noncomputable def c3998 : VerifiedNonhalting4 := ⟨c3998M,
  GhostNGram.check_neverHalts c3998M c3998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3998t_closed)⟩
noncomputable def c3999M : Machine 4 := unpackMachine4 21365443597
noncomputable def c3999t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff30fffffef0fbcfe33cc0c10f04cfc00c03f03ff0332
noncomputable def c3999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3999t⟩
theorem c3999t_closed : every (GhostNGram.checkLocal c3999M c3999S 1) c3999t.values = true := by
  decide +kernel
noncomputable def c3999 : VerifiedNonhalting4 := ⟨c3999M,
  GhostNGram.check_neverHalts c3999M c3999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3999t_closed)⟩
noncomputable def c4000M : Machine 4 := unpackMachine4 22645443597
noncomputable def c4000t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcc3fff3fbffe33cc3c10cc8ffc00c0cfc0307c3e
noncomputable def c4000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4000t⟩
theorem c4000t_closed : every (GhostNGram.checkLocal c4000M c4000S 1) c4000t.values = true := by
  decide +kernel
noncomputable def c4000 : VerifiedNonhalting4 := ⟨c4000M,
  GhostNGram.check_neverHalts c4000M c4000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4000t_closed)⟩
noncomputable def c4001M : Machine 4 := unpackMachine4 23925443597
noncomputable def c4001tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc83c10cc8ffc00c03f033f00c1
noncomputable def c4001tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffccf3f3f83fefff8ff3
noncomputable def c4001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c4001tl c4001tr
noncomputable def c4001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4001t⟩
theorem c4001tl_closed : every (GhostNGram.checkLocal c4001M c4001S 1) c4001tl.values = true := by
  decide +kernel
theorem c4001tr_closed : every (GhostNGram.checkLocal c4001M c4001S 1) c4001tr.values = true := by
  decide +kernel
theorem c4001t_closed : every (GhostNGram.checkLocal c4001M c4001S 1) c4001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c4001tl c4001tr (by decide +kernel) c4001tl_closed c4001tr_closed
noncomputable def c4001 : VerifiedNonhalting4 := ⟨c4001M,
  GhostNGram.check_neverHalts c4001M c4001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4001t_closed)⟩
noncomputable def c4002M : Machine 4 := unpackMachine4 888651237
noncomputable def c4002t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cff32ccc8f32f0f8ccdf3340c100c300cc304332
noncomputable def c4002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4002t⟩
theorem c4002t_closed : every (GhostNGram.checkLocal c4002M c4002S 1) c4002t.values = true := by
  decide +kernel
noncomputable def c4002 : VerifiedNonhalting4 := ⟨c4002M,
  GhostNGram.check_neverHalts c4002M c4002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4002t_closed)⟩
noncomputable def c4003M : Machine 4 := unpackMachine4 888651257
noncomputable def c4003tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30323337ccd00c80c100c300c00070c1
noncomputable def c4003tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cfc3333cff320ccb3323ccbc3e
noncomputable def c4003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4003tl c4003tr
noncomputable def c4003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4003t⟩
theorem c4003tl_closed : every (GhostNGram.checkLocal c4003M c4003S 1) c4003tl.values = true := by
  decide +kernel
theorem c4003tr_closed : every (GhostNGram.checkLocal c4003M c4003S 1) c4003tr.values = true := by
  decide +kernel
theorem c4003t_closed : every (GhostNGram.checkLocal c4003M c4003S 1) c4003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4003tl c4003tr (by decide +kernel) c4003tl_closed c4003tr_closed
noncomputable def c4003 : VerifiedNonhalting4 := ⟨c4003M,
  GhostNGram.check_neverHalts c4003M c4003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4003t_closed)⟩
noncomputable def c4004M : Machine 4 := unpackMachine4 888651277
noncomputable def c4004tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbccd00cb0c100c300c0304ccd
noncomputable def c4004tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cfc3eccc8f32fcc8c33
noncomputable def c4004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4004tl c4004tr
noncomputable def c4004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4004t⟩
theorem c4004tl_closed : every (GhostNGram.checkLocal c4004M c4004S 1) c4004tl.values = true := by
  decide +kernel
theorem c4004tr_closed : every (GhostNGram.checkLocal c4004M c4004S 1) c4004tr.values = true := by
  decide +kernel
theorem c4004t_closed : every (GhostNGram.checkLocal c4004M c4004S 1) c4004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4004tl c4004tr (by decide +kernel) c4004tl_closed c4004tr_closed
noncomputable def c4004 : VerifiedNonhalting4 := ⟨c4004M,
  GhostNGram.check_neverHalts c4004M c4004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4004t_closed)⟩
noncomputable def c4005M : Machine 4 := unpackMachine4 888651297
noncomputable def c4005tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbccd30cb0c100c300c0304ccd
noncomputable def c4005tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cfc3eccc8f32fcc8033
noncomputable def c4005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4005tl c4005tr
noncomputable def c4005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4005t⟩
theorem c4005tl_closed : every (GhostNGram.checkLocal c4005M c4005S 1) c4005tl.values = true := by
  decide +kernel
theorem c4005tr_closed : every (GhostNGram.checkLocal c4005M c4005S 1) c4005tr.values = true := by
  decide +kernel
theorem c4005t_closed : every (GhostNGram.checkLocal c4005M c4005S 1) c4005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4005tl c4005tr (by decide +kernel) c4005tl_closed c4005tr_closed
noncomputable def c4005 : VerifiedNonhalting4 := ⟨c4005M,
  GhostNGram.check_neverHalts c4005M c4005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4005t_closed)⟩
noncomputable def c4006M : Machine 4 := unpackMachine4 888651337
noncomputable def c4006t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ccccd0ccbc3ec0300c100c0c3000300cd
noncomputable def c4006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4006t⟩
theorem c4006t_closed : every (GhostNGram.checkLocal c4006M c4006S 1) c4006t.values = true := by
  decide +kernel
noncomputable def c4006 : VerifiedNonhalting4 := ⟨c4006M,
  GhostNGram.check_neverHalts c4006M c4006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4006t_closed)⟩
noncomputable def c4007M : Machine 4 := unpackMachine4 888651357
noncomputable def c4007t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30cc803ef0f80c100c300c3004ccd
noncomputable def c4007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4007t⟩
theorem c4007t_closed : every (GhostNGram.checkLocal c4007M c4007S 1) c4007t.values = true := by
  decide +kernel
noncomputable def c4007 : VerifiedNonhalting4 := ⟨c4007M,
  GhostNGram.check_neverHalts c4007M c4007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4007t_closed)⟩
noncomputable def c4008M : Machine 4 := unpackMachine4 888651377
noncomputable def c4008t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3333cfc320ccbc3e3337ccd00c300c0304c32
noncomputable def c4008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4008t⟩
theorem c4008t_closed : every (GhostNGram.checkLocal c4008M c4008S 1) c4008t.values = true := by
  decide +kernel
noncomputable def c4008 : VerifiedNonhalting4 := ⟨c4008M,
  GhostNGram.check_neverHalts c4008M c4008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4008t_closed)⟩
noncomputable def c4009M : Machine 4 := unpackMachine4 888651397
noncomputable def c4009t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3333cc332f0f8c333337ccd00c300c0307c32
noncomputable def c4009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4009t⟩
theorem c4009t_closed : every (GhostNGram.checkLocal c4009M c4009S 1) c4009t.values = true := by
  decide +kernel
noncomputable def c4009 : VerifiedNonhalting4 := ⟨c4009M,
  GhostNGram.check_neverHalts c4009M c4009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4009t_closed)⟩
noncomputable def c4010M : Machine 4 := unpackMachine4 888651437
noncomputable def c4010tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370c1033703c00c0c3000f00c1
noncomputable def c4010tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3e33ccf32f334332cccbf32
noncomputable def c4010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4010tl c4010tr
noncomputable def c4010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4010t⟩
theorem c4010tl_closed : every (GhostNGram.checkLocal c4010M c4010S 1) c4010tl.values = true := by
  decide +kernel
theorem c4010tr_closed : every (GhostNGram.checkLocal c4010M c4010S 1) c4010tr.values = true := by
  decide +kernel
theorem c4010t_closed : every (GhostNGram.checkLocal c4010M c4010S 1) c4010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4010tl c4010tr (by decide +kernel) c4010tl_closed c4010tr_closed
noncomputable def c4010 : VerifiedNonhalting4 := ⟨c4010M,
  GhostNGram.check_neverHalts c4010M c4010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4010t_closed)⟩
noncomputable def c4011M : Machine 4 := unpackMachine4 888651457
noncomputable def c4011tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc334ccdf3070c133040cd3c0733c300703c00c003c0cf00c1
noncomputable def c4011tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3ccf3e0cfb33efcf803ec0f8f320ccb332fccbc3e
noncomputable def c4011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c4011tl c4011tr
noncomputable def c4011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c4011t⟩
theorem c4011tl_closed : every (GhostNGram.checkLocal c4011M c4011S 1) c4011tl.values = true := by
  decide +kernel
theorem c4011tr_closed : every (GhostNGram.checkLocal c4011M c4011S 1) c4011tr.values = true := by
  decide +kernel
theorem c4011t_closed : every (GhostNGram.checkLocal c4011M c4011S 1) c4011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c4011tl c4011tr (by decide +kernel) c4011tl_closed c4011tr_closed
noncomputable def c4011 : VerifiedNonhalting4 := ⟨c4011M,
  GhostNGram.check_neverHalts c4011M c4011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4011t_closed)⟩
noncomputable def c4012M : Machine 4 := unpackMachine4 888651477
noncomputable def c4012t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc3333cff32ccc8f32f0fbc32f334c32c304030c0f00c13334332
noncomputable def c4012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4012t⟩
theorem c4012t_closed : every (GhostNGram.checkLocal c4012M c4012S 1) c4012t.values = true := by
  decide +kernel
noncomputable def c4012 : VerifiedNonhalting4 := ⟨c4012M,
  GhostNGram.check_neverHalts c4012M c4012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4012t_closed)⟩
noncomputable def c4013M : Machine 4 := unpackMachine4 888651497
noncomputable def c4013t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc3333cfc3e3ccbf3230cc332f337c32c304030c0f00c13337332
noncomputable def c4013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4013t⟩
theorem c4013t_closed : every (GhostNGram.checkLocal c4013M c4013S 1) c4013t.values = true := by
  decide +kernel
noncomputable def c4013 : VerifiedNonhalting4 := ⟨c4013M,
  GhostNGram.check_neverHalts c4013M c4013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4013t_closed)⟩
noncomputable def c4014M : Machine 4 := unpackMachine4 888651537
noncomputable def c4014tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3070fc0ff33fc3fc303c00c0cf00fc00fc
noncomputable def c4014tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3f3fbffe33cc33233343cd3f37c3e
noncomputable def c4014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c4014tl c4014tr
noncomputable def c4014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4014t⟩
theorem c4014tl_closed : every (GhostNGram.checkLocal c4014M c4014S 1) c4014tl.values = true := by
  decide +kernel
theorem c4014tr_closed : every (GhostNGram.checkLocal c4014M c4014S 1) c4014tr.values = true := by
  decide +kernel
theorem c4014t_closed : every (GhostNGram.checkLocal c4014M c4014S 1) c4014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c4014tl c4014tr (by decide +kernel) c4014tl_closed c4014tr_closed
noncomputable def c4014 : VerifiedNonhalting4 := ⟨c4014M,
  GhostNGram.check_neverHalts c4014M c4014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4014t_closed)⟩
noncomputable def c4015M : Machine 4 := unpackMachine4 888651557
noncomputable def c4015t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3e33cc332f0f833e0304cc100c303cccf0ccd
noncomputable def c4015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4015t⟩
theorem c4015t_closed : every (GhostNGram.checkLocal c4015M c4015S 1) c4015t.values = true := by
  decide +kernel
noncomputable def c4015 : VerifiedNonhalting4 := ⟨c4015M,
  GhostNGram.check_neverHalts c4015M c4015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4015t_closed)⟩
noncomputable def c4016M : Machine 4 := unpackMachine4 888651597
noncomputable def c4016t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30ccbc3e0304030c0f0ccd
noncomputable def c4016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4016t⟩
theorem c4016t_closed : every (GhostNGram.checkLocal c4016M c4016S 1) c4016t.values = true := by
  decide +kernel
noncomputable def c4016 : VerifiedNonhalting4 := ⟨c4016M,
  GhostNGram.check_neverHalts c4016M c4016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4016t_closed)⟩
noncomputable def c4017M : Machine 4 := unpackMachine4 888659217
noncomputable def c4017tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30323337ccd00cb0c100c0001030700d
noncomputable def c4017tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cfc3333cff320ccb3323ccbc3e
noncomputable def c4017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4017tl c4017tr
noncomputable def c4017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4017t⟩
theorem c4017tl_closed : every (GhostNGram.checkLocal c4017M c4017S 1) c4017tl.values = true := by
  decide +kernel
theorem c4017tr_closed : every (GhostNGram.checkLocal c4017M c4017S 1) c4017tr.values = true := by
  decide +kernel
theorem c4017t_closed : every (GhostNGram.checkLocal c4017M c4017S 1) c4017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4017tl c4017tr (by decide +kernel) c4017tl_closed c4017tr_closed
noncomputable def c4017 : VerifiedNonhalting4 := ⟨c4017M,
  GhostNGram.check_neverHalts c4017M c4017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4017t_closed)⟩
noncomputable def c4018M : Machine 4 := unpackMachine4 888667217
noncomputable def c4018t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3e33cfc3e0cfb33e333433200c00c1330703e
noncomputable def c4018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4018t⟩
theorem c4018t_closed : every (GhostNGram.checkLocal c4018M c4018S 1) c4018t.values = true := by
  decide +kernel
noncomputable def c4018 : VerifiedNonhalting4 := ⟨c4018M,
  GhostNGram.check_neverHalts c4018M c4018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4018t_closed)⟩
noncomputable def c4019M : Machine 4 := unpackMachine4 2168675217
noncomputable def c4019t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3c03fc3e3ccbf3233cfccd0ccb0c100c00c13337332
noncomputable def c4019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4019t⟩
theorem c4019t_closed : every (GhostNGram.checkLocal c4019M c4019S 1) c4019t.values = true := by
  decide +kernel
noncomputable def c4019 : VerifiedNonhalting4 := ⟨c4019M,
  GhostNGram.check_neverHalts c4019M c4019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4019t_closed)⟩
noncomputable def c4020M : Machine 4 := unpackMachine4 8568675217
noncomputable def c4020t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03fc3e33cc00f0334ccd00c0c300304332
noncomputable def c4020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4020t⟩
theorem c4020t_closed : every (GhostNGram.checkLocal c4020M c4020S 1) c4020t.values = true := by
  decide +kernel
noncomputable def c4020 : VerifiedNonhalting4 := ⟨c4020M,
  GhostNGram.check_neverHalts c4020M c4020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4020t_closed)⟩
noncomputable def c4021M : Machine 4 := unpackMachine4 14968675217
noncomputable def c4021tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370cd33370c100c0c3003040cd
noncomputable def c4021tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffcf300ffc3eccc8f32fcc8cf3
noncomputable def c4021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4021tl c4021tr
noncomputable def c4021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4021t⟩
theorem c4021tl_closed : every (GhostNGram.checkLocal c4021M c4021S 1) c4021tl.values = true := by
  decide +kernel
theorem c4021tr_closed : every (GhostNGram.checkLocal c4021M c4021S 1) c4021tr.values = true := by
  decide +kernel
theorem c4021t_closed : every (GhostNGram.checkLocal c4021M c4021S 1) c4021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4021tl c4021tr (by decide +kernel) c4021tl_closed c4021tr_closed
noncomputable def c4021 : VerifiedNonhalting4 := ⟨c4021M,
  GhostNGram.check_neverHalts c4021M c4021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4021t_closed)⟩
noncomputable def c4022M : Machine 4 := unpackMachine4 21368675217
noncomputable def c4022tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc8ccd0f34fcd3fc00c100c0cf00fc03c1
noncomputable def c4022tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffcff3f3fbffe33cf03f
noncomputable def c4022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c4022tl c4022tr
noncomputable def c4022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4022t⟩
theorem c4022tl_closed : every (GhostNGram.checkLocal c4022M c4022S 1) c4022tl.values = true := by
  decide +kernel
theorem c4022tr_closed : every (GhostNGram.checkLocal c4022M c4022S 1) c4022tr.values = true := by
  decide +kernel
theorem c4022t_closed : every (GhostNGram.checkLocal c4022M c4022S 1) c4022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c4022tl c4022tr (by decide +kernel) c4022tl_closed c4022tr_closed
noncomputable def c4022 : VerifiedNonhalting4 := ⟨c4022M,
  GhostNGram.check_neverHalts c4022M c4022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4022t_closed)⟩
noncomputable def c4023M : Machine 4 := unpackMachine4 888691237
noncomputable def c4023t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff3f3f8332f0fbffe33340c10f043f000c00f00c30fcd
noncomputable def c4023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4023t⟩
theorem c4023t_closed : every (GhostNGram.checkLocal c4023M c4023S 1) c4023t.values = true := by
  decide +kernel
noncomputable def c4023 : VerifiedNonhalting4 := ⟨c4023M,
  GhostNGram.check_neverHalts c4023M c4023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4023t_closed)⟩
noncomputable def c4024M : Machine 4 := unpackMachine4 888691257
noncomputable def c4024t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30ccbc3e03040300c30ccd
noncomputable def c4024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4024t⟩
theorem c4024t_closed : every (GhostNGram.checkLocal c4024M c4024S 1) c4024t.values = true := by
  decide +kernel
noncomputable def c4024 : VerifiedNonhalting4 := ⟨c4024M,
  GhostNGram.check_neverHalts c4024M c4024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4024t_closed)⟩
noncomputable def c4025M : Machine 4 := unpackMachine4 888691297
noncomputable def c4025t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf333ccf3e30fbc3efcf80cd333430c00c03300304332
noncomputable def c4025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4025t⟩
theorem c4025t_closed : every (GhostNGram.checkLocal c4025M c4025S 1) c4025t.values = true := by
  decide +kernel
noncomputable def c4025 : VerifiedNonhalting4 := ⟨c4025M,
  GhostNGram.check_neverHalts c4025M c4025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4025t_closed)⟩
noncomputable def c4026M : Machine 4 := unpackMachine4 888691337
noncomputable def c4026t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cfc3efcf8ccd00c030c0304332
noncomputable def c4026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4026t⟩
theorem c4026t_closed : every (GhostNGram.checkLocal c4026M c4026S 1) c4026t.values = true := by
  decide +kernel
noncomputable def c4026 : VerifiedNonhalting4 := ⟨c4026M,
  GhostNGram.check_neverHalts c4026M c4026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4026t_closed)⟩
noncomputable def c4027M : Machine 4 := unpackMachine4 888691357
noncomputable def c4027tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9a4080400042902016ade09d20b1eb7827482c0000000c805ab7d21482c7adf48520b0000521481c00000000600000013481c01db48520b0076827482c
noncomputable def c4027tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1da0001239ab780009a65bd6004e8f4000006438200014810e08ed5ce90a3d5bd73a428f4ed5c290a3d000f0a428d4003ce90a355bd70a428f4ed58013a3d
noncomputable def c4027tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939563573) c4027tll c4027tlr
noncomputable def c4027trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7ade000273800380036936ade09d1709eb782745c26ade0002739ab7d2145c27adf4851709eb781345c201da04d1709ab781345c201db485170807682745c2
noncomputable def c4027trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b56004df4d6f580137d35bd70a41f4ced5ce907d35bd73a41f4ced5a6907d35bd69a41f4ced580097d3000f0a41a4c003ce906935bd60025f4ced5c2907d3
noncomputable def c4027tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 979961491) c4027trl c4027trr
noncomputable def c4027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2110842210726) c4027tl c4027tr
noncomputable def c4027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x13a52140268004e74842904d2000240018000), (unpackWindows 7 3 5 0xf5bdab780ed5bd676ac0038000), c4027t⟩
theorem c4027tll_closed : every (GhostNGram.checkLocal c4027M c4027S 2) c4027tll.values = true := by
  decide +kernel
theorem c4027tlr_closed : every (GhostNGram.checkLocal c4027M c4027S 2) c4027tlr.values = true := by
  decide +kernel
theorem c4027tl_closed : every (GhostNGram.checkLocal c4027M c4027S 2) c4027tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939563573) c4027tll c4027tlr (by decide +kernel) c4027tll_closed c4027tlr_closed
theorem c4027trl_closed : every (GhostNGram.checkLocal c4027M c4027S 2) c4027trl.values = true := by
  decide +kernel
theorem c4027trr_closed : every (GhostNGram.checkLocal c4027M c4027S 2) c4027trr.values = true := by
  decide +kernel
theorem c4027tr_closed : every (GhostNGram.checkLocal c4027M c4027S 2) c4027tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 979961491) c4027trl c4027trr (by decide +kernel) c4027trl_closed c4027trr_closed
theorem c4027t_closed : every (GhostNGram.checkLocal c4027M c4027S 2) c4027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2110842210726) c4027tl c4027tr (by decide +kernel) c4027tl_closed c4027tr_closed
noncomputable def c4027 : VerifiedNonhalting4 := ⟨c4027M,
  GhostNGram.check_neverHalts c4027M c4027S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4027t_closed)⟩
noncomputable def c4028M : Machine 4 := unpackMachine4 888691437
noncomputable def c4028t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcfffe33cff3e0ccbc3ef3f83cd0304ccd3fc00300cc0cf00cf0fcd
noncomputable def c4028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4028t⟩
theorem c4028t_closed : every (GhostNGram.checkLocal c4028M c4028S 1) c4028t.values = true := by
  decide +kernel
noncomputable def c4028 : VerifiedNonhalting4 := ⟨c4028M,
  GhostNGram.check_neverHalts c4028M c4028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4028t_closed)⟩
noncomputable def c4029M : Machine 4 := unpackMachine4 888691457
noncomputable def c4029t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cfc3e0cfbf3e3304ccd00c033c0304332
noncomputable def c4029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4029t⟩
theorem c4029t_closed : every (GhostNGram.checkLocal c4029M c4029S 1) c4029t.values = true := by
  decide +kernel
noncomputable def c4029 : VerifiedNonhalting4 := ⟨c4029M,
  GhostNGram.check_neverHalts c4029M c4029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4029t_closed)⟩
noncomputable def c4030M : Machine 4 := unpackMachine4 888691497
noncomputable def c4030t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30ccbc3e03040300cf0ccd
noncomputable def c4030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4030t⟩
theorem c4030t_closed : every (GhostNGram.checkLocal c4030M c4030S 1) c4030t.values = true := by
  decide +kernel
noncomputable def c4030 : VerifiedNonhalting4 := ⟨c4030M,
  GhostNGram.check_neverHalts c4030M c4030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4030t_closed)⟩
noncomputable def c4031M : Machine 4 := unpackMachine4 888691537
noncomputable def c4031t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff3f3fbc3efcfbffe3f343c1333433c00c00f00304332
noncomputable def c4031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4031t⟩
theorem c4031t_closed : every (GhostNGram.checkLocal c4031M c4031S 1) c4031t.values = true := by
  decide +kernel
noncomputable def c4031 : VerifiedNonhalting4 := ⟨c4031M,
  GhostNGram.check_neverHalts c4031M c4031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4031t_closed)⟩
noncomputable def c4032M : Machine 4 := unpackMachine4 888691557
noncomputable def c4032t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cfc3efcf8ccd00c033c0304332
noncomputable def c4032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4032t⟩
theorem c4032t_closed : every (GhostNGram.checkLocal c4032M c4032S 1) c4032t.values = true := by
  decide +kernel
noncomputable def c4032 : VerifiedNonhalting4 := ⟨c4032M,
  GhostNGram.check_neverHalts c4032M c4032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4032t_closed)⟩
noncomputable def c4033M : Machine 4 := unpackMachine4 888691597
noncomputable def c4033t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf333ccf3e30fbc3efcf80cd333433c00c03300304332
noncomputable def c4033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4033t⟩
theorem c4033t_closed : every (GhostNGram.checkLocal c4033M c4033S 1) c4033t.values = true := by
  decide +kernel
noncomputable def c4033 : VerifiedNonhalting4 := ⟨c4033M,
  GhostNGram.check_neverHalts c4033M c4033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4033t_closed)⟩
noncomputable def c4034M : Machine 4 := unpackMachine4 888699217
noncomputable def c4034tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5b5f48520d5ed7d214835000f0a428b4003ce90a2d01d748520d4000013481d00014852074000269020100000000600000000320100010a408040038009a2d
noncomputable def c4034tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1d600012396d780009a66bda004e8f4000006438200014810e08eb6ce90a3d6bdb3a428f4eb6c290a3d5b5e09d20d5ed782748356bdb0a428f4eb68013a3d
noncomputable def c4034tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31543740469) c4034tll c4034tlr
noncomputable def c4034trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7b5e000273800380035935b5e09d1b09ed782746c25b5e00027396d7d2146c27b5f4851b09ed781346c201d604d1b096d781346c201d74851b0807582746c2
noncomputable def c4034trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3ada004df4daf680137d36bdb0a41f4ceb6ce907d36bdb3a41f4ceb6a6907d36bda9a41f4ceb680097d3000f0a4164c003ce905936bda0025f4ceb6c2907d3
noncomputable def c4034tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 979961235) c4034trl c4034trr
noncomputable def c4034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2119432145318) c4034tl c4034tr
noncomputable def c4034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x13a52140268004e74842904d2000240018000), (unpackWindows 7 3 5 0xf6bd6d7b5ed3ada03ac0038000), c4034t⟩
theorem c4034tll_closed : every (GhostNGram.checkLocal c4034M c4034S 2) c4034tll.values = true := by
  decide +kernel
theorem c4034tlr_closed : every (GhostNGram.checkLocal c4034M c4034S 2) c4034tlr.values = true := by
  decide +kernel
theorem c4034tl_closed : every (GhostNGram.checkLocal c4034M c4034S 2) c4034tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31543740469) c4034tll c4034tlr (by decide +kernel) c4034tll_closed c4034tlr_closed
theorem c4034trl_closed : every (GhostNGram.checkLocal c4034M c4034S 2) c4034trl.values = true := by
  decide +kernel
theorem c4034trr_closed : every (GhostNGram.checkLocal c4034M c4034S 2) c4034trr.values = true := by
  decide +kernel
theorem c4034tr_closed : every (GhostNGram.checkLocal c4034M c4034S 2) c4034tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 979961235) c4034trl c4034trr (by decide +kernel) c4034trl_closed c4034trr_closed
theorem c4034t_closed : every (GhostNGram.checkLocal c4034M c4034S 2) c4034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2119432145318) c4034tl c4034tr (by decide +kernel) c4034tl_closed c4034tr_closed
noncomputable def c4034 : VerifiedNonhalting4 := ⟨c4034M,
  GhostNGram.check_neverHalts c4034M c4034S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4034t_closed)⟩
noncomputable def c4035M : Machine 4 := unpackMachine4 888707217
noncomputable def c4035t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc33efcf833200c00c13337c3e
noncomputable def c4035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4035t⟩
theorem c4035t_closed : every (GhostNGram.checkLocal c4035M c4035S 1) c4035t.values = true := by
  decide +kernel
noncomputable def c4035 : VerifiedNonhalting4 := ⟨c4035M,
  GhostNGram.check_neverHalts c4035M c4035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4035t_closed)⟩
noncomputable def c4036M : Machine 4 := unpackMachine4 2168715217
noncomputable def c4036t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc30ffffbc3ef3f8cf33f343c133343f000c00f00304332
noncomputable def c4036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4036t⟩
theorem c4036t_closed : every (GhostNGram.checkLocal c4036M c4036S 1) c4036t.values = true := by
  decide +kernel
noncomputable def c4036 : VerifiedNonhalting4 := ⟨c4036M,
  GhostNGram.check_neverHalts c4036M c4036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4036t_closed)⟩
noncomputable def c4037M : Machine 4 := unpackMachine4 8568715217
noncomputable def c4037t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff3e33cc33200c00c13337c3e
noncomputable def c4037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4037t⟩
theorem c4037t_closed : every (GhostNGram.checkLocal c4037M c4037S 1) c4037t.values = true := by
  decide +kernel
noncomputable def c4037 : VerifiedNonhalting4 := ⟨c4037M,
  GhostNGram.check_neverHalts c4037M c4037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4037t_closed)⟩
noncomputable def c4038M : Machine 4 := unpackMachine4 21368715217
noncomputable def c4038t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc33ffffbf3ef3f8cf30cc8ccd3f340c100c00f00f07c3e
noncomputable def c4038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4038t⟩
theorem c4038t_closed : every (GhostNGram.checkLocal c4038M c4038S 1) c4038t.values = true := by
  decide +kernel
noncomputable def c4038 : VerifiedNonhalting4 := ⟨c4038M,
  GhostNGram.check_neverHalts c4038M c4038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4038t_closed)⟩
noncomputable def c4039M : Machine 4 := unpackMachine4 888731237
noncomputable def c4039tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3033c0ccfc000cc0300f0c3c033000c3030ccc03f0
noncomputable def c4039tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc304cc1cf33fcc03070ccf333f0ccc30f0c03303cc
noncomputable def c4039tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c4039tll c4039tlr
noncomputable def c4039trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccb332f3f4ffdfff40fdc3f4fc10f073c1ff04cfd
noncomputable def c4039trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff3fff8cf3f3ccf3efcf833efccbc3eccfbcfe
noncomputable def c4039tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c4039trl c4039trr
noncomputable def c4039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c4039tl c4039tr
noncomputable def c4039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c4039t⟩
theorem c4039tll_closed : every (GhostNGram.checkLocal c4039M c4039S 1) c4039tll.values = true := by
  decide +kernel
theorem c4039tlr_closed : every (GhostNGram.checkLocal c4039M c4039S 1) c4039tlr.values = true := by
  decide +kernel
theorem c4039tl_closed : every (GhostNGram.checkLocal c4039M c4039S 1) c4039tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c4039tll c4039tlr (by decide +kernel) c4039tll_closed c4039tlr_closed
theorem c4039trl_closed : every (GhostNGram.checkLocal c4039M c4039S 1) c4039trl.values = true := by
  decide +kernel
theorem c4039trr_closed : every (GhostNGram.checkLocal c4039M c4039S 1) c4039trr.values = true := by
  decide +kernel
theorem c4039tr_closed : every (GhostNGram.checkLocal c4039M c4039S 1) c4039tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c4039trl c4039trr (by decide +kernel) c4039trl_closed c4039trr_closed
theorem c4039t_closed : every (GhostNGram.checkLocal c4039M c4039S 1) c4039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c4039tl c4039tr (by decide +kernel) c4039tl_closed c4039tr_closed
noncomputable def c4039 : VerifiedNonhalting4 := ⟨c4039M,
  GhostNGram.check_neverHalts c4039M c4039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4039t_closed)⟩
noncomputable def c4040M : Machine 4 := unpackMachine4 888731257
noncomputable def c4040t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cccf3f0c8332f0f8cfdf3f700100c3c0c0304c32
noncomputable def c4040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4040t⟩
theorem c4040t_closed : every (GhostNGram.checkLocal c4040M c4040S 1) c4040t.values = true := by
  decide +kernel
noncomputable def c4040 : VerifiedNonhalting4 := ⟨c4040M,
  GhostNGram.check_neverHalts c4040M c4040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4040t_closed)⟩
noncomputable def c4041M : Machine 4 := unpackMachine4 888731277
noncomputable def c4041tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbcfdc0cb0c100c3c0c0304cfd
noncomputable def c4041tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cfc3eccc8f32fcc8c33
noncomputable def c4041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4041tl c4041tr
noncomputable def c4041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4041t⟩
theorem c4041tl_closed : every (GhostNGram.checkLocal c4041M c4041S 1) c4041tl.values = true := by
  decide +kernel
theorem c4041tr_closed : every (GhostNGram.checkLocal c4041M c4041S 1) c4041tr.values = true := by
  decide +kernel
theorem c4041t_closed : every (GhostNGram.checkLocal c4041M c4041S 1) c4041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4041tl c4041tr (by decide +kernel) c4041tl_closed c4041tr_closed
noncomputable def c4041 : VerifiedNonhalting4 := ⟨c4041M,
  GhostNGram.check_neverHalts c4041M c4041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4041t_closed)⟩
noncomputable def c4042M : Machine 4 := unpackMachine4 888731297
noncomputable def c4042tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbcfd30cb0c100c3c0c0304cfd
noncomputable def c4042tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cfc3eccc8f32fccb033
noncomputable def c4042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4042tl c4042tr
noncomputable def c4042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4042t⟩
theorem c4042tl_closed : every (GhostNGram.checkLocal c4042M c4042S 1) c4042tl.values = true := by
  decide +kernel
theorem c4042tr_closed : every (GhostNGram.checkLocal c4042M c4042S 1) c4042tr.values = true := by
  decide +kernel
theorem c4042t_closed : every (GhostNGram.checkLocal c4042M c4042S 1) c4042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4042tl c4042tr (by decide +kernel) c4042tl_closed c4042tr_closed
noncomputable def c4042 : VerifiedNonhalting4 := ⟨c4042M,
  GhostNGram.check_neverHalts c4042M c4042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4042t_closed)⟩
noncomputable def c4043M : Machine 4 := unpackMachine4 888731337
noncomputable def c4043t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf333f4332f0fbc0c00c000c30300c1
noncomputable def c4043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4043t⟩
theorem c4043t_closed : every (GhostNGram.checkLocal c4043M c4043S 1) c4043t.values = true := by
  decide +kernel
noncomputable def c4043 : VerifiedNonhalting4 := ⟨c4043M,
  GhostNGram.check_neverHalts c4043M c4043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4043t_closed)⟩
noncomputable def c4044M : Machine 4 := unpackMachine4 888731357
noncomputable def c4044t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf333f4332f0f80c100c3c30f030c3d
noncomputable def c4044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4044t⟩
theorem c4044t_closed : every (GhostNGram.checkLocal c4044M c4044S 1) c4044t.values = true := by
  decide +kernel
noncomputable def c4044 : VerifiedNonhalting4 := ⟨c4044M,
  GhostNGram.check_neverHalts c4044M c4044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4044t_closed)⟩
noncomputable def c4045M : Machine 4 := unpackMachine4 888731377
noncomputable def c4045t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e33cc33200f8c3e03040fd00c0c0cf030cfd
noncomputable def c4045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4045t⟩
theorem c4045t_closed : every (GhostNGram.checkLocal c4045M c4045S 1) c4045t.values = true := by
  decide +kernel
noncomputable def c4045 : VerifiedNonhalting4 := ⟨c4045M,
  GhostNGram.check_neverHalts c4045M c4045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4045t_closed)⟩
noncomputable def c4046M : Machine 4 := unpackMachine4 888731437
noncomputable def c4046t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3f3f4332f0f80c100c3c30f0f0cfd
noncomputable def c4046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4046t⟩
theorem c4046t_closed : every (GhostNGram.checkLocal c4046M c4046S 1) c4046t.values = true := by
  decide +kernel
noncomputable def c4046 : VerifiedNonhalting4 := ⟨c4046M,
  GhostNGram.check_neverHalts c4046M c4046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4046t_closed)⟩
noncomputable def c4047M : Machine 4 := unpackMachine4 888731457
noncomputable def c4047t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f8cf3f3f433230f80c103f7c3c00c0c3cf004cfd
noncomputable def c4047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4047t⟩
theorem c4047t_closed : every (GhostNGram.checkLocal c4047M c4047S 1) c4047t.values = true := by
  decide +kernel
noncomputable def c4047 : VerifiedNonhalting4 := ⟨c4047M,
  GhostNGram.check_neverHalts c4047M c4047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4047t_closed)⟩
noncomputable def c4048M : Machine 4 := unpackMachine4 888731477
noncomputable def c4048t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc332f0fbc3333f7cfd00c3c3c0307c32
noncomputable def c4048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4048t⟩
theorem c4048t_closed : every (GhostNGram.checkLocal c4048M c4048S 1) c4048t.values = true := by
  decide +kernel
noncomputable def c4048 : VerifiedNonhalting4 := ⟨c4048M,
  GhostNGram.check_neverHalts c4048M c4048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4048t_closed)⟩
noncomputable def c4049M : Machine 4 := unpackMachine4 888731497
noncomputable def c4049t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc332f0fbc3333f7cfd00c3c3c0307c32
noncomputable def c4049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4049t⟩
theorem c4049t_closed : every (GhostNGram.checkLocal c4049M c4049S 1) c4049t.values = true := by
  decide +kernel
noncomputable def c4049 : VerifiedNonhalting4 := ⟨c4049M,
  GhostNGram.check_neverHalts c4049M c4049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4049t_closed)⟩
noncomputable def c4050M : Machine 4 := unpackMachine4 888731537
noncomputable def c4050tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10ff0ffcfff0cfc00c03f0f0f3cfc
noncomputable def c4050tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcfffe33cfc3e33f4ffd0ccbcfe
noncomputable def c4050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c4050tl c4050tr
noncomputable def c4050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4050t⟩
theorem c4050tl_closed : every (GhostNGram.checkLocal c4050M c4050S 1) c4050tl.values = true := by
  decide +kernel
theorem c4050tr_closed : every (GhostNGram.checkLocal c4050M c4050S 1) c4050tr.values = true := by
  decide +kernel
theorem c4050t_closed : every (GhostNGram.checkLocal c4050M c4050S 1) c4050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c4050tl c4050tr (by decide +kernel) c4050tl_closed c4050tr_closed
noncomputable def c4050 : VerifiedNonhalting4 := ⟨c4050M,
  GhostNGram.check_neverHalts c4050M c4050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4050t_closed)⟩
noncomputable def c4051M : Machine 4 := unpackMachine4 888731557
noncomputable def c4051t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30ccbc3e0304030f0f0cfd
noncomputable def c4051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4051t⟩
theorem c4051t_closed : every (GhostNGram.checkLocal c4051M c4051S 1) c4051t.values = true := by
  decide +kernel
noncomputable def c4051 : VerifiedNonhalting4 := ⟨c4051M,
  GhostNGram.check_neverHalts c4051M c4051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4051t_closed)⟩
noncomputable def c4052M : Machine 4 := unpackMachine4 888731577
noncomputable def c4052tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40c10f04cfdf3f0ffc00c3c3c33f3ffc
noncomputable def c4052tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff33ffbffe33cfcfe0ccbc3e33f83fe
noncomputable def c4052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c4052tl c4052tr
noncomputable def c4052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4052t⟩
theorem c4052tl_closed : every (GhostNGram.checkLocal c4052M c4052S 1) c4052tl.values = true := by
  decide +kernel
theorem c4052tr_closed : every (GhostNGram.checkLocal c4052M c4052S 1) c4052tr.values = true := by
  decide +kernel
theorem c4052t_closed : every (GhostNGram.checkLocal c4052M c4052S 1) c4052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c4052tl c4052tr (by decide +kernel) c4052tl_closed c4052tr_closed
noncomputable def c4052 : VerifiedNonhalting4 := ⟨c4052M,
  GhostNGram.check_neverHalts c4052M c4052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4052t_closed)⟩
noncomputable def c4053M : Machine 4 := unpackMachine4 888739217
noncomputable def c4053t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f8cf3f3f433230fbc3d03f40c100c3c0130f4cfd
noncomputable def c4053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4053t⟩
theorem c4053t_closed : every (GhostNGram.checkLocal c4053M c4053S 1) c4053t.values = true := by
  decide +kernel
noncomputable def c4053 : VerifiedNonhalting4 := ⟨c4053M,
  GhostNGram.check_neverHalts c4053M c4053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4053t_closed)⟩
noncomputable def c4054M : Machine 4 := unpackMachine4 888747217
noncomputable def c4054t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0f8cf333f40300304332
noncomputable def c4054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4054t⟩
theorem c4054t_closed : every (GhostNGram.checkLocal c4054M c4054S 1) c4054t.values = true := by
  decide +kernel
noncomputable def c4054 : VerifiedNonhalting4 := ⟨c4054M,
  GhostNGram.check_neverHalts c4054M c4054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4054t_closed)⟩
noncomputable def c4055M : Machine 4 := unpackMachine4 2168755217
noncomputable def c4055tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0fc3ccf030fc3c0f0000c3c030303c0ccf0
noncomputable def c4055tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff04f3c10ff040cc1f3fc000c13c30433c1
noncomputable def c4055tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53232) c4055tll c4055tlr
noncomputable def c4055tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fc3cf30f0fc3cf00f0c3cc3cf30cc3c3f3e3ccf80f3e3c0f80cfd0f3f403320ccf8ff3e
noncomputable def c4055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c4055tl c4055tr
noncomputable def c4055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c4055t⟩
theorem c4055tll_closed : every (GhostNGram.checkLocal c4055M c4055S 2) c4055tll.values = true := by
  decide +kernel
theorem c4055tlr_closed : every (GhostNGram.checkLocal c4055M c4055S 2) c4055tlr.values = true := by
  decide +kernel
theorem c4055tl_closed : every (GhostNGram.checkLocal c4055M c4055S 2) c4055tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53232) c4055tll c4055tlr (by decide +kernel) c4055tll_closed c4055tlr_closed
theorem c4055tr_closed : every (GhostNGram.checkLocal c4055M c4055S 2) c4055tr.values = true := by
  decide +kernel
theorem c4055t_closed : every (GhostNGram.checkLocal c4055M c4055S 2) c4055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c4055tl c4055tr (by decide +kernel) c4055tl_closed c4055tr_closed
noncomputable def c4055 : VerifiedNonhalting4 := ⟨c4055M,
  GhostNGram.check_neverHalts c4055M c4055S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4055t_closed)⟩
noncomputable def c4056M : Machine 4 := unpackMachine4 14968755217
noncomputable def c4056t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0ccbc3e33cccfd00c3c300307cfd
noncomputable def c4056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4056t⟩
theorem c4056t_closed : every (GhostNGram.checkLocal c4056M c4056S 1) c4056t.values = true := by
  decide +kernel
noncomputable def c4056 : VerifiedNonhalting4 := ⟨c4056M,
  GhostNGram.check_neverHalts c4056M c4056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4056t_closed)⟩
noncomputable def c4057M : Machine 4 := unpackMachine4 888771237
noncomputable def c4057t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf333f4332f0f83cc00c000c03300c1
noncomputable def c4057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4057t⟩
theorem c4057t_closed : every (GhostNGram.checkLocal c4057M c4057S 1) c4057t.values = true := by
  decide +kernel
noncomputable def c4057 : VerifiedNonhalting4 := ⟨c4057M,
  GhostNGram.check_neverHalts c4057M c4057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4057t_closed)⟩
noncomputable def c4058M : Machine 4 := unpackMachine4 888771257
noncomputable def c4058t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3fff8cf3f0f8ffd0ccbcfe33f43c103f43cc00c03f003043fd
noncomputable def c4058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4058t⟩
theorem c4058t_closed : every (GhostNGram.checkLocal c4058M c4058S 1) c4058t.values = true := by
  decide +kernel
noncomputable def c4058 : VerifiedNonhalting4 := ⟨c4058M,
  GhostNGram.check_neverHalts c4058M c4058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4058t_closed)⟩
noncomputable def c4059M : Machine 4 := unpackMachine4 888771277
noncomputable def c4059t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff30ff80fef3fbffe0cc8cfd3ff40c100c03cc0f07c3e
noncomputable def c4059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4059t⟩
theorem c4059t_closed : every (GhostNGram.checkLocal c4059M c4059S 1) c4059t.values = true := by
  decide +kernel
noncomputable def c4059 : VerifiedNonhalting4 := ⟨c4059M,
  GhostNGram.check_neverHalts c4059M c4059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4059t_closed)⟩
noncomputable def c4060M : Machine 4 := unpackMachine4 888771337
noncomputable def c4060t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fcfcfef0fbf3efff8cfd3ff43cc00c03300304332
noncomputable def c4060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4060t⟩
theorem c4060t_closed : every (GhostNGram.checkLocal c4060M c4060S 1) c4060t.values = true := by
  decide +kernel
noncomputable def c4060 : VerifiedNonhalting4 := ⟨c4060M,
  GhostNGram.check_neverHalts c4060M c4060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4060t_closed)⟩
noncomputable def c4061M : Machine 4 := unpackMachine4 888771377
noncomputable def c4061t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcfc3ef3fbffe33f4ffd00c03cc0304332
noncomputable def c4061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4061t⟩
theorem c4061t_closed : every (GhostNGram.checkLocal c4061M c4061S 1) c4061t.values = true := by
  decide +kernel
noncomputable def c4061 : VerifiedNonhalting4 := ⟨c4061M,
  GhostNGram.check_neverHalts c4061M c4061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4061t_closed)⟩
noncomputable def c4062M : Machine 4 := unpackMachine4 888771437
noncomputable def c4062t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f8cf3f3f40c133f43323ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c4062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4062t⟩
theorem c4062t_closed : every (GhostNGram.checkLocal c4062M c4062S 1) c4062t.values = true := by
  decide +kernel
noncomputable def c4062 : VerifiedNonhalting4 := ⟨c4062M,
  GhostNGram.check_neverHalts c4062M c4062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4062t_closed)⟩
noncomputable def c4063M : Machine 4 := unpackMachine4 888771457
noncomputable def c4063t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30ccbc3e03040300ff0cfd
noncomputable def c4063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4063t⟩
theorem c4063t_closed : every (GhostNGram.checkLocal c4063M c4063S 1) c4063t.values = true := by
  decide +kernel
noncomputable def c4063 : VerifiedNonhalting4 := ⟨c4063M,
  GhostNGram.check_neverHalts c4063M c4063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4063t_closed)⟩
noncomputable def c4064M : Machine 4 := unpackMachine4 888771477
noncomputable def c4064t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcfffe33cfcfef0f8cfe3ff8ffd33f43fd03040300fc03fc0f04332
noncomputable def c4064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4064t⟩
theorem c4064t_closed : every (GhostNGram.checkLocal c4064M c4064S 1) c4064t.values = true := by
  decide +kernel
noncomputable def c4064 : VerifiedNonhalting4 := ⟨c4064M,
  GhostNGram.check_neverHalts c4064M c4064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4064t_closed)⟩
noncomputable def c4065M : Machine 4 := unpackMachine4 888771537
noncomputable def c4065t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fcfcfe0ccbc3efff83c133f43fc00c03f00304ffd
noncomputable def c4065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4065t⟩
theorem c4065t_closed : every (GhostNGram.checkLocal c4065M c4065S 1) c4065t.values = true := by
  decide +kernel
noncomputable def c4065 : VerifiedNonhalting4 := ⟨c4065M,
  GhostNGram.check_neverHalts c4065M c4065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4065t_closed)⟩
noncomputable def c4066M : Machine 4 := unpackMachine4 888771557
noncomputable def c4066t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff3f0fbcfefff8cfd3ff40c100c03fc0f04332
noncomputable def c4066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4066t⟩
theorem c4066t_closed : every (GhostNGram.checkLocal c4066M c4066S 1) c4066t.values = true := by
  decide +kernel
noncomputable def c4066 : VerifiedNonhalting4 := ⟨c4066M,
  GhostNGram.check_neverHalts c4066M c4066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4066t_closed)⟩
noncomputable def c4067M : Machine 4 := unpackMachine4 888771597
noncomputable def c4067tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfd0ff40c100c03f00ff03c1
noncomputable def c4067tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fccffef0f8cfef3fbffe
noncomputable def c4067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4067tl c4067tr
noncomputable def c4067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4067t⟩
theorem c4067tl_closed : every (GhostNGram.checkLocal c4067M c4067S 1) c4067tl.values = true := by
  decide +kernel
theorem c4067tr_closed : every (GhostNGram.checkLocal c4067M c4067S 1) c4067tr.values = true := by
  decide +kernel
theorem c4067t_closed : every (GhostNGram.checkLocal c4067M c4067S 1) c4067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4067tl c4067tr (by decide +kernel) c4067tl_closed c4067tr_closed
noncomputable def c4067 : VerifiedNonhalting4 := ⟨c4067M,
  GhostNGram.check_neverHalts c4067M c4067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4067t_closed)⟩
noncomputable def c4068M : Machine 4 := unpackMachine4 888779217
noncomputable def c4068t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff3f0fbcfefff83fd3ff43c100c00c133f4332
noncomputable def c4068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4068t⟩
theorem c4068t_closed : every (GhostNGram.checkLocal c4068M c4068S 1) c4068t.values = true := by
  decide +kernel
noncomputable def c4068 : VerifiedNonhalting4 := ⟨c4068M,
  GhostNGram.check_neverHalts c4068M c4068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4068t_closed)⟩
noncomputable def c4069M : Machine 4 := unpackMachine4 888787217
noncomputable def c4069t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff3f3f83fefff8ffd0cc83c100c00c133f7c3e
noncomputable def c4069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4069t⟩
theorem c4069t_closed : every (GhostNGram.checkLocal c4069M c4069S 1) c4069t.values = true := by
  decide +kernel
noncomputable def c4069 : VerifiedNonhalting4 := ⟨c4069M,
  GhostNGram.check_neverHalts c4069M c4069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4069t_closed)⟩
noncomputable def c4070M : Machine 4 := unpackMachine4 8568795217
noncomputable def c4070t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff30f3fffefcfbcfe33ccffd0cc80c100c033033f7c3e
noncomputable def c4070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4070t⟩
theorem c4070t_closed : every (GhostNGram.checkLocal c4070M c4070S 1) c4070t.values = true := by
  decide +kernel
noncomputable def c4070 : VerifiedNonhalting4 := ⟨c4070M,
  GhostNGram.check_neverHalts c4070M c4070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4070t_closed)⟩
noncomputable def c4071M : Machine 4 := unpackMachine4 21368795217
noncomputable def c4071t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff30fffffef0fbcfe33cccfd3ff40c100c03f00f04332
noncomputable def c4071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4071t⟩
theorem c4071t_closed : every (GhostNGram.checkLocal c4071M c4071S 1) c4071t.values = true := by
  decide +kernel
noncomputable def c4071 : VerifiedNonhalting4 := ⟨c4071M,
  GhostNGram.check_neverHalts c4071M c4071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4071t_closed)⟩
noncomputable def c4072M : Machine 4 := unpackMachine4 3451891217
noncomputable def c4072tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cd0ccb30d03370cd3cc00c100c0c300cc300d
noncomputable def c4072tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3fffe33ccff3f3f83fef0fbf3e33f8ffe
noncomputable def c4072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4072tl c4072tr
noncomputable def c4072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4072t⟩
theorem c4072tl_closed : every (GhostNGram.checkLocal c4072M c4072S 1) c4072tl.values = true := by
  decide +kernel
theorem c4072tr_closed : every (GhostNGram.checkLocal c4072M c4072S 1) c4072tr.values = true := by
  decide +kernel
theorem c4072t_closed : every (GhostNGram.checkLocal c4072M c4072S 1) c4072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4072tl c4072tr (by decide +kernel) c4072tl_closed c4072tr_closed
noncomputable def c4072 : VerifiedNonhalting4 := ⟨c4072M,
  GhostNGram.check_neverHalts c4072M c4072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4072t_closed)⟩
noncomputable def c4073M : Machine 4 := unpackMachine4 3451971217
noncomputable def c4073tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd0ccb03dc3f43fd3fc00c100c0cf00fc03c1
noncomputable def c4073tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3ccf33fccccf0ff8ffef0f8cfef3fbffe
noncomputable def c4073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4073tl c4073tr
noncomputable def c4073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4073t⟩
theorem c4073tl_closed : every (GhostNGram.checkLocal c4073M c4073S 1) c4073tl.values = true := by
  decide +kernel
theorem c4073tr_closed : every (GhostNGram.checkLocal c4073M c4073S 1) c4073tr.values = true := by
  decide +kernel
theorem c4073t_closed : every (GhostNGram.checkLocal c4073M c4073S 1) c4073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4073tl c4073tr (by decide +kernel) c4073tl_closed c4073tr_closed
noncomputable def c4073 : VerifiedNonhalting4 := ⟨c4073M,
  GhostNGram.check_neverHalts c4073M c4073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4073t_closed)⟩
noncomputable def c4074M : Machine 4 := unpackMachine4 8571843337
noncomputable def c4074t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cff3333fffe0ff8ffe33cccfef0fbf3e0cc80300c300c10fcbcfe
noncomputable def c4074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4074t⟩
theorem c4074t_closed : every (GhostNGram.checkLocal c4074M c4074S 1) c4074t.values = true := by
  decide +kernel
noncomputable def c4074 : VerifiedNonhalting4 := ⟨c4074M,
  GhostNGram.check_neverHalts c4074M c4074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4074t_closed)⟩
noncomputable def c4075M : Machine 4 := unpackMachine4 8571843357
noncomputable def c4075tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1da99de2b8076c6778ae000004de27800046f138201da00012380005e3789e00014710e080005e8e20100000190e0800046f471c0000000060000026f471c0000000c80400026f1382
noncomputable def c4075tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xed58137cd33b5778df34c0038137a47000e000da4c003de8e693000f78de91dabccef19de3b5604cef98076c6f45ba000f3bc6ed8076a6f45ba6af20026778ed5de33be6
noncomputable def c4075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939563958) c4075tl c4075tr
noncomputable def c4075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x46774cef78dc09bc6f44de978cc099cef1bd1c00240018000), (unpackWindows 4 3 5 0x1da76ac0038000), c4075t⟩
theorem c4075tl_closed : every (GhostNGram.checkLocal c4075M c4075S 2) c4075tl.values = true := by
  decide +kernel
theorem c4075tr_closed : every (GhostNGram.checkLocal c4075M c4075S 2) c4075tr.values = true := by
  decide +kernel
theorem c4075t_closed : every (GhostNGram.checkLocal c4075M c4075S 2) c4075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939563958) c4075tl c4075tr (by decide +kernel) c4075tl_closed c4075tr_closed
noncomputable def c4075 : VerifiedNonhalting4 := ⟨c4075M,
  GhostNGram.check_neverHalts c4075M c4075S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4075t_closed)⟩
noncomputable def c4076M : Machine 4 := unpackMachine4 8571843397
noncomputable def c4076tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc323c33f0c0307c0c00c000c303030c
noncomputable def c4076tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfeffcbc3efcfbcf20cc8f32fcc83f2
noncomputable def c4076tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4076tll c4076tlr
noncomputable def c4076trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3fccccf3f3cc0330ff8ffefffbc33
noncomputable def c4076trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0f003cc0ff03cccf
noncomputable def c4076tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c4076trl c4076trr
noncomputable def c4076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c4076tl c4076tr
noncomputable def c4076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4076t⟩
theorem c4076tll_closed : every (GhostNGram.checkLocal c4076M c4076S 1) c4076tll.values = true := by
  decide +kernel
theorem c4076tlr_closed : every (GhostNGram.checkLocal c4076M c4076S 1) c4076tlr.values = true := by
  decide +kernel
theorem c4076tl_closed : every (GhostNGram.checkLocal c4076M c4076S 1) c4076tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4076tll c4076tlr (by decide +kernel) c4076tll_closed c4076tlr_closed
theorem c4076trl_closed : every (GhostNGram.checkLocal c4076M c4076S 1) c4076trl.values = true := by
  decide +kernel
theorem c4076trr_closed : every (GhostNGram.checkLocal c4076M c4076S 1) c4076trr.values = true := by
  decide +kernel
theorem c4076tr_closed : every (GhostNGram.checkLocal c4076M c4076S 1) c4076tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c4076trl c4076trr (by decide +kernel) c4076trl_closed c4076trr_closed
theorem c4076t_closed : every (GhostNGram.checkLocal c4076M c4076S 1) c4076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c4076tl c4076tr (by decide +kernel) c4076tl_closed c4076tr_closed
noncomputable def c4076 : VerifiedNonhalting4 := ⟨c4076M,
  GhostNGram.check_neverHalts c4076M c4076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4076t_closed)⟩
noncomputable def c4077M : Machine 4 := unpackMachine4 8571843537
noncomputable def c4077tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3e0cc83f2f0f80c100c00f00cf03c1
noncomputable def c4077tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cff3333fffef3f83fe3ff8cf3
noncomputable def c4077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c4077tl c4077tr
noncomputable def c4077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4077t⟩
theorem c4077tl_closed : every (GhostNGram.checkLocal c4077M c4077S 1) c4077tl.values = true := by
  decide +kernel
theorem c4077tr_closed : every (GhostNGram.checkLocal c4077M c4077S 1) c4077tr.values = true := by
  decide +kernel
theorem c4077t_closed : every (GhostNGram.checkLocal c4077M c4077S 1) c4077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c4077tl c4077tr (by decide +kernel) c4077tl_closed c4077tr_closed
noncomputable def c4077 : VerifiedNonhalting4 := ⟨c4077M,
  GhostNGram.check_neverHalts c4077M c4077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4077t_closed)⟩
noncomputable def c4078M : Machine 4 := unpackMachine4 8571843557
noncomputable def c4078t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cff3333fffe0ff8ffe33cccfef0fbf3e0cc80300cf00c10fcbcfe
noncomputable def c4078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4078t⟩
theorem c4078t_closed : every (GhostNGram.checkLocal c4078M c4078S 1) c4078t.values = true := by
  decide +kernel
noncomputable def c4078 : VerifiedNonhalting4 := ⟨c4078M,
  GhostNGram.check_neverHalts c4078M c4078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4078t_closed)⟩
noncomputable def c4079M : Machine 4 := unpackMachine4 8571843597
noncomputable def c4079tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fbc3e3cfbf3e0cc83f200c033c0304c3e
noncomputable def c4079tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf33ccff3333fffef3f83fe3ff80f3
noncomputable def c4079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c4079tl c4079tr
noncomputable def c4079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4079t⟩
theorem c4079tl_closed : every (GhostNGram.checkLocal c4079M c4079S 1) c4079tl.values = true := by
  decide +kernel
theorem c4079tr_closed : every (GhostNGram.checkLocal c4079M c4079S 1) c4079tr.values = true := by
  decide +kernel
theorem c4079t_closed : every (GhostNGram.checkLocal c4079M c4079S 1) c4079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c4079tl c4079tr (by decide +kernel) c4079tl_closed c4079tr_closed
noncomputable def c4079 : VerifiedNonhalting4 := ⟨c4079M,
  GhostNGram.check_neverHalts c4079M c4079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4079t_closed)⟩
noncomputable def c4080M : Machine 4 := unpackMachine4 9851891217
noncomputable def c4080t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cff3333fffe0ff8ffe33cccfef0fbf3e0cc8030030430d0fcbcfe
noncomputable def c4080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4080t⟩
theorem c4080t_closed : every (GhostNGram.checkLocal c4080M c4080S 1) c4080t.values = true := by
  decide +kernel
noncomputable def c4080 : VerifiedNonhalting4 := ⟨c4080M,
  GhostNGram.check_neverHalts c4080M c4080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4080t_closed)⟩
noncomputable def c4081M : Machine 4 := unpackMachine4 9851971217
noncomputable def c4081tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3e0cc83f2f0f83c100c00f0030433d
noncomputable def c4081tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cff3333fffef3f83fe3ff8cf3
noncomputable def c4081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c4081tl c4081tr
noncomputable def c4081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4081t⟩
theorem c4081tl_closed : every (GhostNGram.checkLocal c4081M c4081S 1) c4081tl.values = true := by
  decide +kernel
theorem c4081tr_closed : every (GhostNGram.checkLocal c4081M c4081S 1) c4081tr.values = true := by
  decide +kernel
theorem c4081t_closed : every (GhostNGram.checkLocal c4081M c4081S 1) c4081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c4081tl c4081tr (by decide +kernel) c4081tl_closed c4081tr_closed
noncomputable def c4081 : VerifiedNonhalting4 := ⟨c4081M,
  GhostNGram.check_neverHalts c4081M c4081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4081t_closed)⟩
noncomputable def c4082M : Machine 4 := unpackMachine4 14971843237
noncomputable def c4082tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3ccf0f30f3cc00f30f0ccfc33303ccc0333c00c00330000c000c30030c0033c0cc
noncomputable def c4082tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cff203fcb0ff23cccb0332f0ccbf332f030400c1c0304ffccc3f33cfccfff300332
noncomputable def c4082tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4044) c4082tll c4082tlr
noncomputable def c4082trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffe3cffbf3fe0cffb03fef0ffb33fefc3fb30fe3c3fbf03efffc8f03e0c3f803fe
noncomputable def c4082trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfffffffffcffc33ffccffc3fffcc3cffffe0c3cf3ffef3ff83ffe3fffbf0f3
noncomputable def c4082tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200702) c4082trl c4082trr
noncomputable def c4082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65522) c4082tl c4082tr
noncomputable def c4082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c4082t⟩
theorem c4082tll_closed : every (GhostNGram.checkLocal c4082M c4082S 2) c4082tll.values = true := by
  decide +kernel
theorem c4082tlr_closed : every (GhostNGram.checkLocal c4082M c4082S 2) c4082tlr.values = true := by
  decide +kernel
theorem c4082tl_closed : every (GhostNGram.checkLocal c4082M c4082S 2) c4082tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4044) c4082tll c4082tlr (by decide +kernel) c4082tll_closed c4082tlr_closed
theorem c4082trl_closed : every (GhostNGram.checkLocal c4082M c4082S 2) c4082trl.values = true := by
  decide +kernel
theorem c4082trr_closed : every (GhostNGram.checkLocal c4082M c4082S 2) c4082trr.values = true := by
  decide +kernel
theorem c4082tr_closed : every (GhostNGram.checkLocal c4082M c4082S 2) c4082tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200702) c4082trl c4082trr (by decide +kernel) c4082trl_closed c4082trr_closed
theorem c4082t_closed : every (GhostNGram.checkLocal c4082M c4082S 2) c4082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65522) c4082tl c4082tr (by decide +kernel) c4082tl_closed c4082tr_closed
noncomputable def c4082 : VerifiedNonhalting4 := ⟨c4082M,
  GhostNGram.check_neverHalts c4082M c4082S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4082t_closed)⟩
noncomputable def c4083M : Machine 4 := unpackMachine4 14971843337
noncomputable def c4083tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3320fcbcccff300c1f030f0c00c000c3033f0c
noncomputable def c4083tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffccf33fcccff0ff8ffefcf8cfef3fbffe
noncomputable def c4083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c4083tl c4083tr
noncomputable def c4083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4083t⟩
theorem c4083tl_closed : every (GhostNGram.checkLocal c4083M c4083S 1) c4083tl.values = true := by
  decide +kernel
theorem c4083tr_closed : every (GhostNGram.checkLocal c4083M c4083S 1) c4083tr.values = true := by
  decide +kernel
theorem c4083t_closed : every (GhostNGram.checkLocal c4083M c4083S 1) c4083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c4083tl c4083tr (by decide +kernel) c4083tl_closed c4083tr_closed
noncomputable def c4083 : VerifiedNonhalting4 := ⟨c4083M,
  GhostNGram.check_neverHalts c4083M c4083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4083t_closed)⟩
noncomputable def c4084M : Machine 4 := unpackMachine4 14971843377
noncomputable def c4084tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e3cf83320fc8c3ef333fcc00c3c0cfc300c1
noncomputable def c4084tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffccf33fcccff0ff8ffe03f8cfef3fbffe
noncomputable def c4084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c4084tl c4084tr
noncomputable def c4084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4084t⟩
theorem c4084tl_closed : every (GhostNGram.checkLocal c4084M c4084S 1) c4084tl.values = true := by
  decide +kernel
theorem c4084tr_closed : every (GhostNGram.checkLocal c4084M c4084S 1) c4084tr.values = true := by
  decide +kernel
theorem c4084t_closed : every (GhostNGram.checkLocal c4084M c4084S 1) c4084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c4084tl c4084tr (by decide +kernel) c4084tl_closed c4084tr_closed
noncomputable def c4084 : VerifiedNonhalting4 := ⟨c4084M,
  GhostNGram.check_neverHalts c4084M c4084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4084t_closed)⟩
noncomputable def c4085M : Machine 4 := unpackMachine4 14971843477
noncomputable def c4085tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ef0c83320fcbffc00c3c3cf3f00c1
noncomputable def c4085tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff33ccff333ffffef3f83fe3ffbc33
noncomputable def c4085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c4085tl c4085tr
noncomputable def c4085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4085t⟩
theorem c4085tl_closed : every (GhostNGram.checkLocal c4085M c4085S 1) c4085tl.values = true := by
  decide +kernel
theorem c4085tr_closed : every (GhostNGram.checkLocal c4085M c4085S 1) c4085tr.values = true := by
  decide +kernel
theorem c4085t_closed : every (GhostNGram.checkLocal c4085M c4085S 1) c4085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c4085tl c4085tr (by decide +kernel) c4085tl_closed c4085tr_closed
noncomputable def c4085 : VerifiedNonhalting4 := ⟨c4085M,
  GhostNGram.check_neverHalts c4085M c4085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4085t_closed)⟩
noncomputable def c4086M : Machine 4 := unpackMachine4 14971843537
noncomputable def c4086tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c10cc8ffcfff00c133f3cfc00c03f0f0f03fc
noncomputable def c4086tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffccf33fcccff0ff8ffef0f8cfef3fbffe
noncomputable def c4086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4086tl c4086tr
noncomputable def c4086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4086t⟩
theorem c4086tl_closed : every (GhostNGram.checkLocal c4086M c4086S 1) c4086tl.values = true := by
  decide +kernel
theorem c4086tr_closed : every (GhostNGram.checkLocal c4086M c4086S 1) c4086tr.values = true := by
  decide +kernel
theorem c4086t_closed : every (GhostNGram.checkLocal c4086M c4086S 1) c4086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4086tl c4086tr (by decide +kernel) c4086tl_closed c4086tr_closed
noncomputable def c4086 : VerifiedNonhalting4 := ⟨c4086M,
  GhostNGram.check_neverHalts c4086M c4086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4086t_closed)⟩
noncomputable def c4087M : Machine 4 := unpackMachine4 14971843577
noncomputable def c4087tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f83320fcbffc00c3c3cf3f00c1
noncomputable def c4087tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcff333ffffef3f83fe3ff8cf3
noncomputable def c4087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c4087tl c4087tr
noncomputable def c4087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4087t⟩
theorem c4087tl_closed : every (GhostNGram.checkLocal c4087M c4087S 1) c4087tl.values = true := by
  decide +kernel
theorem c4087tr_closed : every (GhostNGram.checkLocal c4087M c4087S 1) c4087tr.values = true := by
  decide +kernel
theorem c4087t_closed : every (GhostNGram.checkLocal c4087M c4087S 1) c4087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c4087tl c4087tr (by decide +kernel) c4087tl_closed c4087tr_closed
noncomputable def c4087 : VerifiedNonhalting4 := ⟨c4087M,
  GhostNGram.check_neverHalts c4087M c4087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4087t_closed)⟩
noncomputable def c4088M : Machine 4 := unpackMachine4 14971843597
noncomputable def c4088tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f83320fcbffc00c3c3cf3f00c1
noncomputable def c4088tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcff333ffffef3f83fe3ff8cf3
noncomputable def c4088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c4088tl c4088tr
noncomputable def c4088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4088t⟩
theorem c4088tl_closed : every (GhostNGram.checkLocal c4088M c4088S 1) c4088tl.values = true := by
  decide +kernel
theorem c4088tr_closed : every (GhostNGram.checkLocal c4088M c4088S 1) c4088tr.values = true := by
  decide +kernel
theorem c4088t_closed : every (GhostNGram.checkLocal c4088M c4088S 1) c4088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c4088tl c4088tr (by decide +kernel) c4088tl_closed c4088tr_closed
noncomputable def c4088 : VerifiedNonhalting4 := ⟨c4088M,
  GhostNGram.check_neverHalts c4088M c4088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4088t_closed)⟩
noncomputable def c4089M : Machine 4 := unpackMachine4 21371843297
noncomputable def c4089tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe0cc83f2f0f80c100c03f00f303c1
noncomputable def c4089tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffccf30ff8ffefff8ff3
noncomputable def c4089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c4089tl c4089tr
noncomputable def c4089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4089t⟩
theorem c4089tl_closed : every (GhostNGram.checkLocal c4089M c4089S 1) c4089tl.values = true := by
  decide +kernel
theorem c4089tr_closed : every (GhostNGram.checkLocal c4089M c4089S 1) c4089tr.values = true := by
  decide +kernel
theorem c4089t_closed : every (GhostNGram.checkLocal c4089M c4089S 1) c4089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c4089tl c4089tr (by decide +kernel) c4089tl_closed c4089tr_closed
noncomputable def c4089 : VerifiedNonhalting4 := ⟨c4089M,
  GhostNGram.check_neverHalts c4089M c4089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4089t_closed)⟩
noncomputable def c4090M : Machine 4 := unpackMachine4 21371843337
noncomputable def c4090tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf83f2f0f80c100c03300f30332
noncomputable def c4090tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcff333ffffef3f83fe3ff8cf3
noncomputable def c4090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c4090tl c4090tr
noncomputable def c4090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4090t⟩
theorem c4090tl_closed : every (GhostNGram.checkLocal c4090M c4090S 1) c4090tl.values = true := by
  decide +kernel
theorem c4090tr_closed : every (GhostNGram.checkLocal c4090M c4090S 1) c4090tr.values = true := by
  decide +kernel
theorem c4090t_closed : every (GhostNGram.checkLocal c4090M c4090S 1) c4090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c4090tl c4090tr (by decide +kernel) c4090tl_closed c4090tr_closed
noncomputable def c4090 : VerifiedNonhalting4 := ⟨c4090M,
  GhostNGram.check_neverHalts c4090M c4090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4090t_closed)⟩
noncomputable def c4091M : Machine 4 := unpackMachine4 21371843397
noncomputable def c4091tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf8cfe3fc8cf20fcbc3e0f04fcc0304ccc00c00f00f30332
noncomputable def c4091tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff0cfff3ff3fccf33fcfffe0ff8ffe0ccfc3f
noncomputable def c4091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c4091tl c4091tr
noncomputable def c4091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4091t⟩
theorem c4091tl_closed : every (GhostNGram.checkLocal c4091M c4091S 1) c4091tl.values = true := by
  decide +kernel
theorem c4091tr_closed : every (GhostNGram.checkLocal c4091M c4091S 1) c4091tr.values = true := by
  decide +kernel
theorem c4091t_closed : every (GhostNGram.checkLocal c4091M c4091S 1) c4091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c4091tl c4091tr (by decide +kernel) c4091tl_closed c4091tr_closed
noncomputable def c4091 : VerifiedNonhalting4 := ⟨c4091M,
  GhostNGram.check_neverHalts c4091M c4091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4091t_closed)⟩
noncomputable def c4092M : Machine 4 := unpackMachine4 21371843537
noncomputable def c4092tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f83320fc80c100c03f00ff03c1
noncomputable def c4092tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcff333ffffef3f83fe3ff8cf3
noncomputable def c4092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c4092tl c4092tr
noncomputable def c4092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4092t⟩
theorem c4092tl_closed : every (GhostNGram.checkLocal c4092M c4092S 1) c4092tl.values = true := by
  decide +kernel
theorem c4092tr_closed : every (GhostNGram.checkLocal c4092M c4092S 1) c4092tr.values = true := by
  decide +kernel
theorem c4092t_closed : every (GhostNGram.checkLocal c4092M c4092S 1) c4092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c4092tl c4092tr (by decide +kernel) c4092tl_closed c4092tr_closed
noncomputable def c4092 : VerifiedNonhalting4 := ⟨c4092M,
  GhostNGram.check_neverHalts c4092M c4092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4092t_closed)⟩
noncomputable def c4093M : Machine 4 := unpackMachine4 21371843557
noncomputable def c4093t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcff333ffffe0ff8ffe33cccfe0fcbc3e0f040300ff00c10ccbcfe
noncomputable def c4093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4093t⟩
theorem c4093t_closed : every (GhostNGram.checkLocal c4093M c4093S 1) c4093t.values = true := by
  decide +kernel
noncomputable def c4093 : VerifiedNonhalting4 := ⟨c4093M,
  GhostNGram.check_neverHalts c4093M c4093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4093t_closed)⟩
noncomputable def c4094M : Machine 4 := unpackMachine4 21371843597
noncomputable def c4094t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcff333fccf33ffbffe0fcfcfef0f8cfe0cc80300ff00c10fc83fe
noncomputable def c4094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4094t⟩
theorem c4094t_closed : every (GhostNGram.checkLocal c4094M c4094S 1) c4094t.values = true := by
  decide +kernel
noncomputable def c4094 : VerifiedNonhalting4 := ⟨c4094M,
  GhostNGram.check_neverHalts c4094M c4094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4094t_closed)⟩
noncomputable def c4095M : Machine 4 := unpackMachine4 22651891217
noncomputable def c4095tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf83f2f0f83cd00c03300304332
noncomputable def c4095tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcff333ffffef3f83fe3ff8cf3
noncomputable def c4095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c4095tl c4095tr
noncomputable def c4095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4095t⟩
theorem c4095tl_closed : every (GhostNGram.checkLocal c4095M c4095S 1) c4095tl.values = true := by
  decide +kernel
theorem c4095tr_closed : every (GhostNGram.checkLocal c4095M c4095S 1) c4095tr.values = true := by
  decide +kernel
theorem c4095t_closed : every (GhostNGram.checkLocal c4095M c4095S 1) c4095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c4095tl c4095tr (by decide +kernel) c4095tl_closed c4095tr_closed
noncomputable def c4095 : VerifiedNonhalting4 := ⟨c4095M,
  GhostNGram.check_neverHalts c4095M c4095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4095t_closed)⟩
noncomputable def c4096M : Machine 4 := unpackMachine4 22651971217
noncomputable def c4096tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f83320fc83c100c03f003043fd
noncomputable def c4096tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcff333ffffef3f83fe3ff8cf3
noncomputable def c4096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c4096tl c4096tr
noncomputable def c4096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4096t⟩
theorem c4096tl_closed : every (GhostNGram.checkLocal c4096M c4096S 1) c4096tl.values = true := by
  decide +kernel
theorem c4096tr_closed : every (GhostNGram.checkLocal c4096M c4096S 1) c4096tr.values = true := by
  decide +kernel
theorem c4096t_closed : every (GhostNGram.checkLocal c4096M c4096S 1) c4096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c4096tl c4096tr (by decide +kernel) c4096tl_closed c4096tr_closed
noncomputable def c4096 : VerifiedNonhalting4 := ⟨c4096M,
  GhostNGram.check_neverHalts c4096M c4096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4096t_closed)⟩
noncomputable def c4097M : Machine 4 := unpackMachine4 2175043257
noncomputable def c4097tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33200cb032f0c80c100c300c00070c1
noncomputable def c4097tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf33cfcf3333cc333ccbf32f0fbc33
noncomputable def c4097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4097tl c4097tr
noncomputable def c4097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4097t⟩
theorem c4097tl_closed : every (GhostNGram.checkLocal c4097M c4097S 1) c4097tl.values = true := by
  decide +kernel
theorem c4097tr_closed : every (GhostNGram.checkLocal c4097M c4097S 1) c4097tr.values = true := by
  decide +kernel
theorem c4097t_closed : every (GhostNGram.checkLocal c4097M c4097S 1) c4097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4097tl c4097tr (by decide +kernel) c4097tl_closed c4097tr_closed
noncomputable def c4097 : VerifiedNonhalting4 := ⟨c4097M,
  GhostNGram.check_neverHalts c4097M c4097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4097t_closed)⟩
noncomputable def c4098M : Machine 4 := unpackMachine4 2175043457
noncomputable def c4098tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3200f8332ccc8f3230040c100c003cc0f30c1
noncomputable def c4098tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccfc3cccf330fbc3e03cfcf3
noncomputable def c4098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c4098tl c4098tr
noncomputable def c4098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4098t⟩
theorem c4098tl_closed : every (GhostNGram.checkLocal c4098M c4098S 1) c4098tl.values = true := by
  decide +kernel
theorem c4098tr_closed : every (GhostNGram.checkLocal c4098M c4098S 1) c4098tr.values = true := by
  decide +kernel
theorem c4098t_closed : every (GhostNGram.checkLocal c4098M c4098S 1) c4098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c4098tl c4098tr (by decide +kernel) c4098tl_closed c4098tr_closed
noncomputable def c4098 : VerifiedNonhalting4 := ⟨c4098M,
  GhostNGram.check_neverHalts c4098M c4098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4098t_closed)⟩
noncomputable def c4099M : Machine 4 := unpackMachine4 3455051217
noncomputable def c4099t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33ccf3fccbc3ef3cc332cccb0c100c00c1c034f32
noncomputable def c4099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4099t⟩
theorem c4099t_closed : every (GhostNGram.checkLocal c4099M c4099S 1) c4099t.values = true := by
  decide +kernel
noncomputable def c4099 : VerifiedNonhalting4 := ⟨c4099M,
  GhostNGram.check_neverHalts c4099M c4099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4099t_closed)⟩
noncomputable def c4100M : Machine 4 := unpackMachine4 3455091217
noncomputable def c4100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccccf0ccbc3efcfb00dcc3433000c0c3003040cd
noncomputable def c4100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4100t⟩
theorem c4100t_closed : every (GhostNGram.checkLocal c4100M c4100S 1) c4100t.values = true := by
  decide +kernel
noncomputable def c4100 : VerifiedNonhalting4 := ⟨c4100M,
  GhostNGram.check_neverHalts c4100M c4100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4100t_closed)⟩
noncomputable def c4101M : Machine 4 := unpackMachine4 3455171217
noncomputable def c4101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0f0703dc3f4ff000c0cf00fc00c1
noncomputable def c4101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cff3333fffe0ccbc3ef3f8cf3
noncomputable def c4101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c4101tl c4101tr
noncomputable def c4101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4101t⟩
theorem c4101tl_closed : every (GhostNGram.checkLocal c4101M c4101S 1) c4101tl.values = true := by
  decide +kernel
theorem c4101tr_closed : every (GhostNGram.checkLocal c4101M c4101S 1) c4101tr.values = true := by
  decide +kernel
theorem c4101t_closed : every (GhostNGram.checkLocal c4101M c4101S 1) c4101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c4101tl c4101tr (by decide +kernel) c4101tl_closed c4101tr_closed
noncomputable def c4101 : VerifiedNonhalting4 := ⟨c4101M,
  GhostNGram.check_neverHalts c4101M c4101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4101t_closed)⟩
noncomputable def c4102M : Machine 4 := unpackMachine4 8575043237
noncomputable def c4102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf33cfcfefff8ff30cc80c10f043f000c00f00c33c3e
noncomputable def c4102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4102t⟩
theorem c4102t_closed : every (GhostNGram.checkLocal c4102M c4102S 1) c4102t.values = true := by
  decide +kernel
noncomputable def c4102 : VerifiedNonhalting4 := ⟨c4102M,
  GhostNGram.check_neverHalts c4102M c4102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4102t_closed)⟩
noncomputable def c4103M : Machine 4 := unpackMachine4 8575043257
noncomputable def c4103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccff0f8cf303040300c30332
noncomputable def c4103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4103t⟩
theorem c4103t_closed : every (GhostNGram.checkLocal c4103M c4103S 1) c4103t.values = true := by
  decide +kernel
noncomputable def c4103 : VerifiedNonhalting4 := ⟨c4103M,
  GhostNGram.check_neverHalts c4103M c4103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4103t_closed)⟩
noncomputable def c4104M : Machine 4 := unpackMachine4 8575043277
noncomputable def c4104tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c833203070c100cb30c3c3300c00c000c0c33f0c
noncomputable def c4104tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf33cfcf3303fc3e30cc0f23ccbf32c3cbc33
noncomputable def c4104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c4104tl c4104tr
noncomputable def c4104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4104t⟩
theorem c4104tl_closed : every (GhostNGram.checkLocal c4104M c4104S 1) c4104tl.values = true := by
  decide +kernel
theorem c4104tr_closed : every (GhostNGram.checkLocal c4104M c4104S 1) c4104tr.values = true := by
  decide +kernel
theorem c4104t_closed : every (GhostNGram.checkLocal c4104M c4104S 1) c4104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c4104tl c4104tr (by decide +kernel) c4104tl_closed c4104tr_closed
noncomputable def c4104 : VerifiedNonhalting4 := ⟨c4104M,
  GhostNGram.check_neverHalts c4104M c4104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4104t_closed)⟩
noncomputable def c4105M : Machine 4 := unpackMachine4 8575043297
noncomputable def c4105t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf333c0f33cfbf3e33cc33230f830c00c03300307c3e
noncomputable def c4105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4105t⟩
theorem c4105t_closed : every (GhostNGram.checkLocal c4105M c4105S 1) c4105t.values = true := by
  decide +kernel
noncomputable def c4105 : VerifiedNonhalting4 := ⟨c4105M,
  GhostNGram.check_neverHalts c4105M c4105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4105t_closed)⟩
noncomputable def c4106M : Machine 4 := unpackMachine4 8575043337
noncomputable def c4106t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333ff3e33cc33200c030c0307c3e
noncomputable def c4106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4106t⟩
theorem c4106t_closed : every (GhostNGram.checkLocal c4106M c4106S 1) c4106t.values = true := by
  decide +kernel
noncomputable def c4106 : VerifiedNonhalting4 := ⟨c4106M,
  GhostNGram.check_neverHalts c4106M c4106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4106t_closed)⟩
noncomputable def c4107M : Machine 4 := unpackMachine4 8575043377
noncomputable def c4107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3ef3c803e0cc8032f0cbf32fc3030c3c30c0c00c0330f0300c1
noncomputable def c4107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccffc3fcf3f03c0cf03ccf33fcccc333cfbf3ef0cccf3
noncomputable def c4107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c4107tl c4107tr
noncomputable def c4107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c4107t⟩
theorem c4107tl_closed : every (GhostNGram.checkLocal c4107M c4107S 1) c4107tl.values = true := by
  decide +kernel
theorem c4107tr_closed : every (GhostNGram.checkLocal c4107M c4107S 1) c4107tr.values = true := by
  decide +kernel
theorem c4107t_closed : every (GhostNGram.checkLocal c4107M c4107S 1) c4107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c4107tl c4107tr (by decide +kernel) c4107tl_closed c4107tr_closed
noncomputable def c4107 : VerifiedNonhalting4 := ⟨c4107M,
  GhostNGram.check_neverHalts c4107M c4107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4107t_closed)⟩
noncomputable def c4108M : Machine 4 := unpackMachine4 8575043397
noncomputable def c4108tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf32fccbc320304c320cc830c3c30c0c00c000cf033f0c
noncomputable def c4108tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fc0f003cc0ffc3ff3333cc033f0fbf3ef0cfcf3
noncomputable def c4108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c4108tl c4108tr
noncomputable def c4108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c4108t⟩
theorem c4108tl_closed : every (GhostNGram.checkLocal c4108M c4108S 1) c4108tl.values = true := by
  decide +kernel
theorem c4108tr_closed : every (GhostNGram.checkLocal c4108M c4108S 1) c4108tr.values = true := by
  decide +kernel
theorem c4108t_closed : every (GhostNGram.checkLocal c4108M c4108S 1) c4108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c4108tl c4108tr (by decide +kernel) c4108tl_closed c4108tr_closed
noncomputable def c4108 : VerifiedNonhalting4 := ⟨c4108M,
  GhostNGram.check_neverHalts c4108M c4108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4108t_closed)⟩
noncomputable def c4109M : Machine 4 := unpackMachine4 8575043457
noncomputable def c4109t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf33cc0cffcf833e3cf80f330f8cc10cc833c00c03300307c3e
noncomputable def c4109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4109t⟩
theorem c4109t_closed : every (GhostNGram.checkLocal c4109M c4109S 1) c4109t.values = true := by
  decide +kernel
noncomputable def c4109 : VerifiedNonhalting4 := ⟨c4109M,
  GhostNGram.check_neverHalts c4109M c4109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4109t_closed)⟩
noncomputable def c4110M : Machine 4 := unpackMachine4 8575043477
noncomputable def c4110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbf3c030433c00c0c3cf0f0f3c
noncomputable def c4110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc0f333fc3333cbcf2f0f8cf3
noncomputable def c4110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4110tl c4110tr
noncomputable def c4110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4110t⟩
theorem c4110tl_closed : every (GhostNGram.checkLocal c4110M c4110S 1) c4110tl.values = true := by
  decide +kernel
theorem c4110tr_closed : every (GhostNGram.checkLocal c4110M c4110S 1) c4110tr.values = true := by
  decide +kernel
theorem c4110t_closed : every (GhostNGram.checkLocal c4110M c4110S 1) c4110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4110tl c4110tr (by decide +kernel) c4110tl_closed c4110tr_closed
noncomputable def c4110 : VerifiedNonhalting4 := ⟨c4110M,
  GhostNGram.check_neverHalts c4110M c4110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4110t_closed)⟩
noncomputable def c4111M : Machine 4 := unpackMachine4 8575043497
noncomputable def c4111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccff0f8cf303040300cf0332
noncomputable def c4111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4111t⟩
theorem c4111t_closed : every (GhostNGram.checkLocal c4111M c4111S 1) c4111t.values = true := by
  decide +kernel
noncomputable def c4111 : VerifiedNonhalting4 := ⟨c4111M,
  GhostNGram.check_neverHalts c4111M c4111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4111t_closed)⟩
noncomputable def c4112M : Machine 4 := unpackMachine4 8575043537
noncomputable def c4112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf33cfcfefff8ff3f0f83c10cc833c00c00f00307f3e
noncomputable def c4112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4112t⟩
theorem c4112t_closed : every (GhostNGram.checkLocal c4112M c4112S 1) c4112t.values = true := by
  decide +kernel
noncomputable def c4112 : VerifiedNonhalting4 := ⟨c4112M,
  GhostNGram.check_neverHalts c4112M c4112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4112t_closed)⟩
noncomputable def c4113M : Machine 4 := unpackMachine4 8575043557
noncomputable def c4113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333ff3e33cc33200c033c0307c3e
noncomputable def c4113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4113t⟩
theorem c4113t_closed : every (GhostNGram.checkLocal c4113M c4113S 1) c4113t.values = true := by
  decide +kernel
noncomputable def c4113 : VerifiedNonhalting4 := ⟨c4113M,
  GhostNGram.check_neverHalts c4113M c4113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4113t_closed)⟩
noncomputable def c4114M : Machine 4 := unpackMachine4 8575043577
noncomputable def c4114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3cccffcf8cf3303c33203c833c00c003c0307c3e
noncomputable def c4114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4114t⟩
theorem c4114t_closed : every (GhostNGram.checkLocal c4114M c4114S 1) c4114t.values = true := by
  decide +kernel
noncomputable def c4114 : VerifiedNonhalting4 := ⟨c4114M,
  GhostNGram.check_neverHalts c4114M c4114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4114t_closed)⟩
noncomputable def c4115M : Machine 4 := unpackMachine4 8575043597
noncomputable def c4115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf333c0f33cfbf3e33cc33230f833c00c03300307c3e
noncomputable def c4115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4115t⟩
theorem c4115t_closed : every (GhostNGram.checkLocal c4115M c4115S 1) c4115t.values = true := by
  decide +kernel
noncomputable def c4115 : VerifiedNonhalting4 := ⟨c4115M,
  GhostNGram.check_neverHalts c4115M c4115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4115t_closed)⟩
noncomputable def c4116M : Machine 4 := unpackMachine4 9855091217
noncomputable def c4116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333ff3e33cc33200c00c10c37c3e
noncomputable def c4116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4116t⟩
theorem c4116t_closed : every (GhostNGram.checkLocal c4116M c4116S 1) c4116t.values = true := by
  decide +kernel
noncomputable def c4116 : VerifiedNonhalting4 := ⟨c4116M,
  GhostNGram.check_neverHalts c4116M c4116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4116t_closed)⟩
noncomputable def c4117M : Machine 4 := unpackMachine4 9855171217
noncomputable def c4117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf33cfcfefff8ff3f0f833d0cc80c100c00f00f07f3e
noncomputable def c4117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4117t⟩
theorem c4117t_closed : every (GhostNGram.checkLocal c4117M c4117S 1) c4117t.values = true := by
  decide +kernel
noncomputable def c4117 : VerifiedNonhalting4 := ⟨c4117M,
  GhostNGram.check_neverHalts c4117M c4117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4117t_closed)⟩
noncomputable def c4118M : Machine 4 := unpackMachine4 14975043237
noncomputable def c4118tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0c0c3300ccfc000c30300f0c3c033000c3030ccc03f0
noncomputable def c4118tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc10f070c1ff300c13307ccc0f300cc3c33f0cc3333cc
noncomputable def c4118tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c4118tll c4118tlr
noncomputable def c4118trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3ef3fb33ef0f833e3cf8f32fcc83323f07fc1ccc8c3e
noncomputable def c4118trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffffc3fccfff3fcff3ffcccf303cf0f3f3cc0ff
noncomputable def c4118tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c4118trl c4118trr
noncomputable def c4118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c4118tl c4118tr
noncomputable def c4118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c4118t⟩
theorem c4118tll_closed : every (GhostNGram.checkLocal c4118M c4118S 1) c4118tll.values = true := by
  decide +kernel
theorem c4118tlr_closed : every (GhostNGram.checkLocal c4118M c4118S 1) c4118tlr.values = true := by
  decide +kernel
theorem c4118tl_closed : every (GhostNGram.checkLocal c4118M c4118S 1) c4118tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c4118tll c4118tlr (by decide +kernel) c4118tll_closed c4118tlr_closed
theorem c4118trl_closed : every (GhostNGram.checkLocal c4118M c4118S 1) c4118trl.values = true := by
  decide +kernel
theorem c4118trr_closed : every (GhostNGram.checkLocal c4118M c4118S 1) c4118trr.values = true := by
  decide +kernel
theorem c4118tr_closed : every (GhostNGram.checkLocal c4118M c4118S 1) c4118tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c4118trl c4118trr (by decide +kernel) c4118trl_closed c4118trr_closed
theorem c4118t_closed : every (GhostNGram.checkLocal c4118M c4118S 1) c4118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c4118tl c4118tr (by decide +kernel) c4118tl_closed c4118tr_closed
noncomputable def c4118 : VerifiedNonhalting4 := ⟨c4118M,
  GhostNGram.check_neverHalts c4118M c4118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4118t_closed)⟩
noncomputable def c4119M : Machine 4 := unpackMachine4 14975043257
noncomputable def c4119t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0fbc3333ccc32f0cb00100c3c0c0304332
noncomputable def c4119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4119t⟩
theorem c4119t_closed : every (GhostNGram.checkLocal c4119M c4119S 1) c4119t.values = true := by
  decide +kernel
noncomputable def c4119 : VerifiedNonhalting4 := ⟨c4119M,
  GhostNGram.check_neverHalts c4119M c4119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4119t_closed)⟩
noncomputable def c4120M : Machine 4 := unpackMachine4 14975043277
noncomputable def c4120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccbc320ccb0c100c3c0c0307032
noncomputable def c4120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffcf333ffc33fccbc3e30cccf3
noncomputable def c4120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c4120tl c4120tr
noncomputable def c4120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4120t⟩
theorem c4120tl_closed : every (GhostNGram.checkLocal c4120M c4120S 1) c4120tl.values = true := by
  decide +kernel
theorem c4120tr_closed : every (GhostNGram.checkLocal c4120M c4120S 1) c4120tr.values = true := by
  decide +kernel
theorem c4120t_closed : every (GhostNGram.checkLocal c4120M c4120S 1) c4120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c4120tl c4120tr (by decide +kernel) c4120tl_closed c4120tr_closed
noncomputable def c4120 : VerifiedNonhalting4 := ⟨c4120M,
  GhostNGram.check_neverHalts c4120M c4120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4120t_closed)⟩
noncomputable def c4121M : Machine 4 := unpackMachine4 14975043297
noncomputable def c4121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccbc320ccb0c100c3c0c0304c32
noncomputable def c4121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffcf333ffc33fccbc3ec0cccf3
noncomputable def c4121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c4121tl c4121tr
noncomputable def c4121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4121t⟩
theorem c4121tl_closed : every (GhostNGram.checkLocal c4121M c4121S 1) c4121tl.values = true := by
  decide +kernel
theorem c4121tr_closed : every (GhostNGram.checkLocal c4121M c4121S 1) c4121tr.values = true := by
  decide +kernel
theorem c4121t_closed : every (GhostNGram.checkLocal c4121M c4121S 1) c4121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c4121tl c4121tr (by decide +kernel) c4121tl_closed c4121tr_closed
noncomputable def c4121 : VerifiedNonhalting4 := ⟨c4121M,
  GhostNGram.check_neverHalts c4121M c4121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4121t_closed)⟩
noncomputable def c4122M : Machine 4 := unpackMachine4 14975043337
noncomputable def c4122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0ccbc3e33cfc0c00c000c30300c1
noncomputable def c4122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4122t⟩
theorem c4122t_closed : every (GhostNGram.checkLocal c4122M c4122S 1) c4122t.values = true := by
  decide +kernel
noncomputable def c4122 : VerifiedNonhalting4 := ⟨c4122M,
  GhostNGram.check_neverHalts c4122M c4122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4122t_closed)⟩
noncomputable def c4123M : Machine 4 := unpackMachine4 14975043377
noncomputable def c4123t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fccfff0f80f333cc33200fbc0c00c0c0c0304c3e
noncomputable def c4123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4123t⟩
theorem c4123t_closed : every (GhostNGram.checkLocal c4123M c4123S 1) c4123t.values = true := by
  decide +kernel
noncomputable def c4123 : VerifiedNonhalting4 := ⟨c4123M,
  GhostNGram.check_neverHalts c4123M c4123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4123t_closed)⟩
noncomputable def c4124M : Machine 4 := unpackMachine4 14975043457
noncomputable def c4124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0f8cf303fc0c10ccbc3c00c0c3cf004c3e
noncomputable def c4124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4124t⟩
theorem c4124t_closed : every (GhostNGram.checkLocal c4124M c4124S 1) c4124t.values = true := by
  decide +kernel
noncomputable def c4124 : VerifiedNonhalting4 := ⟨c4124M,
  GhostNGram.check_neverHalts c4124M c4124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4124t_closed)⟩
noncomputable def c4125M : Machine 4 := unpackMachine4 14975043477
noncomputable def c4125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc3333cccfff0c833200c3c3c0307c3e
noncomputable def c4125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4125t⟩
theorem c4125t_closed : every (GhostNGram.checkLocal c4125M c4125S 1) c4125t.values = true := by
  decide +kernel
noncomputable def c4125 : VerifiedNonhalting4 := ⟨c4125M,
  GhostNGram.check_neverHalts c4125M c4125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4125t_closed)⟩
noncomputable def c4126M : Machine 4 := unpackMachine4 14975043497
noncomputable def c4126t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc3333cccfff0c833200c3c3c0307c3e
noncomputable def c4126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4126t⟩
theorem c4126t_closed : every (GhostNGram.checkLocal c4126M c4126S 1) c4126t.values = true := by
  decide +kernel
noncomputable def c4126 : VerifiedNonhalting4 := ⟨c4126M,
  GhostNGram.check_neverHalts c4126M c4126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4126t_closed)⟩
noncomputable def c4127M : Machine 4 := unpackMachine4 14975043537
noncomputable def c4127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10ff0ffcfff0cfc00c03f0f0f3cfc
noncomputable def c4127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcff333ffffe0ccbc3ef3f8cf3
noncomputable def c4127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c4127tl c4127tr
noncomputable def c4127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4127t⟩
theorem c4127tl_closed : every (GhostNGram.checkLocal c4127M c4127S 1) c4127tl.values = true := by
  decide +kernel
theorem c4127tr_closed : every (GhostNGram.checkLocal c4127M c4127S 1) c4127tr.values = true := by
  decide +kernel
theorem c4127t_closed : every (GhostNGram.checkLocal c4127M c4127S 1) c4127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c4127tl c4127tr (by decide +kernel) c4127tl_closed c4127tr_closed
noncomputable def c4127 : VerifiedNonhalting4 := ⟨c4127M,
  GhostNGram.check_neverHalts c4127M c4127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4127t_closed)⟩
noncomputable def c4128M : Machine 4 := unpackMachine4 14975043577
noncomputable def c4128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f80c10ccbc3ef3f0ffc00c3c3c33f3ffc
noncomputable def c4128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3fcccff0ffccf30ff8ffefff83f3
noncomputable def c4128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c4128tl c4128tr
noncomputable def c4128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4128t⟩
theorem c4128tl_closed : every (GhostNGram.checkLocal c4128M c4128S 1) c4128tl.values = true := by
  decide +kernel
theorem c4128tr_closed : every (GhostNGram.checkLocal c4128M c4128S 1) c4128tr.values = true := by
  decide +kernel
theorem c4128t_closed : every (GhostNGram.checkLocal c4128M c4128S 1) c4128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c4128tl c4128tr (by decide +kernel) c4128tl_closed c4128tr_closed
noncomputable def c4128 : VerifiedNonhalting4 := ⟨c4128M,
  GhostNGram.check_neverHalts c4128M c4128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4128t_closed)⟩
noncomputable def c4129M : Machine 4 := unpackMachine4 14975043597
noncomputable def c4129t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcfff0f8cf30304030f0f0332
noncomputable def c4129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4129t⟩
theorem c4129t_closed : every (GhostNGram.checkLocal c4129M c4129S 1) c4129t.values = true := by
  decide +kernel
noncomputable def c4129 : VerifiedNonhalting4 := ⟨c4129M,
  GhostNGram.check_neverHalts c4129M c4129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4129t_closed)⟩
noncomputable def c4130M : Machine 4 := unpackMachine4 16255051217
noncomputable def c4130tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c034f0c10cf043fc130fc0cff0000c3c030303c000c1
noncomputable def c4130tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc30f3033cc30ff0ccf80f3e0fc3403323c0f83f3e
noncomputable def c4130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c4130tl c4130tr
noncomputable def c4130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c4130t⟩
theorem c4130tl_closed : every (GhostNGram.checkLocal c4130M c4130S 2) c4130tl.values = true := by
  decide +kernel
theorem c4130tr_closed : every (GhostNGram.checkLocal c4130M c4130S 2) c4130tr.values = true := by
  decide +kernel
theorem c4130t_closed : every (GhostNGram.checkLocal c4130M c4130S 2) c4130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c4130tl c4130tr (by decide +kernel) c4130tl_closed c4130tr_closed
noncomputable def c4130 : VerifiedNonhalting4 := ⟨c4130M,
  GhostNGram.check_neverHalts c4130M c4130S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4130t_closed)⟩
noncomputable def c4131M : Machine 4 := unpackMachine4 21375043237
noncomputable def c4131t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0ccbc3e33cc3cc00c000c03300c1
noncomputable def c4131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4131t⟩
theorem c4131t_closed : every (GhostNGram.checkLocal c4131M c4131S 1) c4131t.values = true := by
  decide +kernel
noncomputable def c4131 : VerifiedNonhalting4 := ⟨c4131M,
  GhostNGram.check_neverHalts c4131M c4131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4131t_closed)⟩
noncomputable def c4132M : Machine 4 := unpackMachine4 21375043277
noncomputable def c4132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe0ccbc3e03f80c100c03f00f303c1
noncomputable def c4132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3fcccff0ffccf30ff8ffefff83f3
noncomputable def c4132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c4132tl c4132tr
noncomputable def c4132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4132t⟩
theorem c4132tl_closed : every (GhostNGram.checkLocal c4132M c4132S 1) c4132tl.values = true := by
  decide +kernel
theorem c4132tr_closed : every (GhostNGram.checkLocal c4132M c4132S 1) c4132tr.values = true := by
  decide +kernel
theorem c4132t_closed : every (GhostNGram.checkLocal c4132M c4132S 1) c4132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c4132tl c4132tr (by decide +kernel) c4132tl_closed c4132tr_closed
noncomputable def c4132 : VerifiedNonhalting4 := ⟨c4132M,
  GhostNGram.check_neverHalts c4132M c4132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4132t_closed)⟩
noncomputable def c4133M : Machine 4 := unpackMachine4 21375043297
noncomputable def c4133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff3fcfffe33cc0fff0f83c10cc83cc00c03f00307cfe
noncomputable def c4133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4133t⟩
theorem c4133t_closed : every (GhostNGram.checkLocal c4133M c4133S 1) c4133t.values = true := by
  decide +kernel
noncomputable def c4133 : VerifiedNonhalting4 := ⟨c4133M,
  GhostNGram.check_neverHalts c4133M c4133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4133t_closed)⟩
noncomputable def c4134M : Machine 4 := unpackMachine4 21375043337
noncomputable def c4134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffccf3f3fbffe3fcc332f0f83cc00c03300307f3e
noncomputable def c4134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4134t⟩
theorem c4134t_closed : every (GhostNGram.checkLocal c4134M c4134S 1) c4134t.values = true := by
  decide +kernel
noncomputable def c4134 : VerifiedNonhalting4 := ⟨c4134M,
  GhostNGram.check_neverHalts c4134M c4134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4134t_closed)⟩
noncomputable def c4135M : Machine 4 := unpackMachine4 21375043377
noncomputable def c4135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3fffffe33ccff30ccbc3e00c03cc0307cfe
noncomputable def c4135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4135t⟩
theorem c4135t_closed : every (GhostNGram.checkLocal c4135M c4135S 1) c4135t.values = true := by
  decide +kernel
noncomputable def c4135 : VerifiedNonhalting4 := ⟨c4135M,
  GhostNGram.check_neverHalts c4135M c4135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4135t_closed)⟩
noncomputable def c4136M : Machine 4 := unpackMachine4 21375043397
noncomputable def c4136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbf3e0cc8cf23fc8fcc0304ccc00c00f00f303c1
noncomputable def c4136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcff3fcfc3ffff833333cc33f
noncomputable def c4136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c4136tl c4136tr
noncomputable def c4136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4136t⟩
theorem c4136tl_closed : every (GhostNGram.checkLocal c4136M c4136S 1) c4136tl.values = true := by
  decide +kernel
theorem c4136tr_closed : every (GhostNGram.checkLocal c4136M c4136S 1) c4136tr.values = true := by
  decide +kernel
theorem c4136t_closed : every (GhostNGram.checkLocal c4136M c4136S 1) c4136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c4136tl c4136tr (by decide +kernel) c4136tl_closed c4136tr_closed
noncomputable def c4136 : VerifiedNonhalting4 := ⟨c4136M,
  GhostNGram.check_neverHalts c4136M c4136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4136t_closed)⟩
noncomputable def c4137M : Machine 4 := unpackMachine4 21375043477
noncomputable def c4137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffccf33ffbffe3fcccfe0ccbc3e03040300fc03fc0f07cfe
noncomputable def c4137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4137t⟩
theorem c4137t_closed : every (GhostNGram.checkLocal c4137M c4137S 1) c4137t.values = true := by
  decide +kernel
noncomputable def c4137 : VerifiedNonhalting4 := ⟨c4137M,
  GhostNGram.check_neverHalts c4137M c4137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4137t_closed)⟩
noncomputable def c4138M : Machine 4 := unpackMachine4 21375043497
noncomputable def c4138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcfff0f8cf303040300ff0332
noncomputable def c4138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4138t⟩
theorem c4138t_closed : every (GhostNGram.checkLocal c4138M c4138S 1) c4138t.values = true := by
  decide +kernel
noncomputable def c4138 : VerifiedNonhalting4 := ⟨c4138M,
  GhostNGram.check_neverHalts c4138M c4138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4138t_closed)⟩
noncomputable def c4139M : Machine 4 := unpackMachine4 21375043537
noncomputable def c4139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffccf3f3fbffe3fcc3c10cc83fc00c03f00307c3e
noncomputable def c4139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4139t⟩
theorem c4139t_closed : every (GhostNGram.checkLocal c4139M c4139S 1) c4139t.values = true := by
  decide +kernel
noncomputable def c4139 : VerifiedNonhalting4 := ⟨c4139M,
  GhostNGram.check_neverHalts c4139M c4139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4139t_closed)⟩
noncomputable def c4140M : Machine 4 := unpackMachine4 21375043557
noncomputable def c4140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffffff8cf33fcc332f0f80c100c03fc0f07cfe
noncomputable def c4140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4140t⟩
theorem c4140t_closed : every (GhostNGram.checkLocal c4140M c4140S 1) c4140t.values = true := by
  decide +kernel
noncomputable def c4140 : VerifiedNonhalting4 := ⟨c4140M,
  GhostNGram.check_neverHalts c4140M c4140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4140t_closed)⟩
noncomputable def c4141M : Machine 4 := unpackMachine4 21375043577
noncomputable def c4141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffffff8cf33fcc3f2f0f80c100c03fc0ccbcfe
noncomputable def c4141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4141t⟩
theorem c4141t_closed : every (GhostNGram.checkLocal c4141M c4141S 1) c4141t.values = true := by
  decide +kernel
noncomputable def c4141 : VerifiedNonhalting4 := ⟨c4141M,
  GhostNGram.check_neverHalts c4141M c4141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4141t_closed)⟩
noncomputable def c4142M : Machine 4 := unpackMachine4 21375043597
noncomputable def c4142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f8332f0f80c100c03f00ff03c1
noncomputable def c4142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3f33ffbffe33ccff3
noncomputable def c4142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c4142tl c4142tr
noncomputable def c4142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4142t⟩
theorem c4142tl_closed : every (GhostNGram.checkLocal c4142M c4142S 1) c4142tl.values = true := by
  decide +kernel
theorem c4142tr_closed : every (GhostNGram.checkLocal c4142M c4142S 1) c4142tr.values = true := by
  decide +kernel
theorem c4142t_closed : every (GhostNGram.checkLocal c4142M c4142S 1) c4142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c4142tl c4142tr (by decide +kernel) c4142tl_closed c4142tr_closed
noncomputable def c4142 : VerifiedNonhalting4 := ⟨c4142M,
  GhostNGram.check_neverHalts c4142M c4142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4142t_closed)⟩
noncomputable def c4143M : Machine 4 := unpackMachine4 22655091217
noncomputable def c4143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffccf3f3fbffe3fcc332f0f80c100c03300f37f3e
noncomputable def c4143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4143t⟩
theorem c4143t_closed : every (GhostNGram.checkLocal c4143M c4143S 1) c4143t.values = true := by
  decide +kernel
noncomputable def c4143 : VerifiedNonhalting4 := ⟨c4143M,
  GhostNGram.check_neverHalts c4143M c4143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4143t_closed)⟩
noncomputable def c4144M : Machine 4 := unpackMachine4 22655171217
noncomputable def c4144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffccf3f3fbffe3fcc3fd0cc80c100c03f00f07c3e
noncomputable def c4144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4144t⟩
theorem c4144t_closed : every (GhostNGram.checkLocal c4144M c4144S 1) c4144t.values = true := by
  decide +kernel
noncomputable def c4144 : VerifiedNonhalting4 := ⟨c4144M,
  GhostNGram.check_neverHalts c4144M c4144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4144t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part138
