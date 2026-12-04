import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c3980M : Machine 4 := unpackMachine4 3683357457
noncomputable def c3980tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00f400f103fc4f3fc000c0f0303c3f0fffc
noncomputable def c3980tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcff7c3fd0cff7f0fd003f7c0fd0c3f403fd
noncomputable def c3980tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258109) c3980tll c3980tlr
noncomputable def c3980tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff3cf3cf03f3cf0cf03fccfff300f3c03f30fff8f0f30c0fbcffd0fff7fffd0cff8f3f3
noncomputable def c3980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c3980tl c3980tr
noncomputable def c3980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3980t⟩
theorem c3980tll_closed : every (GhostNGram.checkLocal c3980M c3980S 2) c3980tll.values = true := by
  decide +kernel
theorem c3980tlr_closed : every (GhostNGram.checkLocal c3980M c3980S 2) c3980tlr.values = true := by
  decide +kernel
theorem c3980tl_closed : every (GhostNGram.checkLocal c3980M c3980S 2) c3980tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258109) c3980tll c3980tlr (by decide +kernel) c3980tll_closed c3980tlr_closed
theorem c3980tr_closed : every (GhostNGram.checkLocal c3980M c3980S 2) c3980tr.values = true := by
  decide +kernel
theorem c3980t_closed : every (GhostNGram.checkLocal c3980M c3980S 2) c3980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c3980tl c3980tr (by decide +kernel) c3980tl_closed c3980tr_closed
noncomputable def c3980 : VerifiedNonhalting4 := ⟨c3980M,
  GhostNGram.check_neverHalts c3980M c3980S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3980t_closed)⟩
noncomputable def c3981M : Machine 4 := unpackMachine4 3683357477
noncomputable def c3981tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x37d4a0400055f5281016757d5af26d9d5f56bc0000000ca066d980036bc016637d5af26d380001800000000060005380001800166000daf26d98df56bc
noncomputable def c3981tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1557d5f140028df58cd001437d5f14b3455f57c56cd157d5f1400500037c52cd037d5f14b3400037c52cda000e275b36800389d6cd0000df15b340df57c5
noncomputable def c3981tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671103133) c3981tll c3981tlr
noncomputable def c3981trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xafabe758b36beaf9d6000a01be758b36806f9d66cda01be758002800038e2cda0000e38b36d5f58cd6cda37d6334002d5f58cd6cdb57d6335b36800038e
noncomputable def c3981trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x166fac50de6d9beb14370000fabeaac05980714379b6601c50dc059beafaa39b66fabea8c059806faa3000001c545c0003eb15179b6601bea8c000006faab
noncomputable def c3981tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1870121335254) c3981trl c3981trr
noncomputable def c3981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 770558613709) c3981tl c3981tr
noncomputable def c3981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2afa8df57d5e01bc0018000), (unpackWindows 6 3 5 0x26d980b36cda59b40028000), c3981t⟩
theorem c3981tll_closed : every (GhostNGram.checkLocal c3981M c3981S 2) c3981tll.values = true := by
  decide +kernel
theorem c3981tlr_closed : every (GhostNGram.checkLocal c3981M c3981S 2) c3981tlr.values = true := by
  decide +kernel
theorem c3981tl_closed : every (GhostNGram.checkLocal c3981M c3981S 2) c3981tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671103133) c3981tll c3981tlr (by decide +kernel) c3981tll_closed c3981tlr_closed
theorem c3981trl_closed : every (GhostNGram.checkLocal c3981M c3981S 2) c3981trl.values = true := by
  decide +kernel
theorem c3981trr_closed : every (GhostNGram.checkLocal c3981M c3981S 2) c3981trr.values = true := by
  decide +kernel
theorem c3981tr_closed : every (GhostNGram.checkLocal c3981M c3981S 2) c3981tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1870121335254) c3981trl c3981trr (by decide +kernel) c3981trl_closed c3981trr_closed
theorem c3981t_closed : every (GhostNGram.checkLocal c3981M c3981S 2) c3981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 770558613709) c3981tl c3981tr (by decide +kernel) c3981tl_closed c3981tr_closed
noncomputable def c3981 : VerifiedNonhalting4 := ⟨c3981M,
  GhostNGram.check_neverHalts c3981M c3981S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3981t_closed)⟩
noncomputable def c3982M : Machine 4 := unpackMachine4 3747677217
noncomputable def c3982t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c3c230f83f303f4cfd00c3c3003c43fd
noncomputable def c3982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3982t⟩
theorem c3982t_closed : every (GhostNGram.checkLocal c3982M c3982S 1) c3982t.values = true := by
  decide +kernel
noncomputable def c3982 : VerifiedNonhalting4 := ⟨c3982M,
  GhostNGram.check_neverHalts c3982M c3982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3982t_closed)⟩
noncomputable def c3983M : Machine 4 := unpackMachine4 3747997217
noncomputable def c3983t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c0f30f08c3e0fcc0fd33f40f100c3c3000f43fd
noncomputable def c3983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3983t⟩
theorem c3983t_closed : every (GhostNGram.checkLocal c3983M c3983S 1) c3983t.values = true := by
  decide +kernel
noncomputable def c3983 : VerifiedNonhalting4 := ⟨c3983M,
  GhostNGram.check_neverHalts c3983M c3983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3983t_closed)⟩
noncomputable def c3984M : Machine 4 := unpackMachine4 3748317217
noncomputable def c3984t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cf3e0fcc3c20ff4ffd30f80fdffc00f1fcc0030f0c0330f3c0cfd
noncomputable def c3984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3984t⟩
theorem c3984t_closed : every (GhostNGram.checkLocal c3984M c3984S 1) c3984t.values = true := by
  decide +kernel
noncomputable def c3984 : VerifiedNonhalting4 := ⟨c3984M,
  GhostNGram.check_neverHalts c3984M c3984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3984t_closed)⟩
noncomputable def c3985M : Machine 4 := unpackMachine4 3748477217
noncomputable def c3985tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40f10cf40fdf3c3ff000c3c30fcc0331
noncomputable def c3985tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3cf80f30fccfc23ff4cc20f08c3e
noncomputable def c3985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3985tl c3985tr
noncomputable def c3985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3985t⟩
theorem c3985tl_closed : every (GhostNGram.checkLocal c3985M c3985S 1) c3985tl.values = true := by
  decide +kernel
theorem c3985tr_closed : every (GhostNGram.checkLocal c3985M c3985S 1) c3985tr.values = true := by
  decide +kernel
theorem c3985t_closed : every (GhostNGram.checkLocal c3985M c3985S 1) c3985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3985tl c3985tr (by decide +kernel) c3985tl_closed c3985tr_closed
noncomputable def c3985 : VerifiedNonhalting4 := ⟨c3985M,
  GhostNGram.check_neverHalts c3985M c3985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3985t_closed)⟩
noncomputable def c3986M : Machine 4 := unpackMachine4 3748637217
noncomputable def c3986tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f103f7cf000c3c30fcc3ff0
noncomputable def c3986tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf3e0fcc3c23ff40020c08c3e
noncomputable def c3986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3986tl c3986tr
noncomputable def c3986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3986t⟩
theorem c3986tl_closed : every (GhostNGram.checkLocal c3986M c3986S 1) c3986tl.values = true := by
  decide +kernel
theorem c3986tr_closed : every (GhostNGram.checkLocal c3986M c3986S 1) c3986tr.values = true := by
  decide +kernel
theorem c3986t_closed : every (GhostNGram.checkLocal c3986M c3986S 1) c3986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3986tl c3986tr (by decide +kernel) c3986tl_closed c3986tr_closed
noncomputable def c3986 : VerifiedNonhalting4 := ⟨c3986M,
  GhostNGram.check_neverHalts c3986M c3986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3986t_closed)⟩
noncomputable def c3987M : Machine 4 := unpackMachine4 3748797217
noncomputable def c3987tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f103f7cf000c3c30fcc3ff0
noncomputable def c3987tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3330fccc3e3ff40c20f08f3e
noncomputable def c3987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3987tl c3987tr
noncomputable def c3987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3987t⟩
theorem c3987tl_closed : every (GhostNGram.checkLocal c3987M c3987S 1) c3987tl.values = true := by
  decide +kernel
theorem c3987tr_closed : every (GhostNGram.checkLocal c3987M c3987S 1) c3987tr.values = true := by
  decide +kernel
theorem c3987t_closed : every (GhostNGram.checkLocal c3987M c3987S 1) c3987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3987tl c3987tr (by decide +kernel) c3987tl_closed c3987tr_closed
noncomputable def c3987 : VerifiedNonhalting4 := ⟨c3987M,
  GhostNGram.check_neverHalts c3987M c3987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3987t_closed)⟩
noncomputable def c3988M : Machine 4 := unpackMachine4 3749277217
noncomputable def c3988t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30f3cffd0fc8c3e03f4cfd00c3c3003c43fd
noncomputable def c3988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3988t⟩
theorem c3988t_closed : every (GhostNGram.checkLocal c3988M c3988S 1) c3988t.values = true := by
  decide +kernel
noncomputable def c3988 : VerifiedNonhalting4 := ⟨c3988M,
  GhostNGram.check_neverHalts c3988M c3988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3988t_closed)⟩
noncomputable def c3989M : Machine 4 := unpackMachine4 3750237217
noncomputable def c3989t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c3f230f83f303f4cfd00c3c3003c43fd
noncomputable def c3989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3989t⟩
theorem c3989t_closed : every (GhostNGram.checkLocal c3989M c3989S 1) c3989t.values = true := by
  decide +kernel
noncomputable def c3989 : VerifiedNonhalting4 := ⟨c3989M,
  GhostNGram.check_neverHalts c3989M c3989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3989t_closed)⟩
noncomputable def c3990M : Machine 4 := unpackMachine4 3750397217
noncomputable def c3990t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c3f230f83f303f4cfd00c3c3003c43fd
noncomputable def c3990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3990t⟩
theorem c3990t_closed : every (GhostNGram.checkLocal c3990M c3990S 1) c3990t.values = true := by
  decide +kernel
noncomputable def c3990 : VerifiedNonhalting4 := ⟨c3990M,
  GhostNGram.check_neverHalts c3990M c3990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3990t_closed)⟩
noncomputable def c3991M : Machine 4 := unpackMachine4 3875357237
noncomputable def c3991tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc3c4cf1f3c4c0c00c3030f0c00f1
noncomputable def c3991tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0fe30fbc3e03f83cf
noncomputable def c3991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3991tl c3991tr
noncomputable def c3991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3991t⟩
theorem c3991tl_closed : every (GhostNGram.checkLocal c3991M c3991S 1) c3991tl.values = true := by
  decide +kernel
theorem c3991tr_closed : every (GhostNGram.checkLocal c3991M c3991S 1) c3991tr.values = true := by
  decide +kernel
theorem c3991t_closed : every (GhostNGram.checkLocal c3991M c3991S 1) c3991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3991tl c3991tr (by decide +kernel) c3991tl_closed c3991tr_closed
noncomputable def c3991 : VerifiedNonhalting4 := ⟨c3991M,
  GhostNGram.check_neverHalts c3991M c3991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3991t_closed)⟩
noncomputable def c3992M : Machine 4 := unpackMachine4 3875517257
noncomputable def c3992tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f70f133c7cf1303303100c3030f0c00f1
noncomputable def c3992tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0fe3008c3ef0fb0fe
noncomputable def c3992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3992tl c3992tr
noncomputable def c3992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3992t⟩
theorem c3992tl_closed : every (GhostNGram.checkLocal c3992M c3992S 1) c3992tl.values = true := by
  decide +kernel
theorem c3992tr_closed : every (GhostNGram.checkLocal c3992M c3992S 1) c3992tr.values = true := by
  decide +kernel
theorem c3992t_closed : every (GhostNGram.checkLocal c3992M c3992S 1) c3992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3992tl c3992tr (by decide +kernel) c3992tl_closed c3992tr_closed
noncomputable def c3992 : VerifiedNonhalting4 := ⟨c3992M,
  GhostNGram.check_neverHalts c3992M c3992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3992t_closed)⟩
noncomputable def c3993M : Machine 4 := unpackMachine4 3875677257
noncomputable def c3993t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf3008c3e03f80f1c3c4c0c00c3c30c0c4cfd
noncomputable def c3993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3993t⟩
theorem c3993t_closed : every (GhostNGram.checkLocal c3993M c3993S 1) c3993t.values = true := by
  decide +kernel
noncomputable def c3993 : VerifiedNonhalting4 := ⟨c3993M,
  GhostNGram.check_neverHalts c3993M c3993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3993t_closed)⟩
noncomputable def c3994M : Machine 4 := unpackMachine4 3875837257
noncomputable def c3994t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf30fb00230080fe33f40f1c3c4c0c00c3c30c0c4002
noncomputable def c3994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3994t⟩
theorem c3994t_closed : every (GhostNGram.checkLocal c3994M c3994S 1) c3994t.values = true := by
  decide +kernel
noncomputable def c3994 : VerifiedNonhalting4 := ⟨c3994M,
  GhostNGram.check_neverHalts c3994M c3994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3994t_closed)⟩
noncomputable def c3995M : Machine 4 := unpackMachine4 3876317257
noncomputable def c3995t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cf03f83cf300b0f133f4c3ec0c4c0c00c400c00c3c30c0300f1
noncomputable def c3995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3995t⟩
theorem c3995t_closed : every (GhostNGram.checkLocal c3995M c3995S 1) c3995t.values = true := by
  decide +kernel
noncomputable def c3995 : VerifiedNonhalting4 := ⟨c3995M,
  GhostNGram.check_neverHalts c3995M c3995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3995t_closed)⟩
noncomputable def c3996M : Machine 4 := unpackMachine4 3877117257
noncomputable def c3996t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf30c8c3e03f80f1c3c4c0c00c3c30c0c4cfd
noncomputable def c3996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3996t⟩
theorem c3996t_closed : every (GhostNGram.checkLocal c3996M c3996S 1) c3996t.values = true := by
  decide +kernel
noncomputable def c3996 : VerifiedNonhalting4 := ⟨c3996M,
  GhostNGram.check_neverHalts c3996M c3996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3996t_closed)⟩
noncomputable def c3997M : Machine 4 := unpackMachine4 3877277257
noncomputable def c3997tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c70f133f703100c3c303033c31
noncomputable def c3997tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0fef0c8c3e03f83cf
noncomputable def c3997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c3997tl c3997tr
noncomputable def c3997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3997t⟩
theorem c3997tl_closed : every (GhostNGram.checkLocal c3997M c3997S 1) c3997tl.values = true := by
  decide +kernel
theorem c3997tr_closed : every (GhostNGram.checkLocal c3997M c3997S 1) c3997tr.values = true := by
  decide +kernel
theorem c3997t_closed : every (GhostNGram.checkLocal c3997M c3997S 1) c3997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c3997tl c3997tr (by decide +kernel) c3997tl_closed c3997tr_closed
noncomputable def c3997 : VerifiedNonhalting4 := ⟨c3997M,
  GhostNGram.check_neverHalts c3997M c3997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3997t_closed)⟩
noncomputable def c3998M : Machine 4 := unpackMachine4 3877437257
noncomputable def c3998tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70f133f703100c3c3030300f1
noncomputable def c3998tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0fef0c8c3e03f83cf
noncomputable def c3998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c3998tl c3998tr
noncomputable def c3998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3998t⟩
theorem c3998tl_closed : every (GhostNGram.checkLocal c3998M c3998S 1) c3998tl.values = true := by
  decide +kernel
theorem c3998tr_closed : every (GhostNGram.checkLocal c3998M c3998S 1) c3998tr.values = true := by
  decide +kernel
theorem c3998t_closed : every (GhostNGram.checkLocal c3998M c3998S 1) c3998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c3998tl c3998tr (by decide +kernel) c3998tl_closed c3998tr_closed
noncomputable def c3998 : VerifiedNonhalting4 := ⟨c3998M,
  GhostNGram.check_neverHalts c3998M c3998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3998t_closed)⟩
noncomputable def c3999M : Machine 4 := unpackMachine4 3878237257
noncomputable def c3999t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c0fe30c8c3ec3f80f1c3c4c0c00c3c30c0c4cfd
noncomputable def c3999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3999t⟩
theorem c3999t_closed : every (GhostNGram.checkLocal c3999M c3999S 1) c3999t.values = true := by
  decide +kernel
noncomputable def c3999 : VerifiedNonhalting4 := ⟨c3999M,
  GhostNGram.check_neverHalts c3999M c3999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3999t_closed)⟩
noncomputable def c4000M : Machine 4 := unpackMachine4 3875517277
noncomputable def c4000t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f00230f80fe03c70f100c3c303030cfd
noncomputable def c4000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4000t⟩
theorem c4000t_closed : every (GhostNGram.checkLocal c4000M c4000S 1) c4000t.values = true := by
  decide +kernel
noncomputable def c4000 : VerifiedNonhalting4 := ⟨c4000M,
  GhostNGram.check_neverHalts c4000M c4000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4000t_closed)⟩
noncomputable def c4001M : Machine 4 := unpackMachine4 3875677277
noncomputable def c4001t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf30fb00230080fec3c703103c4c0c00c3c3000c4cfd
noncomputable def c4001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4001t⟩
theorem c4001t_closed : every (GhostNGram.checkLocal c4001M c4001S 1) c4001t.values = true := by
  decide +kernel
noncomputable def c4001 : VerifiedNonhalting4 := ⟨c4001M,
  GhostNGram.check_neverHalts c4001M c4001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4001t_closed)⟩
noncomputable def c4002M : Machine 4 := unpackMachine4 3875837277
noncomputable def c4002t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfc008c3e03fb0f133f4c0c00c3c3003c4002
noncomputable def c4002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4002t⟩
theorem c4002t_closed : every (GhostNGram.checkLocal c4002M c4002S 1) c4002t.values = true := by
  decide +kernel
noncomputable def c4002 : VerifiedNonhalting4 := ⟨c4002M,
  GhostNGram.check_neverHalts c4002M c4002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4002t_closed)⟩
noncomputable def c4003M : Machine 4 := unpackMachine4 3877277277
noncomputable def c4003tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c70f133f4c3100c3c303033c31
noncomputable def c4003tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0fef0c8c3e03f83cf
noncomputable def c4003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4003tl c4003tr
noncomputable def c4003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4003t⟩
theorem c4003tl_closed : every (GhostNGram.checkLocal c4003M c4003S 1) c4003tl.values = true := by
  decide +kernel
theorem c4003tr_closed : every (GhostNGram.checkLocal c4003M c4003S 1) c4003tr.values = true := by
  decide +kernel
theorem c4003t_closed : every (GhostNGram.checkLocal c4003M c4003S 1) c4003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4003tl c4003tr (by decide +kernel) c4003tl_closed c4003tr_closed
noncomputable def c4003 : VerifiedNonhalting4 := ⟨c4003M,
  GhostNGram.check_neverHalts c4003M c4003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4003t_closed)⟩
noncomputable def c4004M : Machine 4 := unpackMachine4 3877437277
noncomputable def c4004tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8cfdf3f40f100c3c3030330f1
noncomputable def c4004tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0fef0c8c3e03f83cf
noncomputable def c4004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c4004tl c4004tr
noncomputable def c4004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4004t⟩
theorem c4004tl_closed : every (GhostNGram.checkLocal c4004M c4004S 1) c4004tl.values = true := by
  decide +kernel
theorem c4004tr_closed : every (GhostNGram.checkLocal c4004M c4004S 1) c4004tr.values = true := by
  decide +kernel
theorem c4004t_closed : every (GhostNGram.checkLocal c4004M c4004S 1) c4004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c4004tl c4004tr (by decide +kernel) c4004tl_closed c4004tr_closed
noncomputable def c4004 : VerifiedNonhalting4 := ⟨c4004M,
  GhostNGram.check_neverHalts c4004M c4004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4004t_closed)⟩
noncomputable def c4005M : Machine 4 := unpackMachine4 3878077277
noncomputable def c4005tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd33c7cf133f40f100c3c3030330f1
noncomputable def c4005tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0fe30fbc3e03f83cf
noncomputable def c4005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4005tl c4005tr
noncomputable def c4005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4005t⟩
theorem c4005tl_closed : every (GhostNGram.checkLocal c4005M c4005S 1) c4005tl.values = true := by
  decide +kernel
theorem c4005tr_closed : every (GhostNGram.checkLocal c4005M c4005S 1) c4005tr.values = true := by
  decide +kernel
theorem c4005t_closed : every (GhostNGram.checkLocal c4005M c4005S 1) c4005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4005tl c4005tr (by decide +kernel) c4005tl_closed c4005tr_closed
noncomputable def c4005 : VerifiedNonhalting4 := ⟨c4005M,
  GhostNGram.check_neverHalts c4005M c4005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4005t_closed)⟩
noncomputable def c4006M : Machine 4 := unpackMachine4 3939357297
noncomputable def c4006t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3cc3e03fb00303c70f100c3c303030cfd
noncomputable def c4006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4006t⟩
theorem c4006t_closed : every (GhostNGram.checkLocal c4006M c4006S 1) c4006t.values = true := by
  decide +kernel
noncomputable def c4006 : VerifiedNonhalting4 := ⟨c4006M,
  GhostNGram.check_neverHalts c4006M c4006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4006t_closed)⟩
noncomputable def c4007M : Machine 4 := unpackMachine4 4131357297
noncomputable def c4007t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf03f8003c00f0f133f4c0c00c3c3003c4c3e
noncomputable def c4007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4007t⟩
theorem c4007t_closed : every (GhostNGram.checkLocal c4007M c4007S 1) c4007t.values = true := by
  decide +kernel
noncomputable def c4007 : VerifiedNonhalting4 := ⟨c4007M,
  GhostNGram.check_neverHalts c4007M c4007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4007t_closed)⟩
noncomputable def c4008M : Machine 4 := unpackMachine4 4259357297
noncomputable def c4008tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x1d1019b545c001d1000066a0001d105eb86a0001d1adeb86a000000c36b8180001d10000040c0000000000180000ab0000018000000336b81808a24b00000b98
noncomputable def c4008tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x5c36b7aad0000500003aad7451200017aad00005336b7aad8a24bbd6f5be00000000003281000ab019b5be0000abae1b5be08a24b002f5be0000006d703281
noncomputable def c4008tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2000080819292) c4008tll c4008tlr
noncomputable def c4008trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xe000038d674512000065b67451205eb85b674512adeb85b6000050000058e00005336b858e74512adeb7aad0000e000cdac50000ebd70dac500005c36b858e
noncomputable def c4008trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x3a28bd70d95703a28002f5c4b03a28bd6f5c4b03a28000cd957000006d6f571700000019b5c3b0000ec36b78d603a2800000303000000007571700000ae1b5c3b
noncomputable def c4008tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 60992223446) c4008trl c4008trr
noncomputable def c4008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2046268548020909) c4008tl c4008tr
noncomputable def c4008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 4 5 0xadeb805eb8c36b8336b8adeb705eb7c36b7336b700017bd6f5002f5ae1b5019b5bd70d000cd000060000300000), (unpackWindows 6 4 5 0x74512001d10000e03a280000500000), c4008t⟩
theorem c4008tll_closed : every (GhostNGram.checkLocal c4008M c4008S 3) c4008tll.values = true := by
  decide +kernel
theorem c4008tlr_closed : every (GhostNGram.checkLocal c4008M c4008S 3) c4008tlr.values = true := by
  decide +kernel
theorem c4008tl_closed : every (GhostNGram.checkLocal c4008M c4008S 3) c4008tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2000080819292) c4008tll c4008tlr (by decide +kernel) c4008tll_closed c4008tlr_closed
theorem c4008trl_closed : every (GhostNGram.checkLocal c4008M c4008S 3) c4008trl.values = true := by
  decide +kernel
theorem c4008trr_closed : every (GhostNGram.checkLocal c4008M c4008S 3) c4008trr.values = true := by
  decide +kernel
theorem c4008tr_closed : every (GhostNGram.checkLocal c4008M c4008S 3) c4008tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 60992223446) c4008trl c4008trr (by decide +kernel) c4008trl_closed c4008trr_closed
theorem c4008t_closed : every (GhostNGram.checkLocal c4008M c4008S 3) c4008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2046268548020909) c4008tl c4008tr (by decide +kernel) c4008tl_closed c4008tr_closed
noncomputable def c4008 : VerifiedNonhalting4 := ⟨c4008M,
  GhostNGram.check_neverHalts c4008M c4008S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4008t_closed)⟩
noncomputable def c4009M : Machine 4 := unpackMachine4 4771357297
noncomputable def c4009tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f8cfdf3f40f100c3c3030330f1
noncomputable def c4009tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fc33c3fb03330cc3cf
noncomputable def c4009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c4009tl c4009tr
noncomputable def c4009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4009t⟩
theorem c4009tl_closed : every (GhostNGram.checkLocal c4009M c4009S 1) c4009tl.values = true := by
  decide +kernel
theorem c4009tr_closed : every (GhostNGram.checkLocal c4009M c4009S 1) c4009tr.values = true := by
  decide +kernel
theorem c4009t_closed : every (GhostNGram.checkLocal c4009M c4009S 1) c4009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c4009tl c4009tr (by decide +kernel) c4009tl_closed c4009tr_closed
noncomputable def c4009 : VerifiedNonhalting4 := ⟨c4009M,
  GhostNGram.check_neverHalts c4009M c4009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4009t_closed)⟩
noncomputable def c4010M : Machine 4 := unpackMachine4 4963357297
noncomputable def c4010tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd33c7cf133f40f100c3c3030330f1
noncomputable def c4010tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f033f0f80fec3f83cf
noncomputable def c4010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c4010tl c4010tr
noncomputable def c4010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4010t⟩
theorem c4010tl_closed : every (GhostNGram.checkLocal c4010M c4010S 1) c4010tl.values = true := by
  decide +kernel
theorem c4010tr_closed : every (GhostNGram.checkLocal c4010M c4010S 1) c4010tr.values = true := by
  decide +kernel
theorem c4010t_closed : every (GhostNGram.checkLocal c4010M c4010S 1) c4010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c4010tl c4010tr (by decide +kernel) c4010tl_closed c4010tr_closed
noncomputable def c4010 : VerifiedNonhalting4 := ⟨c4010M,
  GhostNGram.check_neverHalts c4010M c4010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4010t_closed)⟩
noncomputable def c4011M : Machine 4 := unpackMachine4 5091357297
noncomputable def c4011t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c0fec0cccf303c4cfd00c3c303030c3e
noncomputable def c4011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4011t⟩
theorem c4011t_closed : every (GhostNGram.checkLocal c4011M c4011S 1) c4011t.values = true := by
  decide +kernel
noncomputable def c4011 : VerifiedNonhalting4 := ⟨c4011M,
  GhostNGram.check_neverHalts c4011M c4011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4011t_closed)⟩
noncomputable def c4012M : Machine 4 := unpackMachine4 3875357337
noncomputable def c4012t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33f4c3e03f8c0c00c3c3000300f1
noncomputable def c4012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4012t⟩
theorem c4012t_closed : every (GhostNGram.checkLocal c4012M c4012S 1) c4012t.values = true := by
  decide +kernel
noncomputable def c4012 : VerifiedNonhalting4 := ⟨c4012M,
  GhostNGram.check_neverHalts c4012M c4012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4012t_closed)⟩
noncomputable def c4013M : Machine 4 := unpackMachine4 4259357357
noncomputable def c4013tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f30c0c3c30cccfcc3cf000c3c300cc3ff0
noncomputable def c4013tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c0fe0ff80c33ff4c3e00f433d33f4f3e
noncomputable def c4013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4013tl c4013tr
noncomputable def c4013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4013t⟩
theorem c4013tl_closed : every (GhostNGram.checkLocal c4013M c4013S 1) c4013tl.values = true := by
  decide +kernel
theorem c4013tr_closed : every (GhostNGram.checkLocal c4013M c4013S 1) c4013tr.values = true := by
  decide +kernel
theorem c4013t_closed : every (GhostNGram.checkLocal c4013M c4013S 1) c4013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4013tl c4013tr (by decide +kernel) c4013tl_closed c4013tr_closed
noncomputable def c4013 : VerifiedNonhalting4 := ⟨c4013M,
  GhostNGram.check_neverHalts c4013M c4013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4013t_closed)⟩
noncomputable def c4014M : Machine 4 := unpackMachine4 4451357357
noncomputable def c4014tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf100f4f0c3330fccf3c3ff000c3c30fcc0c0c
noncomputable def c4014tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c0030c0c0c33cf80fe33f4ffd30f83fe
noncomputable def c4014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c4014tl c4014tr
noncomputable def c4014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4014t⟩
theorem c4014tl_closed : every (GhostNGram.checkLocal c4014M c4014S 1) c4014tl.values = true := by
  decide +kernel
theorem c4014tr_closed : every (GhostNGram.checkLocal c4014M c4014S 1) c4014tr.values = true := by
  decide +kernel
theorem c4014t_closed : every (GhostNGram.checkLocal c4014M c4014S 1) c4014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c4014tl c4014tr (by decide +kernel) c4014tl_closed c4014tr_closed
noncomputable def c4014 : VerifiedNonhalting4 := ⟨c4014M,
  GhostNGram.check_neverHalts c4014M c4014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4014t_closed)⟩
noncomputable def c4015M : Machine 4 := unpackMachine4 4899357357
noncomputable def c4015tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3cf00fc0ff03cc3f3000c0c30f0c0cf0
noncomputable def c4015tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13f33fcc03c4cccf030f0cfc33ccc
noncomputable def c4015tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c4015tll c4015tlr
noncomputable def c4015trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e0ff4ffd00f80fd30f433d3cf4cfd
noncomputable def c4015trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf03cc3f3033c3fe3cf80fe33f8ffe
noncomputable def c4015tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c4015trl c4015trr
noncomputable def c4015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c4015tl c4015tr
noncomputable def c4015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4015t⟩
theorem c4015tll_closed : every (GhostNGram.checkLocal c4015M c4015S 1) c4015tll.values = true := by
  decide +kernel
theorem c4015tlr_closed : every (GhostNGram.checkLocal c4015M c4015S 1) c4015tlr.values = true := by
  decide +kernel
theorem c4015tl_closed : every (GhostNGram.checkLocal c4015M c4015S 1) c4015tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c4015tll c4015tlr (by decide +kernel) c4015tll_closed c4015tlr_closed
theorem c4015trl_closed : every (GhostNGram.checkLocal c4015M c4015S 1) c4015trl.values = true := by
  decide +kernel
theorem c4015trr_closed : every (GhostNGram.checkLocal c4015M c4015S 1) c4015trr.values = true := by
  decide +kernel
theorem c4015tr_closed : every (GhostNGram.checkLocal c4015M c4015S 1) c4015tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c4015trl c4015trr (by decide +kernel) c4015trl_closed c4015trr_closed
theorem c4015t_closed : every (GhostNGram.checkLocal c4015M c4015S 1) c4015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c4015tl c4015tr (by decide +kernel) c4015tl_closed c4015tr_closed
noncomputable def c4015 : VerifiedNonhalting4 := ⟨c4015M,
  GhostNGram.check_neverHalts c4015M c4015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4015t_closed)⟩
noncomputable def c4016M : Machine 4 := unpackMachine4 4131357377
noncomputable def c4016t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c0fe00f8c3e0f0c0f103f7c3000c0c303030cfd
noncomputable def c4016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4016t⟩
theorem c4016t_closed : every (GhostNGram.checkLocal c4016M c4016S 1) c4016t.values = true := by
  decide +kernel
noncomputable def c4016 : VerifiedNonhalting4 := ⟨c4016M,
  GhostNGram.check_neverHalts c4016M c4016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4016t_closed)⟩
noncomputable def c4017M : Machine 4 := unpackMachine4 4259357377
noncomputable def c4017tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0c3333ff0f3c0ff03030f30fcc3c3000c0c300cc0cf0
noncomputable def c4017tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c30f3c0fe0cf8f3e0ff8ffd00f8cfd03c40fd0ff4c3e
noncomputable def c4017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c4017tl c4017tr
noncomputable def c4017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4017t⟩
theorem c4017tl_closed : every (GhostNGram.checkLocal c4017M c4017S 1) c4017tl.values = true := by
  decide +kernel
theorem c4017tr_closed : every (GhostNGram.checkLocal c4017M c4017S 1) c4017tr.values = true := by
  decide +kernel
theorem c4017t_closed : every (GhostNGram.checkLocal c4017M c4017S 1) c4017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c4017tl c4017tr (by decide +kernel) c4017tl_closed c4017tr_closed
noncomputable def c4017 : VerifiedNonhalting4 := ⟨c4017M,
  GhostNGram.check_neverHalts c4017M c4017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4017t_closed)⟩
noncomputable def c4018M : Machine 4 := unpackMachine4 4451357377
noncomputable def c4018tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f300f13c33ff03030cccf3c3f3033c3c3000c0c303cc0ff0
noncomputable def c4018tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c30f3c00303f83fe0c0cc3e0cf8ffd33f43fd00f8f3e
noncomputable def c4018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c4018tl c4018tr
noncomputable def c4018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4018t⟩
theorem c4018tl_closed : every (GhostNGram.checkLocal c4018M c4018S 1) c4018tl.values = true := by
  decide +kernel
theorem c4018tr_closed : every (GhostNGram.checkLocal c4018M c4018S 1) c4018tr.values = true := by
  decide +kernel
theorem c4018t_closed : every (GhostNGram.checkLocal c4018M c4018S 1) c4018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c4018tl c4018tr (by decide +kernel) c4018tl_closed c4018tr_closed
noncomputable def c4018 : VerifiedNonhalting4 := ⟨c4018M,
  GhostNGram.check_neverHalts c4018M c4018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4018t_closed)⟩
noncomputable def c4019M : Machine 4 := unpackMachine4 4771357377
noncomputable def c4019tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfb03ec3f4cfdf3f40f1c3c7c3000c0c3030300fd
noncomputable def c4019tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff33c3cfcf3cff3ffcc3f303fb0fecfccccf
noncomputable def c4019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c4019tl c4019tr
noncomputable def c4019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4019t⟩
theorem c4019tl_closed : every (GhostNGram.checkLocal c4019M c4019S 1) c4019tl.values = true := by
  decide +kernel
theorem c4019tr_closed : every (GhostNGram.checkLocal c4019M c4019S 1) c4019tr.values = true := by
  decide +kernel
theorem c4019t_closed : every (GhostNGram.checkLocal c4019M c4019S 1) c4019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c4019tl c4019tr (by decide +kernel) c4019tl_closed c4019tr_closed
noncomputable def c4019 : VerifiedNonhalting4 := ⟨c4019M,
  GhostNGram.check_neverHalts c4019M c4019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4019t_closed)⟩
noncomputable def c4020M : Machine 4 := unpackMachine4 4899357377
noncomputable def c4020tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf13f33fcc3330c0cf033ccc3fc3cf00fc3c3000c0c3033c3ff0
noncomputable def c4020tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3cf0ff80fe33f8ffe0cf803e30f83fd03f4cfd3ff4f3e
noncomputable def c4020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4020tl c4020tr
noncomputable def c4020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4020t⟩
theorem c4020tl_closed : every (GhostNGram.checkLocal c4020M c4020S 1) c4020tl.values = true := by
  decide +kernel
theorem c4020tr_closed : every (GhostNGram.checkLocal c4020M c4020S 1) c4020tr.values = true := by
  decide +kernel
theorem c4020t_closed : every (GhostNGram.checkLocal c4020M c4020S 1) c4020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4020tl c4020tr (by decide +kernel) c4020tl_closed c4020tr_closed
noncomputable def c4020 : VerifiedNonhalting4 := ⟨c4020M,
  GhostNGram.check_neverHalts c4020M c4020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4020t_closed)⟩
noncomputable def c4021M : Machine 4 := unpackMachine4 3875517397
noncomputable def c4021t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc3e03f800f03c4cfd00c3c303030002
noncomputable def c4021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4021t⟩
theorem c4021t_closed : every (GhostNGram.checkLocal c4021M c4021S 1) c4021t.values = true := by
  decide +kernel
noncomputable def c4021 : VerifiedNonhalting4 := ⟨c4021M,
  GhostNGram.check_neverHalts c4021M c4021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4021t_closed)⟩
noncomputable def c4022M : Machine 4 := unpackMachine4 3875677397
noncomputable def c4022t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f00f0f3c0fe3008c3e003ccfd03c70f100c4030f0c0c0cc0c4002
noncomputable def c4022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4022t⟩
theorem c4022t_closed : every (GhostNGram.checkLocal c4022M c4022S 1) c4022t.values = true := by
  decide +kernel
noncomputable def c4022 : VerifiedNonhalting4 := ⟨c4022M,
  GhostNGram.check_neverHalts c4022M c4022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4022t_closed)⟩
noncomputable def c4023M : Machine 4 := unpackMachine4 3875837397
noncomputable def c4023t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc3e03f800f03c4cfd00c3c303030002
noncomputable def c4023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4023t⟩
theorem c4023t_closed : every (GhostNGram.checkLocal c4023M c4023S 1) c4023t.values = true := by
  decide +kernel
noncomputable def c4023 : VerifiedNonhalting4 := ⟨c4023M,
  GhostNGram.check_neverHalts c4023M c4023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4023t_closed)⟩
noncomputable def c4024M : Machine 4 := unpackMachine4 3876317397
noncomputable def c4024t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc3e03f800f03c4cfd00c3c303030002
noncomputable def c4024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4024t⟩
theorem c4024t_closed : every (GhostNGram.checkLocal c4024M c4024S 1) c4024t.values = true := by
  decide +kernel
noncomputable def c4024 : VerifiedNonhalting4 := ⟨c4024M,
  GhostNGram.check_neverHalts c4024M c4024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4024t_closed)⟩
noncomputable def c4025M : Machine 4 := unpackMachine4 3876637397
noncomputable def c4025t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc3e03f800f03c4cfd00c3c303030002
noncomputable def c4025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4025t⟩
theorem c4025t_closed : every (GhostNGram.checkLocal c4025M c4025S 1) c4025t.values = true := by
  decide +kernel
noncomputable def c4025 : VerifiedNonhalting4 := ⟨c4025M,
  GhostNGram.check_neverHalts c4025M c4025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4025t_closed)⟩
noncomputable def c4026M : Machine 4 := unpackMachine4 3877277397
noncomputable def c4026tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb0f133f7cfd30c7c3100c3c3030300f1
noncomputable def c4026tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c00f30f80fec3fb00f
noncomputable def c4026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4026tl c4026tr
noncomputable def c4026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4026t⟩
theorem c4026tl_closed : every (GhostNGram.checkLocal c4026M c4026S 1) c4026tl.values = true := by
  decide +kernel
theorem c4026tr_closed : every (GhostNGram.checkLocal c4026M c4026S 1) c4026tr.values = true := by
  decide +kernel
theorem c4026t_closed : every (GhostNGram.checkLocal c4026M c4026S 1) c4026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4026tl c4026tr (by decide +kernel) c4026tl_closed c4026tr_closed
noncomputable def c4026 : VerifiedNonhalting4 := ⟨c4026M,
  GhostNGram.check_neverHalts c4026M c4026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4026t_closed)⟩
noncomputable def c4027M : Machine 4 := unpackMachine4 3877437397
noncomputable def c4027tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3233f7cfd00c80f100c3c3030330f1
noncomputable def c4027tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c00f30f80fec3fb00f
noncomputable def c4027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4027tl c4027tr
noncomputable def c4027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4027t⟩
theorem c4027tl_closed : every (GhostNGram.checkLocal c4027M c4027S 1) c4027tl.values = true := by
  decide +kernel
theorem c4027tr_closed : every (GhostNGram.checkLocal c4027M c4027S 1) c4027tr.values = true := by
  decide +kernel
theorem c4027t_closed : every (GhostNGram.checkLocal c4027M c4027S 1) c4027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4027tl c4027tr (by decide +kernel) c4027tl_closed c4027tr_closed
noncomputable def c4027 : VerifiedNonhalting4 := ⟨c4027M,
  GhostNGram.check_neverHalts c4027M c4027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4027t_closed)⟩
noncomputable def c4028M : Machine 4 := unpackMachine4 3878077397
noncomputable def c4028t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc3e03f800f03c4cfd00c3c303030032
noncomputable def c4028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4028t⟩
theorem c4028t_closed : every (GhostNGram.checkLocal c4028M c4028S 1) c4028t.values = true := by
  decide +kernel
noncomputable def c4028 : VerifiedNonhalting4 := ⟨c4028M,
  GhostNGram.check_neverHalts c4028M c4028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4028t_closed)⟩
noncomputable def c4029M : Machine 4 := unpackMachine4 3878237397
noncomputable def c4029t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f0c3c0fe0fc8c3e0ff803203c4cfd3330030f0c0c0c3f300f2
noncomputable def c4029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4029t⟩
theorem c4029t_closed : every (GhostNGram.checkLocal c4029M c4029S 1) c4029t.values = true := by
  decide +kernel
noncomputable def c4029 : VerifiedNonhalting4 := ⟨c4029M,
  GhostNGram.check_neverHalts c4029M c4029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4029t_closed)⟩
noncomputable def c4030M : Machine 4 := unpackMachine4 3875357437
noncomputable def c4030t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc3e03f80f100c3c3030f0cfd
noncomputable def c4030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4030t⟩
theorem c4030t_closed : every (GhostNGram.checkLocal c4030M c4030S 1) c4030t.values = true := by
  decide +kernel
noncomputable def c4030 : VerifiedNonhalting4 := ⟨c4030M,
  GhostNGram.check_neverHalts c4030M c4030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4030t_closed)⟩
noncomputable def c4031M : Machine 4 := unpackMachine4 3875517457
noncomputable def c4031tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f70f133c7cf130f3c3100c3030f0c00f1
noncomputable def c4031tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0fef008c3ef0fb0fe
noncomputable def c4031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4031tl c4031tr
noncomputable def c4031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4031t⟩
theorem c4031tl_closed : every (GhostNGram.checkLocal c4031M c4031S 1) c4031tl.values = true := by
  decide +kernel
theorem c4031tr_closed : every (GhostNGram.checkLocal c4031M c4031S 1) c4031tr.values = true := by
  decide +kernel
theorem c4031t_closed : every (GhostNGram.checkLocal c4031M c4031S 1) c4031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4031tl c4031tr (by decide +kernel) c4031tl_closed c4031tr_closed
noncomputable def c4031 : VerifiedNonhalting4 := ⟨c4031M,
  GhostNGram.check_neverHalts c4031M c4031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4031t_closed)⟩
noncomputable def c4032M : Machine 4 := unpackMachine4 3875677457
noncomputable def c4032tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c70f133f703100c3c3030f3c31
noncomputable def c4032tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0fef008c3e03f83cf
noncomputable def c4032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c4032tl c4032tr
noncomputable def c4032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4032t⟩
theorem c4032tl_closed : every (GhostNGram.checkLocal c4032M c4032S 1) c4032tl.values = true := by
  decide +kernel
theorem c4032tr_closed : every (GhostNGram.checkLocal c4032M c4032S 1) c4032tr.values = true := by
  decide +kernel
theorem c4032t_closed : every (GhostNGram.checkLocal c4032M c4032S 1) c4032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c4032tl c4032tr (by decide +kernel) c4032tl_closed c4032tr_closed
noncomputable def c4032 : VerifiedNonhalting4 := ⟨c4032M,
  GhostNGram.check_neverHalts c4032M c4032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4032t_closed)⟩
noncomputable def c4033M : Machine 4 := unpackMachine4 3875837457
noncomputable def c4033tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c3c4cfdf3f7c3100c3c3030f00f1
noncomputable def c4033tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0fef008c3e03f83cf
noncomputable def c4033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c4033tl c4033tr
noncomputable def c4033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4033t⟩
theorem c4033tl_closed : every (GhostNGram.checkLocal c4033M c4033S 1) c4033tl.values = true := by
  decide +kernel
theorem c4033tr_closed : every (GhostNGram.checkLocal c4033M c4033S 1) c4033tr.values = true := by
  decide +kernel
theorem c4033t_closed : every (GhostNGram.checkLocal c4033M c4033S 1) c4033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c4033tl c4033tr (by decide +kernel) c4033tl_closed c4033tr_closed
noncomputable def c4033 : VerifiedNonhalting4 := ⟨c4033M,
  GhostNGram.check_neverHalts c4033M c4033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4033t_closed)⟩
noncomputable def c4034M : Machine 4 := unpackMachine4 3876317457
noncomputable def c4034tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f1c3c7c3c00c3c3030f3c31
noncomputable def c4034tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0fef008c3e03f83cf
noncomputable def c4034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4034tl c4034tr
noncomputable def c4034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4034t⟩
theorem c4034tl_closed : every (GhostNGram.checkLocal c4034M c4034S 1) c4034tl.values = true := by
  decide +kernel
theorem c4034tr_closed : every (GhostNGram.checkLocal c4034M c4034S 1) c4034tr.values = true := by
  decide +kernel
theorem c4034t_closed : every (GhostNGram.checkLocal c4034M c4034S 1) c4034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4034tl c4034tr (by decide +kernel) c4034tl_closed c4034tr_closed
noncomputable def c4034 : VerifiedNonhalting4 := ⟨c4034M,
  GhostNGram.check_neverHalts c4034M c4034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4034t_closed)⟩
noncomputable def c4035M : Machine 4 := unpackMachine4 3876637457
noncomputable def c4035tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70f133f7c3100c3c3030f00f1
noncomputable def c4035tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0fe30fbc3e03f83cf
noncomputable def c4035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c4035tl c4035tr
noncomputable def c4035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4035t⟩
theorem c4035tl_closed : every (GhostNGram.checkLocal c4035M c4035S 1) c4035tl.values = true := by
  decide +kernel
theorem c4035tr_closed : every (GhostNGram.checkLocal c4035M c4035S 1) c4035tr.values = true := by
  decide +kernel
theorem c4035t_closed : every (GhostNGram.checkLocal c4035M c4035S 1) c4035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c4035tl c4035tr (by decide +kernel) c4035tl_closed c4035tr_closed
noncomputable def c4035 : VerifiedNonhalting4 := ⟨c4035M,
  GhostNGram.check_neverHalts c4035M c4035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4035t_closed)⟩
noncomputable def c4036M : Machine 4 := unpackMachine4 3877117457
noncomputable def c4036t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3f0fe30f80fe0f3fcfdc3c4cfdf0c4030f0c0c3c03c7c32
noncomputable def c4036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4036t⟩
theorem c4036t_closed : every (GhostNGram.checkLocal c4036M c4036S 1) c4036t.values = true := by
  decide +kernel
noncomputable def c4036 : VerifiedNonhalting4 := ⟨c4036M,
  GhostNGram.check_neverHalts c4036M c4036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4036t_closed)⟩
noncomputable def c4037M : Machine 4 := unpackMachine4 3877277457
noncomputable def c4037t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3f0fe30f80fe0f3fcfdc3c4cfdf0c4030f0c0c3c03c7c32
noncomputable def c4037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4037t⟩
theorem c4037t_closed : every (GhostNGram.checkLocal c4037M c4037S 1) c4037t.values = true := by
  decide +kernel
noncomputable def c4037 : VerifiedNonhalting4 := ⟨c4037M,
  GhostNGram.check_neverHalts c4037M c4037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4037t_closed)⟩
noncomputable def c4038M : Machine 4 := unpackMachine4 3877437457
noncomputable def c4038t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3f0fe30f80fe0f3fcfdc3c4cfdf0c4030f0c0c3c03c7c32
noncomputable def c4038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4038t⟩
theorem c4038t_closed : every (GhostNGram.checkLocal c4038M c4038S 1) c4038t.values = true := by
  decide +kernel
noncomputable def c4038 : VerifiedNonhalting4 := ⟨c4038M,
  GhostNGram.check_neverHalts c4038M c4038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4038t_closed)⟩
noncomputable def c4039M : Machine 4 := unpackMachine4 3878077457
noncomputable def c4039t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3f0fe30f80fe0f3fcfdc3c4cfdf0c4030f0c0c3c03c7c32
noncomputable def c4039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4039t⟩
theorem c4039t_closed : every (GhostNGram.checkLocal c4039M c4039S 1) c4039t.values = true := by
  decide +kernel
noncomputable def c4039 : VerifiedNonhalting4 := ⟨c4039M,
  GhostNGram.check_neverHalts c4039M c4039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4039t_closed)⟩
noncomputable def c4040M : Machine 4 := unpackMachine4 3878237457
noncomputable def c4040tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c70f133f7c3c00c3c3030f3c31
noncomputable def c4040tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3ccfe30f80fec3fbcfe
noncomputable def c4040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4040tl c4040tr
noncomputable def c4040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4040t⟩
theorem c4040tl_closed : every (GhostNGram.checkLocal c4040M c4040S 1) c4040tl.values = true := by
  decide +kernel
theorem c4040tr_closed : every (GhostNGram.checkLocal c4040M c4040S 1) c4040tr.values = true := by
  decide +kernel
theorem c4040t_closed : every (GhostNGram.checkLocal c4040M c4040S 1) c4040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4040tl c4040tr (by decide +kernel) c4040tl_closed c4040tr_closed
noncomputable def c4040 : VerifiedNonhalting4 := ⟨c4040M,
  GhostNGram.check_neverHalts c4040M c4040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4040t_closed)⟩
noncomputable def c4041M : Machine 4 := unpackMachine4 3875517477
noncomputable def c4041tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc3c4cf1f3c4c3c00c3030f0c00f1
noncomputable def c4041tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0fef008c3ef0fb0fe
noncomputable def c4041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4041tl c4041tr
noncomputable def c4041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4041t⟩
theorem c4041tl_closed : every (GhostNGram.checkLocal c4041M c4041S 1) c4041tl.values = true := by
  decide +kernel
theorem c4041tr_closed : every (GhostNGram.checkLocal c4041M c4041S 1) c4041tr.values = true := by
  decide +kernel
theorem c4041t_closed : every (GhostNGram.checkLocal c4041M c4041S 1) c4041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4041tl c4041tr (by decide +kernel) c4041tl_closed c4041tr_closed
noncomputable def c4041 : VerifiedNonhalting4 := ⟨c4041M,
  GhostNGram.check_neverHalts c4041M c4041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4041t_closed)⟩
noncomputable def c4042M : Machine 4 := unpackMachine4 3875677477
noncomputable def c4042tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70f133f703100c3c3030f00f1
noncomputable def c4042tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0fef008c3e03f83cf
noncomputable def c4042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c4042tl c4042tr
noncomputable def c4042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4042t⟩
theorem c4042tl_closed : every (GhostNGram.checkLocal c4042M c4042S 1) c4042tl.values = true := by
  decide +kernel
theorem c4042tr_closed : every (GhostNGram.checkLocal c4042M c4042S 1) c4042tr.values = true := by
  decide +kernel
theorem c4042t_closed : every (GhostNGram.checkLocal c4042M c4042S 1) c4042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c4042tl c4042tr (by decide +kernel) c4042tl_closed c4042tr_closed
noncomputable def c4042 : VerifiedNonhalting4 := ⟨c4042M,
  GhostNGram.check_neverHalts c4042M c4042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4042t_closed)⟩
noncomputable def c4043M : Machine 4 := unpackMachine4 3875837477
noncomputable def c4043tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x8cfdf3f40f100c3c3030f30f1
noncomputable def c4043tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0fef008c3e03f83cf
noncomputable def c4043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c4043tl c4043tr
noncomputable def c4043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4043t⟩
theorem c4043tl_closed : every (GhostNGram.checkLocal c4043M c4043S 1) c4043tl.values = true := by
  decide +kernel
theorem c4043tr_closed : every (GhostNGram.checkLocal c4043M c4043S 1) c4043tr.values = true := by
  decide +kernel
theorem c4043t_closed : every (GhostNGram.checkLocal c4043M c4043S 1) c4043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c4043tl c4043tr (by decide +kernel) c4043tl_closed c4043tr_closed
noncomputable def c4043 : VerifiedNonhalting4 := ⟨c4043M,
  GhostNGram.check_neverHalts c4043M c4043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4043t_closed)⟩
noncomputable def c4044M : Machine 4 := unpackMachine4 3876317477
noncomputable def c4044t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff008c3e03f80f100c3c3030f0cfd
noncomputable def c4044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4044t⟩
theorem c4044t_closed : every (GhostNGram.checkLocal c4044M c4044S 1) c4044t.values = true := by
  decide +kernel
noncomputable def c4044 : VerifiedNonhalting4 := ⟨c4044M,
  GhostNGram.check_neverHalts c4044M c4044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4044t_closed)⟩
noncomputable def c4045M : Machine 4 := unpackMachine4 3876637477
noncomputable def c4045t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff008c3e03f80f100c3c3030f0cfd
noncomputable def c4045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4045t⟩
theorem c4045t_closed : every (GhostNGram.checkLocal c4045M c4045S 1) c4045t.values = true := by
  decide +kernel
noncomputable def c4045 : VerifiedNonhalting4 := ⟨c4045M,
  GhostNGram.check_neverHalts c4045M c4045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4045t_closed)⟩
noncomputable def c4046M : Machine 4 := unpackMachine4 3877117477
noncomputable def c4046t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcfc3f8c3e03f83cff3f70f133f4c3c00c3c3003c7c32
noncomputable def c4046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4046t⟩
theorem c4046t_closed : every (GhostNGram.checkLocal c4046M c4046S 1) c4046t.values = true := by
  decide +kernel
noncomputable def c4046 : VerifiedNonhalting4 := ⟨c4046M,
  GhostNGram.check_neverHalts c4046M c4046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4046t_closed)⟩
noncomputable def c4047M : Machine 4 := unpackMachine4 3877277477
noncomputable def c4047t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3f0fe30f80fe0f3fcfdc3c4cfdf0c4030f0c0c3c03c7c32
noncomputable def c4047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4047t⟩
theorem c4047t_closed : every (GhostNGram.checkLocal c4047M c4047S 1) c4047t.values = true := by
  decide +kernel
noncomputable def c4047 : VerifiedNonhalting4 := ⟨c4047M,
  GhostNGram.check_neverHalts c4047M c4047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4047t_closed)⟩
noncomputable def c4048M : Machine 4 := unpackMachine4 3877437477
noncomputable def c4048t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcfc3f8c3e03f83cff3f70f133f4c3c00c3c3003c7c32
noncomputable def c4048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4048t⟩
theorem c4048t_closed : every (GhostNGram.checkLocal c4048M c4048S 1) c4048t.values = true := by
  decide +kernel
noncomputable def c4048 : VerifiedNonhalting4 := ⟨c4048M,
  GhostNGram.check_neverHalts c4048M c4048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4048t_closed)⟩
noncomputable def c4049M : Machine 4 := unpackMachine4 3877917477
noncomputable def c4049tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c70f133f4cfc00c3c3030f3cfc
noncomputable def c4049tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0fe30fbc3e03f83cf
noncomputable def c4049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4049tl c4049tr
noncomputable def c4049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4049t⟩
theorem c4049tl_closed : every (GhostNGram.checkLocal c4049M c4049S 1) c4049tl.values = true := by
  decide +kernel
theorem c4049tr_closed : every (GhostNGram.checkLocal c4049M c4049S 1) c4049tr.values = true := by
  decide +kernel
theorem c4049t_closed : every (GhostNGram.checkLocal c4049M c4049S 1) c4049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4049tl c4049tr (by decide +kernel) c4049tl_closed c4049tr_closed
noncomputable def c4049 : VerifiedNonhalting4 := ⟨c4049M,
  GhostNGram.check_neverHalts c4049M c4049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4049t_closed)⟩
noncomputable def c4050M : Machine 4 := unpackMachine4 3878077477
noncomputable def c4050t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff0c8c3e03f80f100c3c3030f0cfd
noncomputable def c4050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4050t⟩
theorem c4050t_closed : every (GhostNGram.checkLocal c4050M c4050S 1) c4050t.values = true := by
  decide +kernel
noncomputable def c4050 : VerifiedNonhalting4 := ⟨c4050M,
  GhostNGram.check_neverHalts c4050M c4050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4050t_closed)⟩
noncomputable def c4051M : Machine 4 := unpackMachine4 3878237477
noncomputable def c4051tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32c3c4cfdf3f7c3c00c3c3030f00f1
noncomputable def c4051tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fcfe03fb0fe33f83cf
noncomputable def c4051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c4051tl c4051tr
noncomputable def c4051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4051t⟩
theorem c4051tl_closed : every (GhostNGram.checkLocal c4051M c4051S 1) c4051tl.values = true := by
  decide +kernel
theorem c4051tr_closed : every (GhostNGram.checkLocal c4051M c4051S 1) c4051tr.values = true := by
  decide +kernel
theorem c4051t_closed : every (GhostNGram.checkLocal c4051M c4051S 1) c4051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c4051tl c4051tr (by decide +kernel) c4051tl_closed c4051tr_closed
noncomputable def c4051 : VerifiedNonhalting4 := ⟨c4051M,
  GhostNGram.check_neverHalts c4051M c4051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4051t_closed)⟩
noncomputable def c4052M : Machine 4 := unpackMachine4 3939357497
noncomputable def c4052tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc3c4cf1f3c4c3c00c3030f0c00f1
noncomputable def c4052tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3f0fe30fbc3e03fbc03
noncomputable def c4052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4052tl c4052tr
noncomputable def c4052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4052t⟩
theorem c4052tl_closed : every (GhostNGram.checkLocal c4052M c4052S 1) c4052tl.values = true := by
  decide +kernel
theorem c4052tr_closed : every (GhostNGram.checkLocal c4052M c4052S 1) c4052tr.values = true := by
  decide +kernel
theorem c4052t_closed : every (GhostNGram.checkLocal c4052M c4052S 1) c4052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4052tl c4052tr (by decide +kernel) c4052tl_closed c4052tr_closed
noncomputable def c4052 : VerifiedNonhalting4 := ⟨c4052M,
  GhostNGram.check_neverHalts c4052M c4052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4052t_closed)⟩
noncomputable def c4053M : Machine 4 := unpackMachine4 4131357497
noncomputable def c4053tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f8cfdf3f40f100c3c3030f30f1
noncomputable def c4053tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fc03c3f8003c00c3cf
noncomputable def c4053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c4053tl c4053tr
noncomputable def c4053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4053t⟩
theorem c4053tl_closed : every (GhostNGram.checkLocal c4053M c4053S 1) c4053tl.values = true := by
  decide +kernel
theorem c4053tr_closed : every (GhostNGram.checkLocal c4053M c4053S 1) c4053tr.values = true := by
  decide +kernel
theorem c4053t_closed : every (GhostNGram.checkLocal c4053M c4053S 1) c4053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c4053tl c4053tr (by decide +kernel) c4053tl_closed c4053tr_closed
noncomputable def c4053 : VerifiedNonhalting4 := ⟨c4053M,
  GhostNGram.check_neverHalts c4053M c4053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4053t_closed)⟩
noncomputable def c4054M : Machine 4 := unpackMachine4 4259357497
noncomputable def c4054t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf30f80fef00c0f100c3c3030f0cfd
noncomputable def c4054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4054t⟩
theorem c4054t_closed : every (GhostNGram.checkLocal c4054M c4054S 1) c4054t.values = true := by
  decide +kernel
noncomputable def c4054 : VerifiedNonhalting4 := ⟨c4054M,
  GhostNGram.check_neverHalts c4054M c4054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4054t_closed)⟩
noncomputable def c4055M : Machine 4 := unpackMachine4 4387357497
noncomputable def c4055t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf30f80fef00c0f100c3c3030f0cfd
noncomputable def c4055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4055t⟩
theorem c4055t_closed : every (GhostNGram.checkLocal c4055M c4055S 1) c4055t.values = true := by
  decide +kernel
noncomputable def c4055 : VerifiedNonhalting4 := ⟨c4055M,
  GhostNGram.check_neverHalts c4055M c4055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4055t_closed)⟩
noncomputable def c4056M : Machine 4 := unpackMachine4 4579357497
noncomputable def c4056t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff0cc0fec3f83cff3f70f133f4c3c00c3c3003c4c3e
noncomputable def c4056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4056t⟩
theorem c4056t_closed : every (GhostNGram.checkLocal c4056M c4056S 1) c4056t.values = true := by
  decide +kernel
noncomputable def c4056 : VerifiedNonhalting4 := ⟨c4056M,
  GhostNGram.check_neverHalts c4056M c4056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4056t_closed)⟩
noncomputable def c4057M : Machine 4 := unpackMachine4 4771357497
noncomputable def c4057t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff0cc0fec3f83cff3f70f133f4c3c00c3c3003c4c3e
noncomputable def c4057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4057t⟩
theorem c4057t_closed : every (GhostNGram.checkLocal c4057M c4057S 1) c4057t.values = true := by
  decide +kernel
noncomputable def c4057 : VerifiedNonhalting4 := ⟨c4057M,
  GhostNGram.check_neverHalts c4057M c4057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4057t_closed)⟩
noncomputable def c4058M : Machine 4 := unpackMachine4 4963357497
noncomputable def c4058t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf30f80fef0cc0f100c3c3030f0cfd
noncomputable def c4058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4058t⟩
theorem c4058t_closed : every (GhostNGram.checkLocal c4058M c4058S 1) c4058t.values = true := by
  decide +kernel
noncomputable def c4058 : VerifiedNonhalting4 := ⟨c4058M,
  GhostNGram.check_neverHalts c4058M c4058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4058t_closed)⟩
noncomputable def c4059M : Machine 4 := unpackMachine4 5027357497
noncomputable def c4059tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ec3c4cfdf3f7c3c00c3c3030f00f1
noncomputable def c4059tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fc33c3f8cfef3f83cf
noncomputable def c4059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c4059tl c4059tr
noncomputable def c4059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4059t⟩
theorem c4059tl_closed : every (GhostNGram.checkLocal c4059M c4059S 1) c4059tl.values = true := by
  decide +kernel
theorem c4059tr_closed : every (GhostNGram.checkLocal c4059M c4059S 1) c4059tr.values = true := by
  decide +kernel
theorem c4059t_closed : every (GhostNGram.checkLocal c4059M c4059S 1) c4059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c4059tl c4059tr (by decide +kernel) c4059tl_closed c4059tr_closed
noncomputable def c4059 : VerifiedNonhalting4 := ⟨c4059M,
  GhostNGram.check_neverHalts c4059M c4059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4059t_closed)⟩
noncomputable def c4060M : Machine 4 := unpackMachine4 3875357537
noncomputable def c4060tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc30f3c3c00c3c300fc00fc
noncomputable def c4060tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33f83fe3ff8c3e03c43f133f40fe
noncomputable def c4060t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c4060tl c4060tr
noncomputable def c4060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4060t⟩
theorem c4060tl_closed : every (GhostNGram.checkLocal c4060M c4060S 1) c4060tl.values = true := by
  decide +kernel
theorem c4060tr_closed : every (GhostNGram.checkLocal c4060M c4060S 1) c4060tr.values = true := by
  decide +kernel
theorem c4060t_closed : every (GhostNGram.checkLocal c4060M c4060S 1) c4060t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c4060tl c4060tr (by decide +kernel) c4060tl_closed c4060tr_closed
noncomputable def c4060 : VerifiedNonhalting4 := ⟨c4060M,
  GhostNGram.check_neverHalts c4060M c4060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4060t_closed)⟩
noncomputable def c4061M : Machine 4 := unpackMachine4 4131357557
noncomputable def c4061t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c0fe00f8c3e0f0c0f103f7c3000c0c3030f0cfd
noncomputable def c4061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4061t⟩
theorem c4061t_closed : every (GhostNGram.checkLocal c4061M c4061S 1) c4061t.values = true := by
  decide +kernel
noncomputable def c4061 : VerifiedNonhalting4 := ⟨c4061M,
  GhostNGram.check_neverHalts c4061M c4061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4061t_closed)⟩
noncomputable def c4062M : Machine 4 := unpackMachine4 4451357557
noncomputable def c4062tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf103f4f3c33f0ffcf3c3ff000c3c30fcc0c3c
noncomputable def c4062tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c0030c0c3c33cf80fe0ff4ffd30f83fe
noncomputable def c4062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4062tl c4062tr
noncomputable def c4062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4062t⟩
theorem c4062tl_closed : every (GhostNGram.checkLocal c4062M c4062S 1) c4062tl.values = true := by
  decide +kernel
theorem c4062tr_closed : every (GhostNGram.checkLocal c4062M c4062S 1) c4062tr.values = true := by
  decide +kernel
theorem c4062t_closed : every (GhostNGram.checkLocal c4062M c4062S 1) c4062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4062tl c4062tr (by decide +kernel) c4062tl_closed c4062tr_closed
noncomputable def c4062 : VerifiedNonhalting4 := ⟨c4062M,
  GhostNGram.check_neverHalts c4062M c4062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4062t_closed)⟩
noncomputable def c4063M : Machine 4 := unpackMachine4 4771357557
noncomputable def c4063tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f8c3ec3f4cfdf3f40f1c3c7c3000c0c3030f00fd
noncomputable def c4063tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fccf0f3f3cf3fcfff3c3f83f3cfccccf
noncomputable def c4063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c4063tl c4063tr
noncomputable def c4063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4063t⟩
theorem c4063tl_closed : every (GhostNGram.checkLocal c4063M c4063S 1) c4063tl.values = true := by
  decide +kernel
theorem c4063tr_closed : every (GhostNGram.checkLocal c4063M c4063S 1) c4063tr.values = true := by
  decide +kernel
theorem c4063t_closed : every (GhostNGram.checkLocal c4063M c4063S 1) c4063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c4063tl c4063tr (by decide +kernel) c4063tl_closed c4063tr_closed
noncomputable def c4063 : VerifiedNonhalting4 := ⟨c4063M,
  GhostNGram.check_neverHalts c4063M c4063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4063t_closed)⟩
noncomputable def c4064M : Machine 4 := unpackMachine4 3875357577
noncomputable def c4064t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc3e03f80f100c3c3030f0cfd
noncomputable def c4064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4064t⟩
theorem c4064t_closed : every (GhostNGram.checkLocal c4064M c4064S 1) c4064t.values = true := by
  decide +kernel
noncomputable def c4064 : VerifiedNonhalting4 := ⟨c4064M,
  GhostNGram.check_neverHalts c4064M c4064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4064t_closed)⟩
noncomputable def c4065M : Machine 4 := unpackMachine4 4131357597
noncomputable def c4065t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c0fe00f8c3e0f0c0f103f7c3000c0c3030f0cfd
noncomputable def c4065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4065t⟩
theorem c4065t_closed : every (GhostNGram.checkLocal c4065M c4065S 1) c4065t.values = true := by
  decide +kernel
noncomputable def c4065 : VerifiedNonhalting4 := ⟨c4065M,
  GhostNGram.check_neverHalts c4065M c4065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4065t_closed)⟩
noncomputable def c4066M : Machine 4 := unpackMachine4 4451357597
noncomputable def c4066tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff00f13cf3ff030f0cfcf3c3f3033c3c3000c0c303cc0ff0
noncomputable def c4066tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0c0c3fe000c3c33cf8c3e0cf8ffd33f43fd00f80fe
noncomputable def c4066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c4066tl c4066tr
noncomputable def c4066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4066t⟩
theorem c4066tl_closed : every (GhostNGram.checkLocal c4066M c4066S 1) c4066tl.values = true := by
  decide +kernel
theorem c4066tr_closed : every (GhostNGram.checkLocal c4066M c4066S 1) c4066tr.values = true := by
  decide +kernel
theorem c4066t_closed : every (GhostNGram.checkLocal c4066M c4066S 1) c4066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c4066tl c4066tr (by decide +kernel) c4066tl_closed c4066tr_closed
noncomputable def c4066 : VerifiedNonhalting4 := ⟨c4066M,
  GhostNGram.check_neverHalts c4066M c4066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4066t_closed)⟩
noncomputable def c4067M : Machine 4 := unpackMachine4 4771357597
noncomputable def c4067tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303e30fbcfdc3f4cfd00f80f1c3c7c3000c0c3030f00fd
noncomputable def c4067tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3fff3033f3f3c3f83f33fcf0cf
noncomputable def c4067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c4067tl c4067tr
noncomputable def c4067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4067t⟩
theorem c4067tl_closed : every (GhostNGram.checkLocal c4067M c4067S 1) c4067tl.values = true := by
  decide +kernel
theorem c4067tr_closed : every (GhostNGram.checkLocal c4067M c4067S 1) c4067tr.values = true := by
  decide +kernel
theorem c4067t_closed : every (GhostNGram.checkLocal c4067M c4067S 1) c4067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c4067tl c4067tr (by decide +kernel) c4067tl_closed c4067tr_closed
noncomputable def c4067 : VerifiedNonhalting4 := ⟨c4067M,
  GhostNGram.check_neverHalts c4067M c4067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4067t_closed)⟩
noncomputable def c4068M : Machine 4 := unpackMachine4 5219357217
noncomputable def c4068t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf000c00f033ccfd00c3c3003c4c3e
noncomputable def c4068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4068t⟩
theorem c4068t_closed : every (GhostNGram.checkLocal c4068M c4068S 1) c4068t.values = true := by
  decide +kernel
noncomputable def c4068 : VerifiedNonhalting4 := ⟨c4068M,
  GhostNGram.check_neverHalts c4068M c4068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4068t_closed)⟩
noncomputable def c4069M : Machine 4 := unpackMachine4 5283517217
noncomputable def c4069tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f4cf1f3c4cfd00c40f100c3030f0c30f1
noncomputable def c4069tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcf003c0cf30fbc3e000f0cf
noncomputable def c4069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c4069tl c4069tr
noncomputable def c4069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4069t⟩
theorem c4069tl_closed : every (GhostNGram.checkLocal c4069M c4069S 1) c4069tl.values = true := by
  decide +kernel
theorem c4069tr_closed : every (GhostNGram.checkLocal c4069M c4069S 1) c4069tr.values = true := by
  decide +kernel
theorem c4069t_closed : every (GhostNGram.checkLocal c4069M c4069S 1) c4069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c4069tl c4069tr (by decide +kernel) c4069tl_closed c4069tr_closed
noncomputable def c4069 : VerifiedNonhalting4 := ⟨c4069M,
  GhostNGram.check_neverHalts c4069M c4069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4069t_closed)⟩
noncomputable def c4070M : Machine 4 := unpackMachine4 5283677217
noncomputable def c4070t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf003cc3e000c0cf33f40f1c3c403100c3c30c0c4c02
noncomputable def c4070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4070t⟩
theorem c4070t_closed : every (GhostNGram.checkLocal c4070M c4070S 1) c4070t.values = true := by
  decide +kernel
noncomputable def c4070 : VerifiedNonhalting4 := ⟨c4070M,
  GhostNGram.check_neverHalts c4070M c4070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4070t_closed)⟩
noncomputable def c4071M : Machine 4 := unpackMachine4 5283837217
noncomputable def c4071t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cf033c3cf000cc0230f800f000b0f133f403100c3c3003c7002
noncomputable def c4071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4071t⟩
theorem c4071t_closed : every (GhostNGram.checkLocal c4071M c4071S 1) c4071t.values = true := by
  decide +kernel
noncomputable def c4071 : VerifiedNonhalting4 := ⟨c4071M,
  GhostNGram.check_neverHalts c4071M c4071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4071t_closed)⟩
noncomputable def c4072M : Machine 4 := unpackMachine4 5283997217
noncomputable def c4072t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf003c003c00c0cf300b0f133f403100c3c3003c4c3e
noncomputable def c4072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4072t⟩
theorem c4072t_closed : every (GhostNGram.checkLocal c4072M c4072S 1) c4072t.values = true := by
  decide +kernel
noncomputable def c4072 : VerifiedNonhalting4 := ⟨c4072M,
  GhostNGram.check_neverHalts c4072M c4072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4072t_closed)⟩
noncomputable def c4073M : Machine 4 := unpackMachine4 5284477217
noncomputable def c4073t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c0c330f8003003c03d33f403100c3c3003c4c02
noncomputable def c4073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4073t⟩
theorem c4073t_closed : every (GhostNGram.checkLocal c4073M c4073S 1) c4073t.values = true := by
  decide +kernel
noncomputable def c4073 : VerifiedNonhalting4 := ⟨c4073M,
  GhostNGram.check_neverHalts c4073M c4073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4073t_closed)⟩
noncomputable def c4074M : Machine 4 := unpackMachine4 5284637217
noncomputable def c4074t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf003c0cf000c03e30f83c333f40f103f7c3000c0c3000c4c02
noncomputable def c4074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4074t⟩
theorem c4074t_closed : every (GhostNGram.checkLocal c4074M c4074S 1) c4074t.values = true := by
  decide +kernel
noncomputable def c4074 : VerifiedNonhalting4 := ⟨c4074M,
  GhostNGram.check_neverHalts c4074M c4074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4074t_closed)⟩
noncomputable def c4075M : Machine 4 := unpackMachine4 5284797217
noncomputable def c4075t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3cc3e000c00f03c4cfd00c3c3000c4c02
noncomputable def c4075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4075t⟩
theorem c4075t_closed : every (GhostNGram.checkLocal c4075M c4075S 1) c4075t.values = true := by
  decide +kernel
noncomputable def c4075 : VerifiedNonhalting4 := ⟨c4075M,
  GhostNGram.check_neverHalts c4075M c4075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4075t_closed)⟩
noncomputable def c4076M : Machine 4 := unpackMachine4 5285117217
noncomputable def c4076t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3cc3e000c00f03c4cfd00c3c3000c4c32
noncomputable def c4076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4076t⟩
theorem c4076t_closed : every (GhostNGram.checkLocal c4076M c4076S 1) c4076t.values = true := by
  decide +kernel
noncomputable def c4076 : VerifiedNonhalting4 := ⟨c4076M,
  GhostNGram.check_neverHalts c4076M c4076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4076t_closed)⟩
noncomputable def c4077M : Machine 4 := unpackMachine4 5285277217
noncomputable def c4077tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3c4cfdf3f7c3100c3c3000c40f1
noncomputable def c4077tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cf30f8003003f0cf
noncomputable def c4077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4077tl c4077tr
noncomputable def c4077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4077t⟩
theorem c4077tl_closed : every (GhostNGram.checkLocal c4077M c4077S 1) c4077tl.values = true := by
  decide +kernel
theorem c4077tr_closed : every (GhostNGram.checkLocal c4077M c4077S 1) c4077tr.values = true := by
  decide +kernel
theorem c4077t_closed : every (GhostNGram.checkLocal c4077M c4077S 1) c4077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4077tl c4077tr (by decide +kernel) c4077tl_closed c4077tr_closed
noncomputable def c4077 : VerifiedNonhalting4 := ⟨c4077M,
  GhostNGram.check_neverHalts c4077M c4077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4077t_closed)⟩
noncomputable def c4078M : Machine 4 := unpackMachine4 5285437217
noncomputable def c4078tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3233f7cfd30c80f100c3c3000c70f1
noncomputable def c4078tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0cf000c00f033c3cf
noncomputable def c4078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c4078tl c4078tr
noncomputable def c4078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4078t⟩
theorem c4078tl_closed : every (GhostNGram.checkLocal c4078M c4078S 1) c4078tl.values = true := by
  decide +kernel
theorem c4078tr_closed : every (GhostNGram.checkLocal c4078M c4078S 1) c4078tr.values = true := by
  decide +kernel
theorem c4078t_closed : every (GhostNGram.checkLocal c4078M c4078S 1) c4078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c4078tl c4078tr (by decide +kernel) c4078tl_closed c4078tr_closed
noncomputable def c4078 : VerifiedNonhalting4 := ⟨c4078M,
  GhostNGram.check_neverHalts c4078M c4078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4078t_closed)⟩
noncomputable def c4079M : Machine 4 := unpackMachine4 5285597217
noncomputable def c4079tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3c4cfdf3f703100c3c3000c40f1
noncomputable def c4079tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cf000fc03003f0cf
noncomputable def c4079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c4079tl c4079tr
noncomputable def c4079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4079t⟩
theorem c4079tl_closed : every (GhostNGram.checkLocal c4079M c4079S 1) c4079tl.values = true := by
  decide +kernel
theorem c4079tr_closed : every (GhostNGram.checkLocal c4079M c4079S 1) c4079tr.values = true := by
  decide +kernel
theorem c4079t_closed : every (GhostNGram.checkLocal c4079M c4079S 1) c4079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c4079tl c4079tr (by decide +kernel) c4079tl_closed c4079tr_closed
noncomputable def c4079 : VerifiedNonhalting4 := ⟨c4079M,
  GhostNGram.check_neverHalts c4079M c4079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4079t_closed)⟩
noncomputable def c4080M : Machine 4 := unpackMachine4 5286077217
noncomputable def c4080t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c3c330f8003003c0fd33f403100c3c3003c4c32
noncomputable def c4080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4080t⟩
theorem c4080t_closed : every (GhostNGram.checkLocal c4080M c4080S 1) c4080t.values = true := by
  decide +kernel
noncomputable def c4080 : VerifiedNonhalting4 := ⟨c4080M,
  GhostNGram.check_neverHalts c4080M c4080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4080t_closed)⟩
noncomputable def c4081M : Machine 4 := unpackMachine4 5286397217
noncomputable def c4081t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3cc3e000c00f03c4cfd00c3c3000c4c32
noncomputable def c4081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4081t⟩
theorem c4081t_closed : every (GhostNGram.checkLocal c4081M c4081S 1) c4081t.values = true := by
  decide +kernel
noncomputable def c4081 : VerifiedNonhalting4 := ⟨c4081M,
  GhostNGram.check_neverHalts c4081M c4081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4081t_closed)⟩
noncomputable def c4082M : Machine 4 := unpackMachine4 5347517217
noncomputable def c4082t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c003003c0cf33f400200c3c3003c4c3e
noncomputable def c4082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4082t⟩
theorem c4082t_closed : every (GhostNGram.checkLocal c4082M c4082S 1) c4082t.values = true := by
  decide +kernel
noncomputable def c4082 : VerifiedNonhalting4 := ⟨c4082M,
  GhostNGram.check_neverHalts c4082M c4082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4082t_closed)⟩
noncomputable def c4083M : Machine 4 := unpackMachine4 5347677217
noncomputable def c4083t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cf033c3cf000cc0230f800f33f40f1c3c403100c3c30c0c4002
noncomputable def c4083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4083t⟩
theorem c4083t_closed : every (GhostNGram.checkLocal c4083M c4083S 1) c4083t.values = true := by
  decide +kernel
noncomputable def c4083 : VerifiedNonhalting4 := ⟨c4083M,
  GhostNGram.check_neverHalts c4083M c4083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4083t_closed)⟩
noncomputable def c4084M : Machine 4 := unpackMachine4 5347837217
noncomputable def c4084t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c003003c0cf33f400200c3c3003c4c3e
noncomputable def c4084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4084t⟩
theorem c4084t_closed : every (GhostNGram.checkLocal c4084M c4084S 1) c4084t.values = true := by
  decide +kernel
noncomputable def c4084 : VerifiedNonhalting4 := ⟨c4084M,
  GhostNGram.check_neverHalts c4084M c4084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4084t_closed)⟩
noncomputable def c4085M : Machine 4 := unpackMachine4 5347997217
noncomputable def c4085t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c003003c0cf33f400200c3c3003c4c3e
noncomputable def c4085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4085t⟩
theorem c4085t_closed : every (GhostNGram.checkLocal c4085M c4085S 1) c4085t.values = true := by
  decide +kernel
noncomputable def c4085 : VerifiedNonhalting4 := ⟨c4085M,
  GhostNGram.check_neverHalts c4085M c4085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4085t_closed)⟩
noncomputable def c4086M : Machine 4 := unpackMachine4 5348317217
noncomputable def c4086t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c003003c0cf33f400200c3c3003c4c3e
noncomputable def c4086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4086t⟩
theorem c4086t_closed : every (GhostNGram.checkLocal c4086M c4086S 1) c4086t.values = true := by
  decide +kernel
noncomputable def c4086 : VerifiedNonhalting4 := ⟨c4086M,
  GhostNGram.check_neverHalts c4086M c4086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4086t_closed)⟩
noncomputable def c4087M : Machine 4 := unpackMachine4 5348637217
noncomputable def c4087t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c003003c0cf33f400200c3c3003c4c3e
noncomputable def c4087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4087t⟩
theorem c4087t_closed : every (GhostNGram.checkLocal c4087M c4087S 1) c4087t.values = true := by
  decide +kernel
noncomputable def c4087 : VerifiedNonhalting4 := ⟨c4087M,
  GhostNGram.check_neverHalts c4087M c4087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4087t_closed)⟩
noncomputable def c4088M : Machine 4 := unpackMachine4 5348797217
noncomputable def c4088t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c003003c0cf33f400200c3c3003c4c3e
noncomputable def c4088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4088t⟩
theorem c4088t_closed : every (GhostNGram.checkLocal c4088M c4088S 1) c4088t.values = true := by
  decide +kernel
noncomputable def c4088 : VerifiedNonhalting4 := ⟨c4088M,
  GhostNGram.check_neverHalts c4088M c4088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4088t_closed)⟩
noncomputable def c4089M : Machine 4 := unpackMachine4 5349277217
noncomputable def c4089tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3c4cfdf3f7c3100c3c3030c40f1
noncomputable def c4089tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cf30f8003003f0cf
noncomputable def c4089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4089tl c4089tr
noncomputable def c4089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4089t⟩
theorem c4089tl_closed : every (GhostNGram.checkLocal c4089M c4089S 1) c4089tl.values = true := by
  decide +kernel
theorem c4089tr_closed : every (GhostNGram.checkLocal c4089M c4089S 1) c4089tr.values = true := by
  decide +kernel
theorem c4089t_closed : every (GhostNGram.checkLocal c4089M c4089S 1) c4089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4089tl c4089tr (by decide +kernel) c4089tl_closed c4089tr_closed
noncomputable def c4089 : VerifiedNonhalting4 := ⟨c4089M,
  GhostNGram.check_neverHalts c4089M c4089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4089t_closed)⟩
noncomputable def c4090M : Machine 4 := unpackMachine4 5349437217
noncomputable def c4090tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f3f403230cb0f100c3c3003c4cfd
noncomputable def c4090tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0cf000c00f033c3cf
noncomputable def c4090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c4090tl c4090tr
noncomputable def c4090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4090t⟩
theorem c4090tl_closed : every (GhostNGram.checkLocal c4090M c4090S 1) c4090tl.values = true := by
  decide +kernel
theorem c4090tr_closed : every (GhostNGram.checkLocal c4090M c4090S 1) c4090tr.values = true := by
  decide +kernel
theorem c4090t_closed : every (GhostNGram.checkLocal c4090M c4090S 1) c4090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c4090tl c4090tr (by decide +kernel) c4090tl_closed c4090tr_closed
noncomputable def c4090 : VerifiedNonhalting4 := ⟨c4090M,
  GhostNGram.check_neverHalts c4090M c4090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4090t_closed)⟩
noncomputable def c4091M : Machine 4 := unpackMachine4 5349597217
noncomputable def c4091t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf003c003300c0cfc0c8cfd00c80f100c3c30c3c4c3e
noncomputable def c4091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4091t⟩
theorem c4091t_closed : every (GhostNGram.checkLocal c4091M c4091S 1) c4091t.values = true := by
  decide +kernel
noncomputable def c4091 : VerifiedNonhalting4 := ⟨c4091M,
  GhostNGram.check_neverHalts c4091M c4091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4091t_closed)⟩
noncomputable def c4092M : Machine 4 := unpackMachine4 5350077217
noncomputable def c4092t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c003003c0cf33f403200c3c3003c4c3e
noncomputable def c4092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4092t⟩
theorem c4092t_closed : every (GhostNGram.checkLocal c4092M c4092S 1) c4092t.values = true := by
  decide +kernel
noncomputable def c4092 : VerifiedNonhalting4 := ⟨c4092M,
  GhostNGram.check_neverHalts c4092M c4092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4092t_closed)⟩
noncomputable def c4093M : Machine 4 := unpackMachine4 5350237217
noncomputable def c4093t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf30f8003003c03203c80f100c3c3033f43f2
noncomputable def c4093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4093t⟩
theorem c4093t_closed : every (GhostNGram.checkLocal c4093M c4093S 1) c4093t.values = true := by
  decide +kernel
noncomputable def c4093 : VerifiedNonhalting4 := ⟨c4093M,
  GhostNGram.check_neverHalts c4093M c4093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4093t_closed)⟩
noncomputable def c4094M : Machine 4 := unpackMachine4 5539357217
noncomputable def c4094t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf000c00f033ccfd00c3c3003c4c3e
noncomputable def c4094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4094t⟩
theorem c4094t_closed : every (GhostNGram.checkLocal c4094M c4094S 1) c4094t.values = true := by
  decide +kernel
noncomputable def c4094 : VerifiedNonhalting4 := ⟨c4094M,
  GhostNGram.check_neverHalts c4094M c4094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4094t_closed)⟩
noncomputable def c4095M : Machine 4 := unpackMachine4 5603517217
noncomputable def c4095tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f70f133c7cf100c703100c3030f0c00f1
noncomputable def c4095tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcf003c0cf30fbc3e000f0cf
noncomputable def c4095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c4095tl c4095tr
noncomputable def c4095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4095t⟩
theorem c4095tl_closed : every (GhostNGram.checkLocal c4095M c4095S 1) c4095tl.values = true := by
  decide +kernel
theorem c4095tr_closed : every (GhostNGram.checkLocal c4095M c4095S 1) c4095tr.values = true := by
  decide +kernel
theorem c4095t_closed : every (GhostNGram.checkLocal c4095M c4095S 1) c4095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c4095tl c4095tr (by decide +kernel) c4095tl_closed c4095tr_closed
noncomputable def c4095 : VerifiedNonhalting4 := ⟨c4095M,
  GhostNGram.check_neverHalts c4095M c4095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4095t_closed)⟩
noncomputable def c4096M : Machine 4 := unpackMachine4 5603677217
noncomputable def c4096t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf003cc3e000c0cf33f40f1c3c403100c3c30c0c4c02
noncomputable def c4096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4096t⟩
theorem c4096t_closed : every (GhostNGram.checkLocal c4096M c4096S 1) c4096t.values = true := by
  decide +kernel
noncomputable def c4096 : VerifiedNonhalting4 := ⟨c4096M,
  GhostNGram.check_neverHalts c4096M c4096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4096t_closed)⟩
noncomputable def c4097M : Machine 4 := unpackMachine4 5603837217
noncomputable def c4097t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3c0cf0f3c0033008c3e003c002c3c4cfdc0c4030f0c003103c7002
noncomputable def c4097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4097t⟩
theorem c4097t_closed : every (GhostNGram.checkLocal c4097M c4097S 1) c4097t.values = true := by
  decide +kernel
noncomputable def c4097 : VerifiedNonhalting4 := ⟨c4097M,
  GhostNGram.check_neverHalts c4097M c4097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4097t_closed)⟩
noncomputable def c4098M : Machine 4 := unpackMachine4 5605117217
noncomputable def c4098t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3cc3e000c00f03c4cfd00c3c3000c4c32
noncomputable def c4098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4098t⟩
theorem c4098t_closed : every (GhostNGram.checkLocal c4098M c4098S 1) c4098t.values = true := by
  decide +kernel
noncomputable def c4098 : VerifiedNonhalting4 := ⟨c4098M,
  GhostNGram.check_neverHalts c4098M c4098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4098t_closed)⟩
noncomputable def c4099M : Machine 4 := unpackMachine4 5605277217
noncomputable def c4099tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb0f133f7cfdc0c7c3100c3c3000c40f1
noncomputable def c4099tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cf30f8003003f0cf
noncomputable def c4099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4099tl c4099tr
noncomputable def c4099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4099t⟩
theorem c4099tl_closed : every (GhostNGram.checkLocal c4099M c4099S 1) c4099tl.values = true := by
  decide +kernel
theorem c4099tr_closed : every (GhostNGram.checkLocal c4099M c4099S 1) c4099tr.values = true := by
  decide +kernel
theorem c4099t_closed : every (GhostNGram.checkLocal c4099M c4099S 1) c4099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4099tl c4099tr (by decide +kernel) c4099tl_closed c4099tr_closed
noncomputable def c4099 : VerifiedNonhalting4 := ⟨c4099M,
  GhostNGram.check_neverHalts c4099M c4099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4099t_closed)⟩
noncomputable def c4100M : Machine 4 := unpackMachine4 5605437217
noncomputable def c4100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3c4cfdf3f703100c3c3000c40f1
noncomputable def c4100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cf30f8003003f0cf
noncomputable def c4100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4100tl c4100tr
noncomputable def c4100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4100t⟩
theorem c4100tl_closed : every (GhostNGram.checkLocal c4100M c4100S 1) c4100tl.values = true := by
  decide +kernel
theorem c4100tr_closed : every (GhostNGram.checkLocal c4100M c4100S 1) c4100tr.values = true := by
  decide +kernel
theorem c4100t_closed : every (GhostNGram.checkLocal c4100M c4100S 1) c4100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4100tl c4100tr (by decide +kernel) c4100tl_closed c4100tr_closed
noncomputable def c4100 : VerifiedNonhalting4 := ⟨c4100M,
  GhostNGram.check_neverHalts c4100M c4100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4100t_closed)⟩
noncomputable def c4101M : Machine 4 := unpackMachine4 5667517217
noncomputable def c4101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c003003c0cf33f400200c3c3003c4c3e
noncomputable def c4101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4101t⟩
theorem c4101t_closed : every (GhostNGram.checkLocal c4101M c4101S 1) c4101t.values = true := by
  decide +kernel
noncomputable def c4101 : VerifiedNonhalting4 := ⟨c4101M,
  GhostNGram.check_neverHalts c4101M c4101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4101t_closed)⟩
noncomputable def c4102M : Machine 4 := unpackMachine4 5667677217
noncomputable def c4102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3c0cf0f3c0033008c3e003c002c3c4cfdc0c4030f0c003103c7002
noncomputable def c4102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4102t⟩
theorem c4102t_closed : every (GhostNGram.checkLocal c4102M c4102S 1) c4102t.values = true := by
  decide +kernel
noncomputable def c4102 : VerifiedNonhalting4 := ⟨c4102M,
  GhostNGram.check_neverHalts c4102M c4102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4102t_closed)⟩
noncomputable def c4103M : Machine 4 := unpackMachine4 5667837217
noncomputable def c4103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c003003c0cf33f400200c3c3003c4c3e
noncomputable def c4103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4103t⟩
theorem c4103t_closed : every (GhostNGram.checkLocal c4103M c4103S 1) c4103t.values = true := by
  decide +kernel
noncomputable def c4103 : VerifiedNonhalting4 := ⟨c4103M,
  GhostNGram.check_neverHalts c4103M c4103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4103t_closed)⟩
noncomputable def c4104M : Machine 4 := unpackMachine4 5668317217
noncomputable def c4104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c003003c0cf33f400200c3c3003c4c3e
noncomputable def c4104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4104t⟩
theorem c4104t_closed : every (GhostNGram.checkLocal c4104M c4104S 1) c4104t.values = true := by
  decide +kernel
noncomputable def c4104 : VerifiedNonhalting4 := ⟨c4104M,
  GhostNGram.check_neverHalts c4104M c4104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4104t_closed)⟩
noncomputable def c4105M : Machine 4 := unpackMachine4 5669277217
noncomputable def c4105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c8cfdf3f4032f0c40f100c3c3030c70f1
noncomputable def c4105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cf30f8003003f0cf
noncomputable def c4105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4105tl c4105tr
noncomputable def c4105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4105t⟩
theorem c4105tl_closed : every (GhostNGram.checkLocal c4105M c4105S 1) c4105tl.values = true := by
  decide +kernel
theorem c4105tr_closed : every (GhostNGram.checkLocal c4105M c4105S 1) c4105tr.values = true := by
  decide +kernel
theorem c4105t_closed : every (GhostNGram.checkLocal c4105M c4105S 1) c4105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4105tl c4105tr (by decide +kernel) c4105tl_closed c4105tr_closed
noncomputable def c4105 : VerifiedNonhalting4 := ⟨c4105M,
  GhostNGram.check_neverHalts c4105M c4105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4105t_closed)⟩
noncomputable def c4106M : Machine 4 := unpackMachine4 5669437217
noncomputable def c4106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32f3f4032c0cb0f100c3c3003c4cfd
noncomputable def c4106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cf30f8003003f0cf
noncomputable def c4106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4106tl c4106tr
noncomputable def c4106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4106t⟩
theorem c4106tl_closed : every (GhostNGram.checkLocal c4106M c4106S 1) c4106tl.values = true := by
  decide +kernel
theorem c4106tr_closed : every (GhostNGram.checkLocal c4106M c4106S 1) c4106tr.values = true := by
  decide +kernel
theorem c4106t_closed : every (GhostNGram.checkLocal c4106M c4106S 1) c4106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4106tl c4106tr (by decide +kernel) c4106tl_closed c4106tr_closed
noncomputable def c4106 : VerifiedNonhalting4 := ⟨c4106M,
  GhostNGram.check_neverHalts c4106M c4106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4106t_closed)⟩
noncomputable def c4107M : Machine 4 := unpackMachine4 5670077217
noncomputable def c4107t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c003003c0cf33f403200c3c3003c4c3e
noncomputable def c4107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4107t⟩
theorem c4107t_closed : every (GhostNGram.checkLocal c4107M c4107S 1) c4107t.values = true := by
  decide +kernel
noncomputable def c4107 : VerifiedNonhalting4 := ⟨c4107M,
  GhostNGram.check_neverHalts c4107M c4107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4107t_closed)⟩
noncomputable def c4108M : Machine 4 := unpackMachine4 5670237217
noncomputable def c4108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf30f8003003c03203c80f100c3c3033f43f2
noncomputable def c4108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4108t⟩
theorem c4108t_closed : every (GhostNGram.checkLocal c4108M c4108S 1) c4108t.values = true := by
  decide +kernel
noncomputable def c4108 : VerifiedNonhalting4 := ⟨c4108M,
  GhostNGram.check_neverHalts c4108M c4108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4108t_closed)⟩
noncomputable def c4109M : Machine 4 := unpackMachine4 5859357277
noncomputable def c4109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f703e03f70fd33f7ccc03c7c3000c0c3033330f1
noncomputable def c4109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3fff3003f3f300cc3f33fcc0cf
noncomputable def c4109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c4109tl c4109tr
noncomputable def c4109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4109t⟩
theorem c4109tl_closed : every (GhostNGram.checkLocal c4109M c4109S 1) c4109tl.values = true := by
  decide +kernel
theorem c4109tr_closed : every (GhostNGram.checkLocal c4109M c4109S 1) c4109tr.values = true := by
  decide +kernel
theorem c4109t_closed : every (GhostNGram.checkLocal c4109M c4109S 1) c4109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c4109tl c4109tr (by decide +kernel) c4109tl_closed c4109tr_closed
noncomputable def c4109 : VerifiedNonhalting4 := ⟨c4109M,
  GhostNGram.check_neverHalts c4109M c4109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4109t_closed)⟩
noncomputable def c4110M : Machine 4 := unpackMachine4 5859357457
noncomputable def c4110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f803333f40fdc3f7cfdc3c7cfc03c7c3000c0c3033f3c3d
noncomputable def c4110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3f00f033fff3cfccff3003f0cf
noncomputable def c4110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c4110tl c4110tr
noncomputable def c4110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4110t⟩
theorem c4110tl_closed : every (GhostNGram.checkLocal c4110M c4110S 1) c4110tl.values = true := by
  decide +kernel
theorem c4110tr_closed : every (GhostNGram.checkLocal c4110M c4110S 1) c4110tr.values = true := by
  decide +kernel
theorem c4110t_closed : every (GhostNGram.checkLocal c4110M c4110S 1) c4110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c4110tl c4110tr (by decide +kernel) c4110tl_closed c4110tr_closed
noncomputable def c4110 : VerifiedNonhalting4 := ⟨c4110M,
  GhostNGram.check_neverHalts c4110M c4110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4110t_closed)⟩
noncomputable def c4111M : Machine 4 := unpackMachine4 5859357477
noncomputable def c4111tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f4c3e03f70fd33f7cfc03c7c3000c0c3033f30f1
noncomputable def c4111tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3fff3003f3f300cc3f33fcc0cf
noncomputable def c4111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c4111tl c4111tr
noncomputable def c4111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4111t⟩
theorem c4111tl_closed : every (GhostNGram.checkLocal c4111M c4111S 1) c4111tl.values = true := by
  decide +kernel
theorem c4111tr_closed : every (GhostNGram.checkLocal c4111M c4111S 1) c4111tr.values = true := by
  decide +kernel
theorem c4111t_closed : every (GhostNGram.checkLocal c4111M c4111S 1) c4111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c4111tl c4111tr (by decide +kernel) c4111tl_closed c4111tr_closed
noncomputable def c4111 : VerifiedNonhalting4 := ⟨c4111M,
  GhostNGram.check_neverHalts c4111M c4111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4111t_closed)⟩
noncomputable def c4112M : Machine 4 := unpackMachine4 5923517217
noncomputable def c4112tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f4cf1f3c4cfd30c40f100c3030f0c30f1
noncomputable def c4112tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcf003c0cf30fbc3e00cf0cf
noncomputable def c4112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c4112tl c4112tr
noncomputable def c4112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4112t⟩
theorem c4112tl_closed : every (GhostNGram.checkLocal c4112M c4112S 1) c4112tl.values = true := by
  decide +kernel
theorem c4112tr_closed : every (GhostNGram.checkLocal c4112M c4112S 1) c4112tr.values = true := by
  decide +kernel
theorem c4112t_closed : every (GhostNGram.checkLocal c4112M c4112S 1) c4112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c4112tl c4112tr (by decide +kernel) c4112tl_closed c4112tr_closed
noncomputable def c4112 : VerifiedNonhalting4 := ⟨c4112M,
  GhostNGram.check_neverHalts c4112M c4112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4112t_closed)⟩
noncomputable def c4113M : Machine 4 := unpackMachine4 5923677217
noncomputable def c4113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc02c3c4cfdf3f4c3100c3c30c0c40f1
noncomputable def c4113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cf30f8033003f0cf
noncomputable def c4113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c4113tl c4113tr
noncomputable def c4113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4113t⟩
theorem c4113tl_closed : every (GhostNGram.checkLocal c4113M c4113S 1) c4113tl.values = true := by
  decide +kernel
theorem c4113tr_closed : every (GhostNGram.checkLocal c4113M c4113S 1) c4113tr.values = true := by
  decide +kernel
theorem c4113t_closed : every (GhostNGram.checkLocal c4113M c4113S 1) c4113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c4113tl c4113tr (by decide +kernel) c4113tl_closed c4113tr_closed
noncomputable def c4113 : VerifiedNonhalting4 := ⟨c4113M,
  GhostNGram.check_neverHalts c4113M c4113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4113t_closed)⟩
noncomputable def c4114M : Machine 4 := unpackMachine4 5923837217
noncomputable def c4114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300233f7cfd00080f100c3c3030c70f1
noncomputable def c4114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cf30f8033003f0cf
noncomputable def c4114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c4114tl c4114tr
noncomputable def c4114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4114t⟩
theorem c4114tl_closed : every (GhostNGram.checkLocal c4114M c4114S 1) c4114tl.values = true := by
  decide +kernel
theorem c4114tr_closed : every (GhostNGram.checkLocal c4114M c4114S 1) c4114tr.values = true := by
  decide +kernel
theorem c4114t_closed : every (GhostNGram.checkLocal c4114M c4114S 1) c4114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c4114tl c4114tr (by decide +kernel) c4114tl_closed c4114tr_closed
noncomputable def c4114 : VerifiedNonhalting4 := ⟨c4114M,
  GhostNGram.check_neverHalts c4114M c4114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4114t_closed)⟩
noncomputable def c4115M : Machine 4 := unpackMachine4 5923997217
noncomputable def c4115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e33f7cfdf0080f100c3c3030c70f1
noncomputable def c4115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0cfc0cc00f033c3cf
noncomputable def c4115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c4115tl c4115tr
noncomputable def c4115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4115t⟩
theorem c4115tl_closed : every (GhostNGram.checkLocal c4115M c4115S 1) c4115tl.values = true := by
  decide +kernel
theorem c4115tr_closed : every (GhostNGram.checkLocal c4115M c4115S 1) c4115tr.values = true := by
  decide +kernel
theorem c4115t_closed : every (GhostNGram.checkLocal c4115M c4115S 1) c4115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c4115tl c4115tr (by decide +kernel) c4115tl_closed c4115tr_closed
noncomputable def c4115 : VerifiedNonhalting4 := ⟨c4115M,
  GhostNGram.check_neverHalts c4115M c4115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4115t_closed)⟩
noncomputable def c4116M : Machine 4 := unpackMachine4 5924477217
noncomputable def c4116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf30f8033003cc3d33f4c3100c3c3003c7c02
noncomputable def c4116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4116t⟩
theorem c4116t_closed : every (GhostNGram.checkLocal c4116M c4116S 1) c4116t.values = true := by
  decide +kernel
noncomputable def c4116 : VerifiedNonhalting4 := ⟨c4116M,
  GhostNGram.check_neverHalts c4116M c4116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4116t_closed)⟩
noncomputable def c4117M : Machine 4 := unpackMachine4 5924637217
noncomputable def c4117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3cc3e00cc00f03c4cfd00c3c3030c7c02
noncomputable def c4117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4117t⟩
theorem c4117t_closed : every (GhostNGram.checkLocal c4117M c4117S 1) c4117t.values = true := by
  decide +kernel
noncomputable def c4117 : VerifiedNonhalting4 := ⟨c4117M,
  GhostNGram.check_neverHalts c4117M c4117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4117t_closed)⟩
noncomputable def c4118M : Machine 4 := unpackMachine4 5924797217
noncomputable def c4118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cf033c3cf003c033c0ccc0ff00b0f133f4c3100c3c3003c4c3e
noncomputable def c4118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4118t⟩
theorem c4118t_closed : every (GhostNGram.checkLocal c4118M c4118S 1) c4118t.values = true := by
  decide +kernel
noncomputable def c4118 : VerifiedNonhalting4 := ⟨c4118M,
  GhostNGram.check_neverHalts c4118M c4118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4118t_closed)⟩
noncomputable def c4119M : Machine 4 := unpackMachine4 5925117217
noncomputable def c4119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8cfdf3f40f100c3c3030c70f1
noncomputable def c4119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0cf00cc00f033c3cf
noncomputable def c4119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c4119tl c4119tr
noncomputable def c4119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4119t⟩
theorem c4119tl_closed : every (GhostNGram.checkLocal c4119M c4119S 1) c4119tl.values = true := by
  decide +kernel
theorem c4119tr_closed : every (GhostNGram.checkLocal c4119M c4119S 1) c4119tr.values = true := by
  decide +kernel
theorem c4119t_closed : every (GhostNGram.checkLocal c4119M c4119S 1) c4119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c4119tl c4119tr (by decide +kernel) c4119tl_closed c4119tr_closed
noncomputable def c4119 : VerifiedNonhalting4 := ⟨c4119M,
  GhostNGram.check_neverHalts c4119M c4119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4119t_closed)⟩
noncomputable def c4120M : Machine 4 := unpackMachine4 5925277217
noncomputable def c4120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32c3c4cfdf3f7c3100c3c3030c40f1
noncomputable def c4120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0cf00cc00f033c3cf
noncomputable def c4120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c4120tl c4120tr
noncomputable def c4120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4120t⟩
theorem c4120tl_closed : every (GhostNGram.checkLocal c4120M c4120S 1) c4120tl.values = true := by
  decide +kernel
theorem c4120tr_closed : every (GhostNGram.checkLocal c4120M c4120S 1) c4120tr.values = true := by
  decide +kernel
theorem c4120t_closed : every (GhostNGram.checkLocal c4120M c4120S 1) c4120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c4120tl c4120tr (by decide +kernel) c4120tl_closed c4120tr_closed
noncomputable def c4120 : VerifiedNonhalting4 := ⟨c4120M,
  GhostNGram.check_neverHalts c4120M c4120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4120t_closed)⟩
noncomputable def c4121M : Machine 4 := unpackMachine4 5925437217
noncomputable def c4121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8cfdf3f40f100c3c3030c70f1
noncomputable def c4121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0cf00cc00f033c3cf
noncomputable def c4121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c4121tl c4121tr
noncomputable def c4121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4121t⟩
theorem c4121tl_closed : every (GhostNGram.checkLocal c4121M c4121S 1) c4121tl.values = true := by
  decide +kernel
theorem c4121tr_closed : every (GhostNGram.checkLocal c4121M c4121S 1) c4121tr.values = true := by
  decide +kernel
theorem c4121t_closed : every (GhostNGram.checkLocal c4121M c4121S 1) c4121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c4121tl c4121tr (by decide +kernel) c4121tl_closed c4121tr_closed
noncomputable def c4121 : VerifiedNonhalting4 := ⟨c4121M,
  GhostNGram.check_neverHalts c4121M c4121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4121t_closed)⟩
noncomputable def c4122M : Machine 4 := unpackMachine4 5925597217
noncomputable def c4122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32c3c4cfdf3f7c3100c3c3030c40f1
noncomputable def c4122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cf00cfc33003f0cf
noncomputable def c4122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c4122tl c4122tr
noncomputable def c4122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4122t⟩
theorem c4122tl_closed : every (GhostNGram.checkLocal c4122M c4122S 1) c4122tl.values = true := by
  decide +kernel
theorem c4122tr_closed : every (GhostNGram.checkLocal c4122M c4122S 1) c4122tr.values = true := by
  decide +kernel
theorem c4122t_closed : every (GhostNGram.checkLocal c4122M c4122S 1) c4122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c4122tl c4122tr (by decide +kernel) c4122tl_closed c4122tr_closed
noncomputable def c4122 : VerifiedNonhalting4 := ⟨c4122M,
  GhostNGram.check_neverHalts c4122M c4122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4122t_closed)⟩
noncomputable def c4123M : Machine 4 := unpackMachine4 5926077217
noncomputable def c4123t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3cc3e00cc00f03c4cfd00c3c3030c7c32
noncomputable def c4123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4123t⟩
theorem c4123t_closed : every (GhostNGram.checkLocal c4123M c4123S 1) c4123t.values = true := by
  decide +kernel
noncomputable def c4123 : VerifiedNonhalting4 := ⟨c4123M,
  GhostNGram.check_neverHalts c4123M c4123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4123t_closed)⟩
noncomputable def c4124M : Machine 4 := unpackMachine4 5926397217
noncomputable def c4124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cf333c3cfc03c033003c0cff0cb0f133f4c3100c3c3003c4c3e
noncomputable def c4124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4124t⟩
theorem c4124t_closed : every (GhostNGram.checkLocal c4124M c4124S 1) c4124t.values = true := by
  decide +kernel
noncomputable def c4124 : VerifiedNonhalting4 := ⟨c4124M,
  GhostNGram.check_neverHalts c4124M c4124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4124t_closed)⟩
noncomputable def c4125M : Machine 4 := unpackMachine4 5987517217
noncomputable def c4125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300bcf133f7cfd03c70f100c3030f0c0cf1
noncomputable def c4125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cff0f8033003f0cf
noncomputable def c4125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c4125tl c4125tr
noncomputable def c4125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4125t⟩
theorem c4125tl_closed : every (GhostNGram.checkLocal c4125M c4125S 1) c4125tl.values = true := by
  decide +kernel
theorem c4125tr_closed : every (GhostNGram.checkLocal c4125M c4125S 1) c4125tr.values = true := by
  decide +kernel
theorem c4125t_closed : every (GhostNGram.checkLocal c4125M c4125S 1) c4125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c4125tl c4125tr (by decide +kernel) c4125tl_closed c4125tr_closed
noncomputable def c4125 : VerifiedNonhalting4 := ⟨c4125M,
  GhostNGram.check_neverHalts c4125M c4125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4125t_closed)⟩
noncomputable def c4126M : Machine 4 := unpackMachine4 5987677217
noncomputable def c4126t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c00f30f8033033f0f133f703100c3c3003c4c02
noncomputable def c4126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4126t⟩
theorem c4126t_closed : every (GhostNGram.checkLocal c4126M c4126S 1) c4126t.values = true := by
  decide +kernel
noncomputable def c4126 : VerifiedNonhalting4 := ⟨c4126M,
  GhostNGram.check_neverHalts c4126M c4126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4126t_closed)⟩
noncomputable def c4127M : Machine 4 := unpackMachine4 5987837217
noncomputable def c4127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf003cc3e00cc0cfc008cfd00080f100c3c30c3c4c02
noncomputable def c4127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4127t⟩
theorem c4127t_closed : every (GhostNGram.checkLocal c4127M c4127S 1) c4127t.values = true := by
  decide +kernel
noncomputable def c4127 : VerifiedNonhalting4 := ⟨c4127M,
  GhostNGram.check_neverHalts c4127M c4127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4127t_closed)⟩
noncomputable def c4128M : Machine 4 := unpackMachine4 5987997217
noncomputable def c4128t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c00f00cf033033ccfd30080f100c3c30c3c4c3e
noncomputable def c4128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4128t⟩
theorem c4128t_closed : every (GhostNGram.checkLocal c4128M c4128S 1) c4128t.values = true := by
  decide +kernel
noncomputable def c4128 : VerifiedNonhalting4 := ⟨c4128M,
  GhostNGram.check_neverHalts c4128M c4128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4128t_closed)⟩
noncomputable def c4129M : Machine 4 := unpackMachine4 5988477217
noncomputable def c4129t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf00cc0f3003ccfd30080f100c3c3000f4c3e
noncomputable def c4129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4129t⟩
theorem c4129t_closed : every (GhostNGram.checkLocal c4129M c4129S 1) c4129t.values = true := by
  decide +kernel
noncomputable def c4129 : VerifiedNonhalting4 := ⟨c4129M,
  GhostNGram.check_neverHalts c4129M c4129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4129t_closed)⟩
noncomputable def c4130M : Machine 4 := unpackMachine4 5988797217
noncomputable def c4130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c033003c0cf33f4c0200c3c3003c4c3e
noncomputable def c4130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4130t⟩
theorem c4130t_closed : every (GhostNGram.checkLocal c4130M c4130S 1) c4130t.values = true := by
  decide +kernel
noncomputable def c4130 : VerifiedNonhalting4 := ⟨c4130M,
  GhostNGram.check_neverHalts c4130M c4130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4130t_closed)⟩
noncomputable def c4131M : Machine 4 := unpackMachine4 5989117217
noncomputable def c4131t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c033003c0cf33f4c3200c3c3003c4c3e
noncomputable def c4131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4131t⟩
theorem c4131t_closed : every (GhostNGram.checkLocal c4131M c4131S 1) c4131t.values = true := by
  decide +kernel
noncomputable def c4131 : VerifiedNonhalting4 := ⟨c4131M,
  GhostNGram.check_neverHalts c4131M c4131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4131t_closed)⟩
noncomputable def c4132M : Machine 4 := unpackMachine4 5989277217
noncomputable def c4132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3233f7cfd30c80f100c3c30f0c70f1
noncomputable def c4132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0cf00cc00f033c3cf
noncomputable def c4132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c4132tl c4132tr
noncomputable def c4132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4132t⟩
theorem c4132tl_closed : every (GhostNGram.checkLocal c4132M c4132S 1) c4132tl.values = true := by
  decide +kernel
theorem c4132tr_closed : every (GhostNGram.checkLocal c4132M c4132S 1) c4132tr.values = true := by
  decide +kernel
theorem c4132t_closed : every (GhostNGram.checkLocal c4132M c4132S 1) c4132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c4132tl c4132tr (by decide +kernel) c4132tl_closed c4132tr_closed
noncomputable def c4132 : VerifiedNonhalting4 := ⟨c4132M,
  GhostNGram.check_neverHalts c4132M c4132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4132t_closed)⟩
noncomputable def c4133M : Machine 4 := unpackMachine4 5989437217
noncomputable def c4133tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbcfd30cb0f100c3c3003c4cfd
noncomputable def c4133tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0cf00cc00f033c3cf
noncomputable def c4133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c4133tl c4133tr
noncomputable def c4133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4133t⟩
theorem c4133tl_closed : every (GhostNGram.checkLocal c4133M c4133S 1) c4133tl.values = true := by
  decide +kernel
theorem c4133tr_closed : every (GhostNGram.checkLocal c4133M c4133S 1) c4133tr.values = true := by
  decide +kernel
theorem c4133t_closed : every (GhostNGram.checkLocal c4133M c4133S 1) c4133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c4133tl c4133tr (by decide +kernel) c4133tl_closed c4133tr_closed
noncomputable def c4133 : VerifiedNonhalting4 := ⟨c4133M,
  GhostNGram.check_neverHalts c4133M c4133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4133t_closed)⟩
noncomputable def c4134M : Machine 4 := unpackMachine4 5989597217
noncomputable def c4134tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ef3f4c32f0cb0f100c3c3003c4cfd
noncomputable def c4134tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0cff0cc00f033c3cf
noncomputable def c4134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c4134tl c4134tr
noncomputable def c4134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4134t⟩
theorem c4134tl_closed : every (GhostNGram.checkLocal c4134M c4134S 1) c4134tl.values = true := by
  decide +kernel
theorem c4134tr_closed : every (GhostNGram.checkLocal c4134M c4134S 1) c4134tr.values = true := by
  decide +kernel
theorem c4134t_closed : every (GhostNGram.checkLocal c4134M c4134S 1) c4134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c4134tl c4134tr (by decide +kernel) c4134tl_closed c4134tr_closed
noncomputable def c4134 : VerifiedNonhalting4 := ⟨c4134M,
  GhostNGram.check_neverHalts c4134M c4134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4134t_closed)⟩
noncomputable def c4135M : Machine 4 := unpackMachine4 5990397217
noncomputable def c4135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c033003c0cf33f4c3200c3c3003c4c3e
noncomputable def c4135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4135t⟩
theorem c4135t_closed : every (GhostNGram.checkLocal c4135M c4135S 1) c4135t.values = true := by
  decide +kernel
noncomputable def c4135 : VerifiedNonhalting4 := ⟨c4135M,
  GhostNGram.check_neverHalts c4135M c4135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4135t_closed)⟩
noncomputable def c4136M : Machine 4 := unpackMachine4 6179357357
noncomputable def c4136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf00ccc3e33f800f30f40f10fc40f000c3c30f030cfd
noncomputable def c4136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4136t⟩
theorem c4136t_closed : every (GhostNGram.checkLocal c4136M c4136S 1) c4136t.values = true := by
  decide +kernel
noncomputable def c4136 : VerifiedNonhalting4 := ⟨c4136M,
  GhostNGram.check_neverHalts c4136M c4136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4136t_closed)⟩
noncomputable def c4137M : Machine 4 := unpackMachine4 6179357377
noncomputable def c4137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c03330f8cfe003c0f10fc40f000c3c30f030cfd
noncomputable def c4137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4137t⟩
theorem c4137t_closed : every (GhostNGram.checkLocal c4137M c4137S 1) c4137t.values = true := by
  decide +kernel
noncomputable def c4137 : VerifiedNonhalting4 := ⟨c4137M,
  GhostNGram.check_neverHalts c4137M c4137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4137t_closed)⟩
noncomputable def c4138M : Machine 4 := unpackMachine4 6179357577
noncomputable def c4138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c03330f8cfe003c0f10fc40f000c3c30f0f0cfd
noncomputable def c4138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4138t⟩
theorem c4138t_closed : every (GhostNGram.checkLocal c4138M c4138S 1) c4138t.values = true := by
  decide +kernel
noncomputable def c4138 : VerifiedNonhalting4 := ⟨c4138M,
  GhostNGram.check_neverHalts c4138M c4138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4138t_closed)⟩
noncomputable def c4139M : Machine 4 := unpackMachine4 6243357217
noncomputable def c4139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf00cc00f033ccfd00c3c3003c4c3e
noncomputable def c4139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4139t⟩
theorem c4139t_closed : every (GhostNGram.checkLocal c4139M c4139S 1) c4139t.values = true := by
  decide +kernel
noncomputable def c4139 : VerifiedNonhalting4 := ⟨c4139M,
  GhostNGram.check_neverHalts c4139M c4139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4139t_closed)⟩
noncomputable def c4140M : Machine 4 := unpackMachine4 6307677217
noncomputable def c4140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c0f330f80330fcc0c233f43fd00f4030f0c00f103f43c2
noncomputable def c4140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4140t⟩
theorem c4140t_closed : every (GhostNGram.checkLocal c4140M c4140S 1) c4140t.values = true := by
  decide +kernel
noncomputable def c4140 : VerifiedNonhalting4 := ⟨c4140M,
  GhostNGram.check_neverHalts c4140M c4140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4140t_closed)⟩
noncomputable def c4141M : Machine 4 := unpackMachine4 6307997217
noncomputable def c4141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c033003c0cf33f40c200c3c3003c4c3e
noncomputable def c4141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4141t⟩
theorem c4141t_closed : every (GhostNGram.checkLocal c4141M c4141S 1) c4141t.values = true := by
  decide +kernel
noncomputable def c4141 : VerifiedNonhalting4 := ⟨c4141M,
  GhostNGram.check_neverHalts c4141M c4141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4141t_closed)⟩
noncomputable def c4142M : Machine 4 := unpackMachine4 6308317217
noncomputable def c4142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3080f133f4ffdfcc3cf000c3c300cc3ff0
noncomputable def c4142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c00f0c3c0cf0ccc0f330f8f3e00cc3f3
noncomputable def c4142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c4142tl c4142tr
noncomputable def c4142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4142t⟩
theorem c4142tl_closed : every (GhostNGram.checkLocal c4142M c4142S 1) c4142tl.values = true := by
  decide +kernel
theorem c4142tr_closed : every (GhostNGram.checkLocal c4142M c4142S 1) c4142tr.values = true := by
  decide +kernel
theorem c4142t_closed : every (GhostNGram.checkLocal c4142M c4142S 1) c4142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c4142tl c4142tr (by decide +kernel) c4142tl_closed c4142tr_closed
noncomputable def c4142 : VerifiedNonhalting4 := ⟨c4142M,
  GhostNGram.check_neverHalts c4142M c4142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4142t_closed)⟩
noncomputable def c4143M : Machine 4 := unpackMachine4 6308477217
noncomputable def c4143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x308cc20cf4cfd3ff7ff00cc7f3000c3c30f3c00f1
noncomputable def c4143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3c3f3003c30f00cc3333f08c3e3cf80f3
noncomputable def c4143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c4143tl c4143tr
noncomputable def c4143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4143t⟩
theorem c4143tl_closed : every (GhostNGram.checkLocal c4143M c4143S 1) c4143tl.values = true := by
  decide +kernel
theorem c4143tr_closed : every (GhostNGram.checkLocal c4143M c4143S 1) c4143tr.values = true := by
  decide +kernel
theorem c4143t_closed : every (GhostNGram.checkLocal c4143M c4143S 1) c4143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c4143tl c4143tr (by decide +kernel) c4143tl_closed c4143tr_closed
noncomputable def c4143 : VerifiedNonhalting4 := ⟨c4143M,
  GhostNGram.check_neverHalts c4143M c4143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4143t_closed)⟩
noncomputable def c4144M : Machine 4 := unpackMachine4 6308637217
noncomputable def c4144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3020308cfd3ff4002f3c3ff000c3c30fcc00f1
noncomputable def c4144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c00f0c3c0cf0ccc0f330f8f3e00cc3f3
noncomputable def c4144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c4144tl c4144tr
noncomputable def c4144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4144t⟩
theorem c4144tl_closed : every (GhostNGram.checkLocal c4144M c4144S 1) c4144tl.values = true := by
  decide +kernel
theorem c4144tr_closed : every (GhostNGram.checkLocal c4144M c4144S 1) c4144tr.values = true := by
  decide +kernel
theorem c4144t_closed : every (GhostNGram.checkLocal c4144M c4144S 1) c4144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c4144tl c4144tr (by decide +kernel) c4144tl_closed c4144tr_closed
noncomputable def c4144 : VerifiedNonhalting4 := ⟨c4144M,
  GhostNGram.check_neverHalts c4144M c4144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4144t_closed)⟩
noncomputable def c4145M : Machine 4 := unpackMachine4 6308797217
noncomputable def c4145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf08cfd3ff40c2f3c3ff000c3c30fcc00f1
noncomputable def c4145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf003c30f033c0f33cf80330ccc3f3
noncomputable def c4145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c4145tl c4145tr
noncomputable def c4145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4145t⟩
theorem c4145tl_closed : every (GhostNGram.checkLocal c4145M c4145S 1) c4145tl.values = true := by
  decide +kernel
theorem c4145tr_closed : every (GhostNGram.checkLocal c4145M c4145S 1) c4145tr.values = true := by
  decide +kernel
theorem c4145t_closed : every (GhostNGram.checkLocal c4145M c4145S 1) c4145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c4145tl c4145tr (by decide +kernel) c4145tl_closed c4145tr_closed
noncomputable def c4145 : VerifiedNonhalting4 := ⟨c4145M,
  GhostNGram.check_neverHalts c4145M c4145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4145t_closed)⟩
noncomputable def c4146M : Machine 4 := unpackMachine4 6309277217
noncomputable def c4146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3cc3e00cc00f30f4cfd00c3c3003c40f2
noncomputable def c4146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4146t⟩
theorem c4146t_closed : every (GhostNGram.checkLocal c4146M c4146S 1) c4146t.values = true := by
  decide +kernel
noncomputable def c4146 : VerifiedNonhalting4 := ⟨c4146M,
  GhostNGram.check_neverHalts c4146M c4146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4146t_closed)⟩
noncomputable def c4147M : Machine 4 := unpackMachine4 6309437217
noncomputable def c4147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c033003c0cf33f40f200c3c3003c4c3e
noncomputable def c4147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4147t⟩
theorem c4147t_closed : every (GhostNGram.checkLocal c4147M c4147S 1) c4147t.values = true := by
  decide +kernel
noncomputable def c4147 : VerifiedNonhalting4 := ⟨c4147M,
  GhostNGram.check_neverHalts c4147M c4147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4147t_closed)⟩
noncomputable def c4148M : Machine 4 := unpackMachine4 6309597217
noncomputable def c4148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf230f80f2c3c8cf2c3c4cfd00c3c3003c7cfd
noncomputable def c4148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcff03c0cfc0cc00f303f0cf
noncomputable def c4148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c4148tl c4148tr
noncomputable def c4148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4148t⟩
theorem c4148tl_closed : every (GhostNGram.checkLocal c4148M c4148S 1) c4148tl.values = true := by
  decide +kernel
theorem c4148tr_closed : every (GhostNGram.checkLocal c4148M c4148S 1) c4148tr.values = true := by
  decide +kernel
theorem c4148t_closed : every (GhostNGram.checkLocal c4148M c4148S 1) c4148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c4148tl c4148tr (by decide +kernel) c4148tl_closed c4148tr_closed
noncomputable def c4148 : VerifiedNonhalting4 := ⟨c4148M,
  GhostNGram.check_neverHalts c4148M c4148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4148t_closed)⟩
noncomputable def c4149M : Machine 4 := unpackMachine4 6310237217
noncomputable def c4149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3cc3e00cc00f33f40f200c3c3003c43f2
noncomputable def c4149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4149t⟩
theorem c4149t_closed : every (GhostNGram.checkLocal c4149M c4149S 1) c4149t.values = true := by
  decide +kernel
noncomputable def c4149 : VerifiedNonhalting4 := ⟨c4149M,
  GhostNGram.check_neverHalts c4149M c4149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4149t_closed)⟩
noncomputable def c4150M : Machine 4 := unpackMachine4 6310397217
noncomputable def c4150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf00cc3f3003c0f20fc80f100c3c3033f4c3e
noncomputable def c4150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4150t⟩
theorem c4150t_closed : every (GhostNGram.checkLocal c4150M c4150S 1) c4150t.values = true := by
  decide +kernel
noncomputable def c4150 : VerifiedNonhalting4 := ⟨c4150M,
  GhostNGram.check_neverHalts c4150M c4150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4150t_closed)⟩
noncomputable def c4151M : Machine 4 := unpackMachine4 7715357217
noncomputable def c4151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf83cf33f4ffd30fbcf0ffc033000c3c30fcc00f1
noncomputable def c4151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4151t⟩
theorem c4151t_closed : every (GhostNGram.checkLocal c4151M c4151S 1) c4151t.values = true := by
  decide +kernel
noncomputable def c4151 : VerifiedNonhalting4 := ⟨c4151M,
  GhostNGram.check_neverHalts c4151M c4151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4151t_closed)⟩
noncomputable def c4152M : Machine 4 := unpackMachine4 8995517237
noncomputable def c4152tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff31ffcc43f3133cc7cf31cfcc7c0cc03cc7000c000c0f030303330f31
noncomputable def c4152tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3fc3cf0c0f803cfc0f3f33c23cf0b30fdc03c430fd0cf0bf3c2
noncomputable def c4152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c4152tl c4152tr
noncomputable def c4152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c4152t⟩
theorem c4152tl_closed : every (GhostNGram.checkLocal c4152M c4152S 2) c4152tl.values = true := by
  decide +kernel
theorem c4152tr_closed : every (GhostNGram.checkLocal c4152M c4152S 2) c4152tr.values = true := by
  decide +kernel
theorem c4152t_closed : every (GhostNGram.checkLocal c4152M c4152S 2) c4152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c4152tl c4152tr (by decide +kernel) c4152tl_closed c4152tr_closed
noncomputable def c4152 : VerifiedNonhalting4 := ⟨c4152M,
  GhostNGram.check_neverHalts c4152M c4152S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4152t_closed)⟩
noncomputable def c4153M : Machine 4 := unpackMachine4 8995517437
noncomputable def c4153tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcc43f31cfcc4ff31303f3c0fc000c0f030cc0f00f31
noncomputable def c4153tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3cf0c0f803cf30f3cf3c20c3f730fd0cf0bf3c2
noncomputable def c4153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c4153tl c4153tr
noncomputable def c4153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c4153t⟩
theorem c4153tl_closed : every (GhostNGram.checkLocal c4153M c4153S 2) c4153tl.values = true := by
  decide +kernel
theorem c4153tr_closed : every (GhostNGram.checkLocal c4153M c4153S 2) c4153tr.values = true := by
  decide +kernel
theorem c4153t_closed : every (GhostNGram.checkLocal c4153M c4153S 2) c4153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c4153tl c4153tr (by decide +kernel) c4153tl_closed c4153tr_closed
noncomputable def c4153 : VerifiedNonhalting4 := ⟨c4153M,
  GhostNGram.check_neverHalts c4153M c4153S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4153t_closed)⟩
noncomputable def c4154M : Machine 4 := unpackMachine4 8995517477
noncomputable def c4154tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c73f313fcc7ff31f03f00f31000c0f030303f03f31
noncomputable def c4154tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3cfcc0f803cf30f3ff3c2cc3f433c23cf08303e
noncomputable def c4154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c4154tl c4154tr
noncomputable def c4154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c4154t⟩
theorem c4154tl_closed : every (GhostNGram.checkLocal c4154M c4154S 2) c4154tl.values = true := by
  decide +kernel
theorem c4154tr_closed : every (GhostNGram.checkLocal c4154M c4154S 2) c4154tr.values = true := by
  decide +kernel
theorem c4154t_closed : every (GhostNGram.checkLocal c4154M c4154S 2) c4154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c4154tl c4154tr (by decide +kernel) c4154tl_closed c4154tr_closed
noncomputable def c4154 : VerifiedNonhalting4 := ⟨c4154M,
  GhostNGram.check_neverHalts c4154M c4154S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4154t_closed)⟩
noncomputable def c4155M : Machine 4 := unpackMachine4 8995517577
noncomputable def c4155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f83cf33f4cc23f0b3fc0cc703c00c3c30c3f00f1
noncomputable def c4155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4155t⟩
theorem c4155t_closed : every (GhostNGram.checkLocal c4155M c4155S 1) c4155t.values = true := by
  decide +kernel
noncomputable def c4155 : VerifiedNonhalting4 := ⟨c4155M,
  GhostNGram.check_neverHalts c4155M c4155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4155t_closed)⟩
noncomputable def c4156M : Machine 4 := unpackMachine4 9123677217
noncomputable def c4156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f0c3cf30f8cc23f08cc333f703dc3f433100c3c3003c73fd
noncomputable def c4156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4156t⟩
theorem c4156t_closed : every (GhostNGram.checkLocal c4156M c4156S 1) c4156t.values = true := by
  decide +kernel
noncomputable def c4156 : VerifiedNonhalting4 := ⟨c4156M,
  GhostNGram.check_neverHalts c4156M c4156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4156t_closed)⟩
noncomputable def c4157M : Machine 4 := unpackMachine4 9251677217
noncomputable def c4157tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccc43331cccc4f331f00c4f031000c0f030300c7f031
noncomputable def c4157tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fdf00f4c0fdf03f7ff310fcc73f313fcc400f1
noncomputable def c4157tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c4157tll c4157tlr
noncomputable def c4157trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc30ff3c20c0f8f0c3fc30833c2cc00bf0023c308f3c2
noncomputable def c4157trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3cff033c03cf30f3fc00fccf0cf3c3fcf0cc0cf
noncomputable def c4157tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13251) c4157trl c4157trr
noncomputable def c4157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c4157tl c4157tr
noncomputable def c4157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c4157t⟩
theorem c4157tll_closed : every (GhostNGram.checkLocal c4157M c4157S 2) c4157tll.values = true := by
  decide +kernel
theorem c4157tlr_closed : every (GhostNGram.checkLocal c4157M c4157S 2) c4157tlr.values = true := by
  decide +kernel
theorem c4157tl_closed : every (GhostNGram.checkLocal c4157M c4157S 2) c4157tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c4157tll c4157tlr (by decide +kernel) c4157tll_closed c4157tlr_closed
theorem c4157trl_closed : every (GhostNGram.checkLocal c4157M c4157S 2) c4157trl.values = true := by
  decide +kernel
theorem c4157trr_closed : every (GhostNGram.checkLocal c4157M c4157S 2) c4157trr.values = true := by
  decide +kernel
theorem c4157tr_closed : every (GhostNGram.checkLocal c4157M c4157S 2) c4157tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13251) c4157trl c4157trr (by decide +kernel) c4157trl_closed c4157trr_closed
theorem c4157t_closed : every (GhostNGram.checkLocal c4157M c4157S 2) c4157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c4157tl c4157tr (by decide +kernel) c4157tl_closed c4157tr_closed
noncomputable def c4157 : VerifiedNonhalting4 := ⟨c4157M,
  GhostNGram.check_neverHalts c4157M c4157S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4157t_closed)⟩
noncomputable def c4158M : Machine 4 := unpackMachine4 9443677217
noncomputable def c4158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333dc3f40f1c0f433df3c3ff000c3c30fcc0331
noncomputable def c4158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c0c3330cfc33f08c3ecff4ffd3308f3e
noncomputable def c4158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4158tl c4158tr
noncomputable def c4158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4158t⟩
theorem c4158tl_closed : every (GhostNGram.checkLocal c4158M c4158S 1) c4158tl.values = true := by
  decide +kernel
theorem c4158tr_closed : every (GhostNGram.checkLocal c4158M c4158S 1) c4158tr.values = true := by
  decide +kernel
theorem c4158t_closed : every (GhostNGram.checkLocal c4158M c4158S 1) c4158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4158tl c4158tr (by decide +kernel) c4158tl_closed c4158tr_closed
noncomputable def c4158 : VerifiedNonhalting4 := ⟨c4158M,
  GhostNGram.check_neverHalts c4158M c4158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4158t_closed)⟩
noncomputable def c4159M : Machine 4 := unpackMachine4 9763677217
noncomputable def c4159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30fd3cf7f3d0cf4c3df0f733d03c7ff00cc7f3000c3c30f3c303d
noncomputable def c4159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf333c3cf3fcc0f333cc0cf30f8cc23f08ffdf3f73fdfff4f3e
noncomputable def c4159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4159tl c4159tr
noncomputable def c4159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4159t⟩
theorem c4159tl_closed : every (GhostNGram.checkLocal c4159M c4159S 1) c4159tl.values = true := by
  decide +kernel
theorem c4159tr_closed : every (GhostNGram.checkLocal c4159M c4159S 1) c4159tr.values = true := by
  decide +kernel
theorem c4159t_closed : every (GhostNGram.checkLocal c4159M c4159S 1) c4159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4159tl c4159tr (by decide +kernel) c4159tl_closed c4159tr_closed
noncomputable def c4159 : VerifiedNonhalting4 := ⟨c4159M,
  GhostNGram.check_neverHalts c4159M c4159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4159t_closed)⟩
noncomputable def c4160M : Machine 4 := unpackMachine4 9891677217
noncomputable def c4160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd33f733dc0f4c3d3cf7ff00cc7f3000c3c30f3c00f1
noncomputable def c4160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfff3c0cff03ff0ff33cf3e33ccfc23ff4cc230f8ff3
noncomputable def c4160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c4160tl c4160tr
noncomputable def c4160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4160t⟩
theorem c4160tl_closed : every (GhostNGram.checkLocal c4160M c4160S 1) c4160tl.values = true := by
  decide +kernel
theorem c4160tr_closed : every (GhostNGram.checkLocal c4160M c4160S 1) c4160tr.values = true := by
  decide +kernel
theorem c4160t_closed : every (GhostNGram.checkLocal c4160M c4160S 1) c4160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c4160tl c4160tr (by decide +kernel) c4160tl_closed c4160tr_closed
noncomputable def c4160 : VerifiedNonhalting4 := ⟨c4160M,
  GhostNGram.check_neverHalts c4160M c4160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4160t_closed)⟩
noncomputable def c4161M : Machine 4 := unpackMachine4 10211677217
noncomputable def c4161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc3cf30f8cc23f08cf333f703dc3f433100c3c3003c73fd
noncomputable def c4161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4161t⟩
theorem c4161t_closed : every (GhostNGram.checkLocal c4161M c4161S 1) c4161t.values = true := by
  decide +kernel
noncomputable def c4161 : VerifiedNonhalting4 := ⟨c4161M,
  GhostNGram.check_neverHalts c4161M c4161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4161t_closed)⟩
noncomputable def c4162M : Machine 4 := unpackMachine4 8995837257
noncomputable def c4162tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30fd003c700f13fcc43f31cfcc7ff3133cc40f31c3cc7300c000c0f030300c7cf31
noncomputable def c4162tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3cfc0f3cc3cff03f8303e303f803cf3cf0833c2ccf08c0020000b0002cc00bf3c2
noncomputable def c4162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c4162tl c4162tr
noncomputable def c4162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c4162t⟩
theorem c4162tl_closed : every (GhostNGram.checkLocal c4162M c4162S 2) c4162tl.values = true := by
  decide +kernel
theorem c4162tr_closed : every (GhostNGram.checkLocal c4162M c4162S 2) c4162tr.values = true := by
  decide +kernel
theorem c4162t_closed : every (GhostNGram.checkLocal c4162M c4162S 2) c4162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c4162tl c4162tr (by decide +kernel) c4162tl_closed c4162tr_closed
noncomputable def c4162 : VerifiedNonhalting4 := ⟨c4162M,
  GhostNGram.check_neverHalts c4162M c4162S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4162t_closed)⟩
noncomputable def c4163M : Machine 4 := unpackMachine4 8995837277
noncomputable def c4163tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c430fdffcc73f313fcc400f1f3cc70f3133cc7300c000c0f03003cc43f31
noncomputable def c4163tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f3fc3cf00f3cc0fef03fb03cffcf0b33c23cf08c0020000b00020cf08303e
noncomputable def c4163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c4163tl c4163tr
noncomputable def c4163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c4163t⟩
theorem c4163tl_closed : every (GhostNGram.checkLocal c4163M c4163S 2) c4163tl.values = true := by
  decide +kernel
theorem c4163tr_closed : every (GhostNGram.checkLocal c4163M c4163S 2) c4163tr.values = true := by
  decide +kernel
theorem c4163t_closed : every (GhostNGram.checkLocal c4163M c4163S 2) c4163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c4163tl c4163tr (by decide +kernel) c4163tl_closed c4163tr_closed
noncomputable def c4163 : VerifiedNonhalting4 := ⟨c4163M,
  GhostNGram.check_neverHalts c4163M c4163S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4163t_closed)⟩
noncomputable def c4164M : Machine 4 := unpackMachine4 8995837397
noncomputable def c4164tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f313c0c7f03103cc43031000c0f030cc0333031
noncomputable def c4164tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f400f1c03c4ff31f3cc43f31cfcc7ff31
noncomputable def c4164tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c4164tll c4164tlr
noncomputable def c4164trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3c20cf0b33c23cf08f0020000b0002f000bf002
noncomputable def c4164trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0f3f03cf30f3fc00f303fbc0fe3003c03cf
noncomputable def c4164tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c4164trl c4164trr
noncomputable def c4164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c4164tl c4164tr
noncomputable def c4164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c4164t⟩
theorem c4164tll_closed : every (GhostNGram.checkLocal c4164M c4164S 2) c4164tll.values = true := by
  decide +kernel
theorem c4164tlr_closed : every (GhostNGram.checkLocal c4164M c4164S 2) c4164tlr.values = true := by
  decide +kernel
theorem c4164tl_closed : every (GhostNGram.checkLocal c4164M c4164S 2) c4164tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c4164tll c4164tlr (by decide +kernel) c4164tll_closed c4164tlr_closed
theorem c4164trl_closed : every (GhostNGram.checkLocal c4164M c4164S 2) c4164trl.values = true := by
  decide +kernel
theorem c4164trr_closed : every (GhostNGram.checkLocal c4164M c4164S 2) c4164trr.values = true := by
  decide +kernel
theorem c4164tr_closed : every (GhostNGram.checkLocal c4164M c4164S 2) c4164tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c4164trl c4164trr (by decide +kernel) c4164trl_closed c4164trr_closed
theorem c4164t_closed : every (GhostNGram.checkLocal c4164M c4164S 2) c4164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c4164tl c4164tr (by decide +kernel) c4164tl_closed c4164tr_closed
noncomputable def c4164 : VerifiedNonhalting4 := ⟨c4164M,
  GhostNGram.check_neverHalts c4164M c4164S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4164t_closed)⟩
noncomputable def c4165M : Machine 4 := unpackMachine4 8995837437
noncomputable def c4165tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f4ff31ffcc400f103cc43f31000c0f030cc0f33f31
noncomputable def c4165tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3cff03f803cf30f3c303e0cf08f3c2fcf08c0fe
noncomputable def c4165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c4165tl c4165tr
noncomputable def c4165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c4165t⟩
theorem c4165tl_closed : every (GhostNGram.checkLocal c4165M c4165S 2) c4165tl.values = true := by
  decide +kernel
theorem c4165tr_closed : every (GhostNGram.checkLocal c4165M c4165S 2) c4165tr.values = true := by
  decide +kernel
theorem c4165t_closed : every (GhostNGram.checkLocal c4165M c4165S 2) c4165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c4165tl c4165tr (by decide +kernel) c4165tl_closed c4165tr_closed
noncomputable def c4165 : VerifiedNonhalting4 := ⟨c4165M,
  GhostNGram.check_neverHalts c4165M c4165S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4165t_closed)⟩
noncomputable def c4166M : Machine 4 := unpackMachine4 8995837457
noncomputable def c4166tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30fd003c700f13fcc43f31cfcc7ff3133cc40f31c3cc7303c000c0f0303c0c7cf31
noncomputable def c4166tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3cfc0f3cc3cff03f8303e303f803cf3cf0833c2ccf0bc0020000b0002fc00bf3c2
noncomputable def c4166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c4166tl c4166tr
noncomputable def c4166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c4166t⟩
theorem c4166tl_closed : every (GhostNGram.checkLocal c4166M c4166S 2) c4166tl.values = true := by
  decide +kernel
theorem c4166tr_closed : every (GhostNGram.checkLocal c4166M c4166S 2) c4166tr.values = true := by
  decide +kernel
theorem c4166t_closed : every (GhostNGram.checkLocal c4166M c4166S 2) c4166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c4166tl c4166tr (by decide +kernel) c4166tl_closed c4166tr_closed
noncomputable def c4166 : VerifiedNonhalting4 := ⟨c4166M,
  GhostNGram.check_neverHalts c4166M c4166S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4166t_closed)⟩
noncomputable def c4167M : Machine 4 := unpackMachine4 8995837477
noncomputable def c4167tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330fdc03c430fdffcc73f313fcc400f1f3cc70f3133cc7303c000c0f03003cc43f31
noncomputable def c4167tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f3fc3cf00f3cc0fef03fb03cffcf0b33c23cf08f002c000bc0020cf08303e
noncomputable def c4167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c4167tl c4167tr
noncomputable def c4167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c4167t⟩
theorem c4167tl_closed : every (GhostNGram.checkLocal c4167M c4167S 2) c4167tl.values = true := by
  decide +kernel
theorem c4167tr_closed : every (GhostNGram.checkLocal c4167M c4167S 2) c4167tr.values = true := by
  decide +kernel
theorem c4167t_closed : every (GhostNGram.checkLocal c4167M c4167S 2) c4167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c4167tl c4167tr (by decide +kernel) c4167tl_closed c4167tr_closed
noncomputable def c4167 : VerifiedNonhalting4 := ⟨c4167M,
  GhostNGram.check_neverHalts c4167M c4167S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4167t_closed)⟩
noncomputable def c4168M : Machine 4 := unpackMachine4 8995837577
noncomputable def c4168t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3c33c20c0f8c0fe03cc400f1000c0f030cc0f030fd
noncomputable def c4168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c4168t⟩
theorem c4168t_closed : every (GhostNGram.checkLocal c4168M c4168S 2) c4168t.values = true := by
  decide +kernel
noncomputable def c4168 : VerifiedNonhalting4 := ⟨c4168M,
  GhostNGram.check_neverHalts c4168M c4168S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4168t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175
