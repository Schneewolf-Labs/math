import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part091
noncomputable def c717M : Machine 4 := unpackMachine4 16677584637
noncomputable def c717tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304cfcf3f003c00c0c30f0c3c3c
noncomputable def c717tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcffefffbc3e33f7cfd0fc83fe
noncomputable def c717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c717tl c717tr
noncomputable def c717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c717t⟩
theorem c717tl_closed : every (GhostNGram.checkLocal c717M c717S 1) c717tl.values = true := by
  decide +kernel
theorem c717tr_closed : every (GhostNGram.checkLocal c717M c717S 1) c717tr.values = true := by
  decide +kernel
theorem c717t_closed : every (GhostNGram.checkLocal c717M c717S 1) c717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c717tl c717tr (by decide +kernel) c717tl_closed c717tr_closed
noncomputable def c717 : VerifiedNonhalting4 := ⟨c717M,
  GhostNGram.check_neverHalts c717M c717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c717t_closed)⟩
noncomputable def c718M : Machine 4 := unpackMachine4 16680784637
noncomputable def c718tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc1f0040c1c30403c00c303030c303c
noncomputable def c718tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cffffcbc3e33ff3f203f70fd0fc8ff2
noncomputable def c718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c718tl c718tr
noncomputable def c718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c718t⟩
theorem c718tl_closed : every (GhostNGram.checkLocal c718M c718S 1) c718tl.values = true := by
  decide +kernel
theorem c718tr_closed : every (GhostNGram.checkLocal c718M c718S 1) c718tr.values = true := by
  decide +kernel
theorem c718t_closed : every (GhostNGram.checkLocal c718M c718S 1) c718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c718tl c718tr (by decide +kernel) c718tl_closed c718tr_closed
noncomputable def c718 : VerifiedNonhalting4 := ⟨c718M,
  GhostNGram.check_neverHalts c718M c718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c718t_closed)⟩
noncomputable def c719M : Machine 4 := unpackMachine4 16693584637
noncomputable def c719tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffcfff3cfc03f0cfc0ff003c30f3c3000c0c300fc3c3c
noncomputable def c719tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0ff8ffefff83f2f0f8cfd0f040fdf3f7cfe
noncomputable def c719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c719tl c719tr
noncomputable def c719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c719t⟩
theorem c719tl_closed : every (GhostNGram.checkLocal c719M c719S 1) c719tl.values = true := by
  decide +kernel
theorem c719tr_closed : every (GhostNGram.checkLocal c719M c719S 1) c719tr.values = true := by
  decide +kernel
theorem c719t_closed : every (GhostNGram.checkLocal c719M c719S 1) c719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c719tl c719tr (by decide +kernel) c719tl_closed c719tr_closed
noncomputable def c719 : VerifiedNonhalting4 := ⟨c719M,
  GhostNGram.check_neverHalts c719M c719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c719t_closed)⟩
noncomputable def c720M : Machine 4 := unpackMachine4 16696784637
noncomputable def c720tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3043c13ff3cfc0ff3ffc03f0c3cf0f3c3000c0c3000f0cfc
noncomputable def c720tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcffef3f83fefffbffd0fc83fd33f7cfd3ff7c3e
noncomputable def c720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c720tl c720tr
noncomputable def c720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c720t⟩
theorem c720tl_closed : every (GhostNGram.checkLocal c720M c720S 1) c720tl.values = true := by
  decide +kernel
theorem c720tr_closed : every (GhostNGram.checkLocal c720M c720S 1) c720tr.values = true := by
  decide +kernel
theorem c720t_closed : every (GhostNGram.checkLocal c720M c720S 1) c720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c720tl c720tr (by decide +kernel) c720tl_closed c720tr_closed
noncomputable def c720 : VerifiedNonhalting4 := ⟨c720M,
  GhostNGram.check_neverHalts c720M c720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c720t_closed)⟩
noncomputable def c721M : Machine 4 := unpackMachine4 16699984637
noncomputable def c721t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3ffbcfe0ffbffef0f80fd0fc803c00c0c300304cfe
noncomputable def c721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c721t⟩
theorem c721t_closed : every (GhostNGram.checkLocal c721M c721S 1) c721t.values = true := by
  decide +kernel
noncomputable def c721 : VerifiedNonhalting4 := ⟨c721M,
  GhostNGram.check_neverHalts c721M c721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c721t_closed)⟩
noncomputable def c722M : Machine 4 := unpackMachine4 16703184637
noncomputable def c722t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3f2f0f80c100c0c3000f00fd
noncomputable def c722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c722t⟩
theorem c722t_closed : every (GhostNGram.checkLocal c722M c722S 1) c722t.values = true := by
  decide +kernel
noncomputable def c722 : VerifiedNonhalting4 := ⟨c722M,
  GhostNGram.check_neverHalts c722M c722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c722t_closed)⟩
noncomputable def c723M : Machine 4 := unpackMachine4 17986384637
noncomputable def c723tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc103070c1330403c00c303030c303c
noncomputable def c723tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff00fc3f33fcff2c3f43f2cfcbff2
noncomputable def c723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c723tl c723tr
noncomputable def c723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c723t⟩
theorem c723tl_closed : every (GhostNGram.checkLocal c723M c723S 1) c723tl.values = true := by
  decide +kernel
theorem c723tr_closed : every (GhostNGram.checkLocal c723M c723S 1) c723tr.values = true := by
  decide +kernel
theorem c723t_closed : every (GhostNGram.checkLocal c723M c723S 1) c723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c723tl c723tr (by decide +kernel) c723tl_closed c723tr_closed
noncomputable def c723 : VerifiedNonhalting4 := ⟨c723M,
  GhostNGram.check_neverHalts c723M c723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c723t_closed)⟩
noncomputable def c724M : Machine 4 := unpackMachine4 18050384637
noncomputable def c724t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffff2cfc8ff2f00f0fdc3040fdc00403030c003c03043f2
noncomputable def c724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c724t⟩
theorem c724t_closed : every (GhostNGram.checkLocal c724M c724S 1) c724t.values = true := by
  decide +kernel
noncomputable def c724 : VerifiedNonhalting4 := ⟨c724M,
  GhostNGram.check_neverHalts c724M c724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c724t_closed)⟩
noncomputable def c725M : Machine 4 := unpackMachine4 18114384637
noncomputable def c725tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c80fdc3f40c100c0c3000f30c1
noncomputable def c725tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fcc03cfc8ff2ffcbc03
noncomputable def c725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c725tl c725tr
noncomputable def c725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c725t⟩
theorem c725tl_closed : every (GhostNGram.checkLocal c725M c725S 1) c725tl.values = true := by
  decide +kernel
theorem c725tr_closed : every (GhostNGram.checkLocal c725M c725S 1) c725tr.values = true := by
  decide +kernel
theorem c725t_closed : every (GhostNGram.checkLocal c725M c725S 1) c725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c725tl c725tr (by decide +kernel) c725tl_closed c725tr_closed
noncomputable def c725 : VerifiedNonhalting4 := ⟨c725M,
  GhostNGram.check_neverHalts c725M c725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c725t_closed)⟩
noncomputable def c726M : Machine 4 := unpackMachine4 18690384637
noncomputable def c726tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3040c1c304cc100f303c00c303030c3c01
noncomputable def c726tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0cfc3f33fcff2c3f43f2cfcbff2
noncomputable def c726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c726tl c726tr
noncomputable def c726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c726t⟩
theorem c726tl_closed : every (GhostNGram.checkLocal c726M c726S 1) c726tl.values = true := by
  decide +kernel
theorem c726tr_closed : every (GhostNGram.checkLocal c726M c726S 1) c726tr.values = true := by
  decide +kernel
theorem c726t_closed : every (GhostNGram.checkLocal c726M c726S 1) c726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c726tl c726tr (by decide +kernel) c726tl_closed c726tr_closed
noncomputable def c726 : VerifiedNonhalting4 := ⟨c726M,
  GhostNGram.check_neverHalts c726M c726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c726t_closed)⟩
noncomputable def c727M : Machine 4 := unpackMachine4 18754384637
noncomputable def c727t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3f2f0cfc3f03040fd00c0c3000f3c32
noncomputable def c727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c727t⟩
theorem c727t_closed : every (GhostNGram.checkLocal c727M c727S 1) c727t.values = true := by
  decide +kernel
noncomputable def c727 : VerifiedNonhalting4 := ⟨c727M,
  GhostNGram.check_neverHalts c727M c727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c727t_closed)⟩
noncomputable def c728M : Machine 4 := unpackMachine4 20543184637
noncomputable def c728tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfff3f3fc03ff033fcfc3f003fc3cff030fc3c0f3f03c03fc000300c0c3f030000f0f0fc
noncomputable def c728tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffff0fffcffff0c3fcf3fefcff80fff00fc8f0fdfc3f40fc1ffff000c1003f433fe
noncomputable def c728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65532) c728tl c728tr
noncomputable def c728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c728t⟩
theorem c728tl_closed : every (GhostNGram.checkLocal c728M c728S 2) c728tl.values = true := by
  decide +kernel
theorem c728tr_closed : every (GhostNGram.checkLocal c728M c728S 2) c728tr.values = true := by
  decide +kernel
theorem c728t_closed : every (GhostNGram.checkLocal c728M c728S 2) c728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65532) c728tl c728tr (by decide +kernel) c728tl_closed c728tr_closed
noncomputable def c728 : VerifiedNonhalting4 := ⟨c728M,
  GhostNGram.check_neverHalts c728M c728S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c728t_closed)⟩
noncomputable def c729M : Machine 4 := unpackMachine4 24706384637
noncomputable def c729t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffc3f203f43fd0f0c33c3fc003c3cc003030c033033c00c1
noncomputable def c729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c729t⟩
theorem c729t_closed : every (GhostNGram.checkLocal c729M c729S 1) c729t.values = true := by
  decide +kernel
noncomputable def c729 : VerifiedNonhalting4 := ⟨c729M,
  GhostNGram.check_neverHalts c729M c729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c729t_closed)⟩
noncomputable def c730M : Machine 4 := unpackMachine4 1311504637
noncomputable def c730tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20d2f38c00080000e32c78800038c3ce20000e3271380001800000000060004380001803c4e00006000000d2f180
noncomputable def c730tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3dac01a4f5004380699bc21ec01a4f50f660069aa8b58e000e29087980038a421d801a6aa2d660069aa8
noncomputable def c730tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1057501493412) c730tll c730tlr
noncomputable def c730trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3dac34d6cc40438d35b3121ec34d6cc6c78800349d0000000c80400025e32010008000d274f38800349d
noncomputable def c730trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x10e34a993cf6b0d2a61fb5ac34a987c8798069546000001a5e48f638069546b58e01a551887b0d2a61f
noncomputable def c730tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3121112898353) c730trl c730trr
noncomputable def c730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3121099477972) c730tl c730tr
noncomputable def c730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1a5e01a40018000), (unpackWindows 11 3 5 0x16b58f6b10f621e679c6c78dac73d8e021c0020000), c730t⟩
theorem c730tll_closed : every (GhostNGram.checkLocal c730M c730S 2) c730tll.values = true := by
  decide +kernel
theorem c730tlr_closed : every (GhostNGram.checkLocal c730M c730S 2) c730tlr.values = true := by
  decide +kernel
theorem c730tl_closed : every (GhostNGram.checkLocal c730M c730S 2) c730tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1057501493412) c730tll c730tlr (by decide +kernel) c730tll_closed c730tlr_closed
theorem c730trl_closed : every (GhostNGram.checkLocal c730M c730S 2) c730trl.values = true := by
  decide +kernel
theorem c730trr_closed : every (GhostNGram.checkLocal c730M c730S 2) c730trr.values = true := by
  decide +kernel
theorem c730tr_closed : every (GhostNGram.checkLocal c730M c730S 2) c730tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3121112898353) c730trl c730trr (by decide +kernel) c730trl_closed c730trr_closed
theorem c730t_closed : every (GhostNGram.checkLocal c730M c730S 2) c730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3121099477972) c730tl c730tr (by decide +kernel) c730tl_closed c730tr_closed
noncomputable def c730 : VerifiedNonhalting4 := ⟨c730M,
  GhostNGram.check_neverHalts c730M c730S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c730t_closed)⟩
noncomputable def c731M : Machine 4 := unpackMachine4 3871504637
noncomputable def c731tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x21e6000e290f38800038c000834bce300025d2f38c000034bc6000005d2f1800000000060004380001809c4e0000600002000038c
noncomputable def c731tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9c4f5ba675004380699bc010f5ba66f271380699d49c4e34d6ec0043dd35bb021e69ade292279a6b78a4010e34d6ec2713dd35bb0
noncomputable def c731tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2369077131428) c731tll c731tlr
noncomputable def c731trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x21d801a6aa8f38a6b749d000001a5e4800056e97920008000d274f38800349d3ce374d4f7000000032010000978c80400226b749d
noncomputable def c731trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9c4f74a993c0438d2a64f9c4e34a993c043dd2a64f89e601a5518879d6e954621d95ba6aaa27656e9aaa21e601a551a279d6e9546
noncomputable def c731tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2368138025642) c731trl c731trr
noncomputable def c731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1045972603868) c731tl c731tr
noncomputable def c731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x26b7ba6a34d6e978d2fadd201a40018000), (unpackWindows 7 3 5 0x113cc8799e719c4e021c0020000), c731t⟩
theorem c731tll_closed : every (GhostNGram.checkLocal c731M c731S 2) c731tll.values = true := by
  decide +kernel
theorem c731tlr_closed : every (GhostNGram.checkLocal c731M c731S 2) c731tlr.values = true := by
  decide +kernel
theorem c731tl_closed : every (GhostNGram.checkLocal c731M c731S 2) c731tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2369077131428) c731tll c731tlr (by decide +kernel) c731tll_closed c731tlr_closed
theorem c731trl_closed : every (GhostNGram.checkLocal c731M c731S 2) c731trl.values = true := by
  decide +kernel
theorem c731trr_closed : every (GhostNGram.checkLocal c731M c731S 2) c731trr.values = true := by
  decide +kernel
theorem c731tr_closed : every (GhostNGram.checkLocal c731M c731S 2) c731tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2368138025642) c731trl c731trr (by decide +kernel) c731trl_closed c731trr_closed
theorem c731t_closed : every (GhostNGram.checkLocal c731M c731S 2) c731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1045972603868) c731tl c731tr (by decide +kernel) c731tl_closed c731tr_closed
noncomputable def c731 : VerifiedNonhalting4 := ⟨c731M,
  GhostNGram.check_neverHalts c731M c731S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c731t_closed)⟩
noncomputable def c732M : Machine 4 := unpackMachine4 7711504637
noncomputable def c732tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x11375b32e2b33aeebbb0011235b32e087aad999ac0008b63927087a80039acacce01aeec00020d7138c00080000e30f59800038c000035c46000000000180010e0000602b338000180000195c4600002657138c
noncomputable def c732tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x10f75b1d5c87aaeeb64e010e35b1d5c000332b8920008b665694000006b89221ea01ad938f598d7759d0008000d674f59800359d0000000c804043b32bac43d6635b0f90f59dd6c3e40000b88c804f59dd7759d
noncomputable def c732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18119834308) c732tl c732tr
noncomputable def c732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x5b3375dc6bbe5711ae375b06b6332b5dd601ac0018000), (unpackWindows 5 3 5 0x10f53d66021c0020000), c732t⟩
theorem c732tl_closed : every (GhostNGram.checkLocal c732M c732S 2) c732tl.values = true := by
  decide +kernel
theorem c732tr_closed : every (GhostNGram.checkLocal c732M c732S 2) c732tr.values = true := by
  decide +kernel
theorem c732t_closed : every (GhostNGram.checkLocal c732M c732S 2) c732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18119834308) c732tl c732tr (by decide +kernel) c732tl_closed c732tr_closed
noncomputable def c732 : VerifiedNonhalting4 := ⟨c732M,
  GhostNGram.check_neverHalts c732M c732S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c732t_closed)⟩
noncomputable def c733M : Machine 4 := unpackMachine4 16671504637
noncomputable def c733tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fc3c0f3f03c0c3f00ff0000c03030fc0c0003c
noncomputable def c733tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffff03ffc3fff3f3fc00ff033fc3cff00ffc
noncomputable def c733tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258300) c733tll c733tlr
noncomputable def c733trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff20cfc8f3f2fcfcbf0fd03f0400fd3c3f403f2
noncomputable def c733trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcfc3f3f3fcfff3cefffc833ce3cf380f3f
noncomputable def c733tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65522) c733trl c733trr
noncomputable def c733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c733tl c733tr
noncomputable def c733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c733t⟩
theorem c733tll_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tll.values = true := by
  decide +kernel
theorem c733tlr_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tlr.values = true := by
  decide +kernel
theorem c733tl_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258300) c733tll c733tlr (by decide +kernel) c733tll_closed c733tlr_closed
theorem c733trl_closed : every (GhostNGram.checkLocal c733M c733S 2) c733trl.values = true := by
  decide +kernel
theorem c733trr_closed : every (GhostNGram.checkLocal c733M c733S 2) c733trr.values = true := by
  decide +kernel
theorem c733tr_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65522) c733trl c733trr (by decide +kernel) c733trl_closed c733trr_closed
theorem c733t_closed : every (GhostNGram.checkLocal c733M c733S 2) c733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c733tl c733tr (by decide +kernel) c733tl_closed c733tr_closed
noncomputable def c733 : VerifiedNonhalting4 := ⟨c733M,
  GhostNGram.check_neverHalts c733M c733S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c733t_closed)⟩
noncomputable def c734M : Machine 4 := unpackMachine4 21791504637
noncomputable def c734tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xf38d52abb49c6e9aa6aa0f388d2abb421e69536290002352f38c21e6000e29271b8069aa83ce20000e30000352f18000080000e327138000180000000006000438000180000034bc6000020d2f38c
noncomputable def c734tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x10e34a9b3c043d52a6cf21e601a551800000697920000a6a5e48879a6a95463ce234d5374f38800349d0008953527400025e3201010ea6a66f000000032010008000d274f38d5354dd
noncomputable def c734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18119825852) c734tl c734tr
noncomputable def c734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xaa6a34d5a978d2f4a9b54a869526a9535201a40018000), (unpackWindows 5 3 5 0x10f33ce2021c0020000), c734t⟩
theorem c734tl_closed : every (GhostNGram.checkLocal c734M c734S 2) c734tl.values = true := by
  decide +kernel
theorem c734tr_closed : every (GhostNGram.checkLocal c734M c734S 2) c734tr.values = true := by
  decide +kernel
theorem c734t_closed : every (GhostNGram.checkLocal c734M c734S 2) c734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18119825852) c734tl c734tr (by decide +kernel) c734tl_closed c734tr_closed
noncomputable def c734 : VerifiedNonhalting4 := ⟨c734M,
  GhostNGram.check_neverHalts c734M c734S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c734t_closed)⟩
noncomputable def c735M : Machine 4 := unpackMachine4 1343504637
noncomputable def c735tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x21d801a6ab0ec60069aac3b2a000e2900020d2f38c21e6000e2918ca80038a43ce20000e300000d2f18000080000e327138000180000000006000438000180ac4e0000601958800038c
noncomputable def c735tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3b1834ad95d8c60d2b657010e34ad93ceca80695c6632a01a57188760d2b657000001a5e48f38800349d6562000d27400025e3201010e01a66f000000032010008000d27487980695c6
noncomputable def c735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1702418094764) c735tl c735tr
noncomputable def c735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1a5e01a40018000), (unpackWindows 11 3 5 0xc654eca90f3656279c58c61d8c21d8021c0020000), c735t⟩
theorem c735tl_closed : every (GhostNGram.checkLocal c735M c735S 2) c735tl.values = true := by
  decide +kernel
theorem c735tr_closed : every (GhostNGram.checkLocal c735M c735S 2) c735tr.values = true := by
  decide +kernel
theorem c735t_closed : every (GhostNGram.checkLocal c735M c735S 2) c735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1702418094764) c735tl c735tr (by decide +kernel) c735tl_closed c735tr_closed
noncomputable def c735 : VerifiedNonhalting4 := ⟨c735M,
  GhostNGram.check_neverHalts c735M c735S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c735t_closed)⟩
noncomputable def c736M : Machine 4 := unpackMachine4 2623504637
noncomputable def c736tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3f3f03c0c3f0f0fc03fc0003c000c03030fc0c0f03c
noncomputable def c736tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc13fff3fffc003040ffc0cff0f3fcfcff03ffc
noncomputable def c736tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1020) c736tll c736tlr
noncomputable def c736trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc8cffdf3ff403f230ff7c3fd3c3f7f0fd00ff40ffd
noncomputable def c736trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffcf03f3c3fcf3ff3cf3fe3ffcbfff20cffbf3fe
noncomputable def c736tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c736trl c736trr
noncomputable def c736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c736tl c736tr
noncomputable def c736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c736t⟩
theorem c736tll_closed : every (GhostNGram.checkLocal c736M c736S 2) c736tll.values = true := by
  decide +kernel
theorem c736tlr_closed : every (GhostNGram.checkLocal c736M c736S 2) c736tlr.values = true := by
  decide +kernel
theorem c736tl_closed : every (GhostNGram.checkLocal c736M c736S 2) c736tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1020) c736tll c736tlr (by decide +kernel) c736tll_closed c736tlr_closed
theorem c736trl_closed : every (GhostNGram.checkLocal c736M c736S 2) c736trl.values = true := by
  decide +kernel
theorem c736trr_closed : every (GhostNGram.checkLocal c736M c736S 2) c736trr.values = true := by
  decide +kernel
theorem c736tr_closed : every (GhostNGram.checkLocal c736M c736S 2) c736tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c736trl c736trr (by decide +kernel) c736trl_closed c736trr_closed
theorem c736t_closed : every (GhostNGram.checkLocal c736M c736S 2) c736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c736tl c736tr (by decide +kernel) c736tl_closed c736tr_closed
noncomputable def c736 : VerifiedNonhalting4 := ⟨c736M,
  GhostNGram.check_neverHalts c736M c736S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c736t_closed)⟩
noncomputable def c737M : Machine 4 := unpackMachine4 7743504637
noncomputable def c737tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22dae49c3d66b6b92700020d7138c3d660000e30f79800038c000995c4e300000d71180000195c4602b338000180000000006000438000180bcce0000600002000038c
noncomputable def c737tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x44e56dcb8acd395b72e2b348d6dcb8bccedcaeed00448d6dcb8bcd235b72e2b33806bbb4bcce01aeed087aadb99ac21ea000e6b267b80039ac99eeb6e66b2b33b72bbb4
noncomputable def c737tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1063454958748) c737tll c737tlr
noncomputable def c737trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22db95a53d66b6e5694f59800359d0000b88c804002000359d3de6000d674f59e56d3e43de795b4f90f598d6d3e4010e01aeb10043b72bac43de635b4f900000003201
noncomputable def c737trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xaccf95b5d7ef33e56d75f010f95b5d5eb338d6d75fbcce35b5d7c87ab72b6ce99eedcadb3887a806b6ce000001ae248000372b89299ee01adb380438d6d757
noncomputable def c737tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1063455004069) c737trl c737trr
noncomputable def c737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3244014623928) c737tl c737tr
noncomputable def c737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x2db9cae235c72b68d6d6e5601ac0018000), (unpackWindows 9 3 5 0x4cf721ea7bccf59de67acce021c0020000), c737t⟩
theorem c737tll_closed : every (GhostNGram.checkLocal c737M c737S 2) c737tll.values = true := by
  decide +kernel
theorem c737tlr_closed : every (GhostNGram.checkLocal c737M c737S 2) c737tlr.values = true := by
  decide +kernel
theorem c737tl_closed : every (GhostNGram.checkLocal c737M c737S 2) c737tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1063454958748) c737tll c737tlr (by decide +kernel) c737tll_closed c737tlr_closed
theorem c737trl_closed : every (GhostNGram.checkLocal c737M c737S 2) c737trl.values = true := by
  decide +kernel
theorem c737trr_closed : every (GhostNGram.checkLocal c737M c737S 2) c737trr.values = true := by
  decide +kernel
theorem c737tr_closed : every (GhostNGram.checkLocal c737M c737S 2) c737tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1063455004069) c737trl c737trr (by decide +kernel) c737trl_closed c737trr_closed
theorem c737t_closed : every (GhostNGram.checkLocal c737M c737S 2) c737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3244014623928) c737tl c737tr (by decide +kernel) c737tl_closed c737tr_closed
noncomputable def c737 : VerifiedNonhalting4 := ⟨c737M,
  GhostNGram.check_neverHalts c737M c737S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c737t_closed)⟩
noncomputable def c738M : Machine 4 := unpackMachine4 9023504637
noncomputable def c738tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x834c4e30002000038c3d660000e30f79800038cbcce00006000000d31180000000006000438000180acce00006000003131180
noncomputable def c738tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xe38069bac99ee95b2691c7ba5799a499ee95e669087aa56c9a421ea000e691c7b80039a499ee000e691c7ba56c9a4
noncomputable def c738tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 588452748) c738tlll c738tllr
noncomputable def c738tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf59b12bcb03d6634af2c0f798d2bcb0001cc4af2c2f33af29bac038eb626eb2f33ad89bac038ebca6eb00070d2bcb0
noncomputable def c738tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf79b12b3e4001c34acf90f798d2b3e4001cc4acf900438069ac4001d94af2c0f59e52bcb03de794af2c0043ad89ac4
noncomputable def c738tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1063458618544) c738tlrl c738tlrr
noncomputable def c738tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3243640265644) c738tll c738tlr
noncomputable def c738trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3de695b1274f79800349d000895b1274007256c49d000095b1c44002000349d3de794acf9000000032010000988c804f59800349d
noncomputable def c738trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2d898ba99ee95e533400000698920000b62624887aa5794cd000095e5ce5c7ba56c4cd99ee95b1335c7ba5794cd
noncomputable def c738trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 39241529) c738trll c738trlr
noncomputable def c738trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f33af295de038eb62577af33ad895de038ebca577a67bad895ce71ee01a573a67b80695ce71eeb625738043af295d6
noncomputable def c738trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f33b12b65f038e34ad97ef338d2b65f038ec4ad97cf79e52b61f3de6c4ad87c002652b61f001d94ad87c0438d2b657
noncomputable def c738trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1930606111) c738trrl c738trrr
noncomputable def c738tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 582639588814) c738trl c738trr
noncomputable def c738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1985131492) c738tl c738tr
noncomputable def c738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x4af2c4c4698a56cca56c4ac695af295b1201a40018000), (unpackWindows 11 3 5 0x133ddc7b90f53de67acc0075e67038e021c0020000), c738t⟩
theorem c738tlll_closed : every (GhostNGram.checkLocal c738M c738S 2) c738tlll.values = true := by
  decide +kernel
theorem c738tllr_closed : every (GhostNGram.checkLocal c738M c738S 2) c738tllr.values = true := by
  decide +kernel
theorem c738tll_closed : every (GhostNGram.checkLocal c738M c738S 2) c738tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 588452748) c738tlll c738tllr (by decide +kernel) c738tlll_closed c738tllr_closed
theorem c738tlrl_closed : every (GhostNGram.checkLocal c738M c738S 2) c738tlrl.values = true := by
  decide +kernel
theorem c738tlrr_closed : every (GhostNGram.checkLocal c738M c738S 2) c738tlrr.values = true := by
  decide +kernel
theorem c738tlr_closed : every (GhostNGram.checkLocal c738M c738S 2) c738tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1063458618544) c738tlrl c738tlrr (by decide +kernel) c738tlrl_closed c738tlrr_closed
theorem c738tl_closed : every (GhostNGram.checkLocal c738M c738S 2) c738tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3243640265644) c738tll c738tlr (by decide +kernel) c738tll_closed c738tlr_closed
theorem c738trll_closed : every (GhostNGram.checkLocal c738M c738S 2) c738trll.values = true := by
  decide +kernel
theorem c738trlr_closed : every (GhostNGram.checkLocal c738M c738S 2) c738trlr.values = true := by
  decide +kernel
theorem c738trl_closed : every (GhostNGram.checkLocal c738M c738S 2) c738trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 39241529) c738trll c738trlr (by decide +kernel) c738trll_closed c738trlr_closed
theorem c738trrl_closed : every (GhostNGram.checkLocal c738M c738S 2) c738trrl.values = true := by
  decide +kernel
theorem c738trrr_closed : every (GhostNGram.checkLocal c738M c738S 2) c738trrr.values = true := by
  decide +kernel
theorem c738trr_closed : every (GhostNGram.checkLocal c738M c738S 2) c738trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1930606111) c738trrl c738trrr (by decide +kernel) c738trrl_closed c738trrr_closed
theorem c738tr_closed : every (GhostNGram.checkLocal c738M c738S 2) c738tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 582639588814) c738trl c738trr (by decide +kernel) c738trl_closed c738trr_closed
theorem c738t_closed : every (GhostNGram.checkLocal c738M c738S 2) c738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1985131492) c738tl c738tr (by decide +kernel) c738tl_closed c738tr_closed
noncomputable def c738 : VerifiedNonhalting4 := ⟨c738M,
  GhostNGram.check_neverHalts c738M c738S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c738t_closed)⟩
noncomputable def c739M : Machine 4 := unpackMachine4 14143504637
noncomputable def c739tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffc3cff3f3fc00ff0f0fcfc3f033fcfc0f0003c3c0f3f030000c0303003fc030fc
noncomputable def c739tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffff0fffcfffffcff833fe3cff80ffffc3f400fd3c3f400c13fff3fffc03f0403f2
noncomputable def c739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c739tl c739tr
noncomputable def c739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c739t⟩
theorem c739tl_closed : every (GhostNGram.checkLocal c739M c739S 2) c739tl.values = true := by
  decide +kernel
theorem c739tr_closed : every (GhostNGram.checkLocal c739M c739S 2) c739tr.values = true := by
  decide +kernel
theorem c739t_closed : every (GhostNGram.checkLocal c739M c739S 2) c739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c739tl c739tr (by decide +kernel) c739tl_closed c739tr_closed
noncomputable def c739 : VerifiedNonhalting4 := ⟨c739M,
  GhostNGram.check_neverHalts c739M c739S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c739t_closed)⟩
noncomputable def c740M : Machine 4 := unpackMachine4 16703504637
noncomputable def c740tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f0f03cfc0f00ff0000c03030fc0c0003c
noncomputable def c740tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fff00ffc0fff0f3fcfc3f003fc0cff3f3fc
noncomputable def c740tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61692) c740tll c740tlr
noncomputable def c740tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffffc3fff3fffffffe0fff8fffe03ffcf3fe00fc833fe3c3f400c103f0400fdfc3f7f3fe
noncomputable def c740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262140) c740tl c740tr
noncomputable def c740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c740t⟩
theorem c740tll_closed : every (GhostNGram.checkLocal c740M c740S 2) c740tll.values = true := by
  decide +kernel
theorem c740tlr_closed : every (GhostNGram.checkLocal c740M c740S 2) c740tlr.values = true := by
  decide +kernel
theorem c740tl_closed : every (GhostNGram.checkLocal c740M c740S 2) c740tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61692) c740tll c740tlr (by decide +kernel) c740tll_closed c740tlr_closed
theorem c740tr_closed : every (GhostNGram.checkLocal c740M c740S 2) c740tr.values = true := by
  decide +kernel
theorem c740t_closed : every (GhostNGram.checkLocal c740M c740S 2) c740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262140) c740tl c740tr (by decide +kernel) c740tl_closed c740tr_closed
noncomputable def c740 : VerifiedNonhalting4 := ⟨c740M,
  GhostNGram.check_neverHalts c740M c740S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c740t_closed)⟩
noncomputable def c741M : Machine 4 := unpackMachine4 20543504637
noncomputable def c741tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffc3cff3f3fc00ff0f0fcfc3f033fcfc0f0003c3c0f3f030000c0303003fc030fc
noncomputable def c741tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffff0fffcfffffcff833fe3cff80ffffc3f400fd3c3f400c13fff3fffc03f0403f2
noncomputable def c741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c741tl c741tr
noncomputable def c741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c741t⟩
theorem c741tl_closed : every (GhostNGram.checkLocal c741M c741S 2) c741tl.values = true := by
  decide +kernel
theorem c741tr_closed : every (GhostNGram.checkLocal c741M c741S 2) c741tr.values = true := by
  decide +kernel
theorem c741t_closed : every (GhostNGram.checkLocal c741M c741S 2) c741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c741tl c741tr (by decide +kernel) c741tl_closed c741tr_closed
noncomputable def c741 : VerifiedNonhalting4 := ⟨c741M,
  GhostNGram.check_neverHalts c741M c741S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c741t_closed)⟩
noncomputable def c742M : Machine 4 := unpackMachine4 21823504637
noncomputable def c742tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x20d2f38c0008d4bce30002000038c3ce20000e32f58800038cac4e00006000000d2f1800000000060004380001809c4e0000600000352f180
noncomputable def c742tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3ce2d4aeed2b1bada9aac3ce234aeed2f588d2bbb49c6e01a6ab2b1b8069aac8dea000e290879a56d8a48dea95b629271bada9aac
noncomputable def c742tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 582370736292) c742tll c742tlr
noncomputable def c742trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2f58a56d4dd000001a5e4af58800349d000895b5274f38a56d4dd0000978c804002000349d010e01a66f0043ada99bc0000000c804f38800349d
noncomputable def c742trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xac6ed4adb5e71b8d2b6d7ac6e34adb5e71bb52b6d78deab6a57180438d2b6cf21e601a571a37a80695c621e6b6a5718043b52b6cf
noncomputable def c742tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 47880082) c742trl c742trr
noncomputable def c742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3253627698100) c742tl c742tr
noncomputable def c742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x352f1a5e95b5a958d2b5b5201a40018000), (unpackWindows 9 3 5 0x56379c6f1bd4879deb13ce2021c0020000), c742t⟩
theorem c742tll_closed : every (GhostNGram.checkLocal c742M c742S 2) c742tll.values = true := by
  decide +kernel
theorem c742tlr_closed : every (GhostNGram.checkLocal c742M c742S 2) c742tlr.values = true := by
  decide +kernel
theorem c742tl_closed : every (GhostNGram.checkLocal c742M c742S 2) c742tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 582370736292) c742tll c742tlr (by decide +kernel) c742tll_closed c742tlr_closed
theorem c742trl_closed : every (GhostNGram.checkLocal c742M c742S 2) c742trl.values = true := by
  decide +kernel
theorem c742trr_closed : every (GhostNGram.checkLocal c742M c742S 2) c742trr.values = true := by
  decide +kernel
theorem c742tr_closed : every (GhostNGram.checkLocal c742M c742S 2) c742tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 47880082) c742trl c742trr (by decide +kernel) c742trl_closed c742trr_closed
theorem c742t_closed : every (GhostNGram.checkLocal c742M c742S 2) c742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3253627698100) c742tl c742tr (by decide +kernel) c742tl_closed c742tr_closed
noncomputable def c742 : VerifiedNonhalting4 := ⟨c742M,
  GhostNGram.check_neverHalts c742M c742S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c742t_closed)⟩
noncomputable def c743M : Machine 4 := unpackMachine4 1311664637
noncomputable def c743t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f00fc833ce003f400c103f04f0fd0c3f0003c3c0f3f030000c0303000fc003fc
noncomputable def c743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c743t⟩
theorem c743t_closed : every (GhostNGram.checkLocal c743M c743S 2) c743t.values = true := by
  decide +kernel
noncomputable def c743 : VerifiedNonhalting4 := ⟨c743M,
  GhostNGram.check_neverHalts c743M c743S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c743t_closed)⟩
noncomputable def c744M : Machine 4 := unpackMachine4 3871664637
noncomputable def c744t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf380f0f3c3f40fc1003f403f200ff0f03c0c3f3f030000c03030000f000c1
noncomputable def c744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c744t⟩
theorem c744t_closed : every (GhostNGram.checkLocal c744M c744S 2) c744t.values = true := by
  decide +kernel
noncomputable def c744 : VerifiedNonhalting4 := ⟨c744M,
  GhostNGram.check_neverHalts c744M c744S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c744t_closed)⟩
noncomputable def c745M : Machine 4 := unpackMachine4 7711664637
noncomputable def c745tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x256634a8f900020069ac40008aca6b10043dd2acb0acce9ba6ea00438d2acb000089530ef004aa5599a400009531e4004a80039a400080000e300000000180010e0000602b33800018025660000e32b338069ba8
noncomputable def c745tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x25d2a657012a9ba55380020d2a6570000aca6248002255949d000001a624804a806954e256634dd274002000349d2566000d2740000d312010000000c804000298f201000194c4804959dd3749d
noncomputable def c745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 642597954532) c745tl c745tr
noncomputable def c745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x9566e9b8d374a9974a86952b294dd201a40018000), (unpackWindows 4 3 5 0x12a4acc0020000), c745t⟩
theorem c745tl_closed : every (GhostNGram.checkLocal c745M c745S 2) c745tl.values = true := by
  decide +kernel
theorem c745tr_closed : every (GhostNGram.checkLocal c745M c745S 2) c745tr.values = true := by
  decide +kernel
theorem c745t_closed : every (GhostNGram.checkLocal c745M c745S 2) c745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 642597954532) c745tl c745tr (by decide +kernel) c745tl_closed c745tr_closed
noncomputable def c745 : VerifiedNonhalting4 := ⟨c745M,
  GhostNGram.check_neverHalts c745M c745S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c745t_closed)⟩
noncomputable def c746M : Machine 4 := unpackMachine4 10271664637
noncomputable def c746tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x24e354a8f70002254c9bc24e234a8f7000200699bc012634aaec0049d52abb00008aba66f27138069aa80126000e290049a5578a400080000e300000000180010e0000602713800018024e20000e32713a6a9aa8
noncomputable def c746tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2552a64f01269aa55180020d2a64f00009531e4800000697920000aba5e48049806954624e354d5274938800349d24e234d5274000298f201000034bc8040005d2f2010008000d27400225574cd
noncomputable def c746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c746tl c746tr
noncomputable def c746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x955ea9a8d354a9954a86952ae94d5201a40018000), (unpackWindows 4 3 5 0x12649c40020000), c746t⟩
theorem c746tl_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tl.values = true := by
  decide +kernel
theorem c746tr_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tr.values = true := by
  decide +kernel
theorem c746t_closed : every (GhostNGram.checkLocal c746M c746S 2) c746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c746tl c746tr (by decide +kernel) c746tl_closed c746tr_closed
noncomputable def c746 : VerifiedNonhalting4 := ⟨c746M,
  GhostNGram.check_neverHalts c746M c746S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c746t_closed)⟩
noncomputable def c747M : Machine 4 := unpackMachine4 14111664637
noncomputable def c747tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x9c5a9adeaa0046a6b7aa83c5a9adeaa0f168069aa80126000e2900468069aa89c5a01a6aa0f1380038a489e20000e30938800038c9c4e00006000000000180010e0000600f13800018000080000e3271380038a4
noncomputable def c747tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xf13d6f58dc9c4e34d63700498d358dc24e37adcf50938a6b73d489e37adcf50f138d358dc24e201a4f500025eb79bc89e201a4f5000200699bc3c5b7adeaa2716deb7aa800089ade6f2278a6b73d4
noncomputable def c747tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 19024018088) c747tll c747tlr
noncomputable def c747trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x26b779224e35bd6ed4000006979200095bd6ed62788d35bb524e234d6ed6278d6f5bb524e2000d274002000349d89e2000d2740000d2f20101275bd6370000000320100015bbc8040020d35bb5
noncomputable def c747trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x256ea6cf24e35ba9a7c0020d2a6cf24e234a9a7c049deb754689e234a9a7e278d6ea69f3c4f7add51a713a6b754601269add51804980695463c4e01a551a71380695463c4e9add51a713deb7546
noncomputable def c747tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 99317650) c747trl c747trr
noncomputable def c747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2685385267420) c747tl c747tr
noncomputable def c747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x17add35bd6f51a6a01a40018000), (unpackWindows 7 3 5 0x24c938c4f19c4e789c0020000), c747t⟩
theorem c747tll_closed : every (GhostNGram.checkLocal c747M c747S 2) c747tll.values = true := by
  decide +kernel
theorem c747tlr_closed : every (GhostNGram.checkLocal c747M c747S 2) c747tlr.values = true := by
  decide +kernel
theorem c747tl_closed : every (GhostNGram.checkLocal c747M c747S 2) c747tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 19024018088) c747tll c747tlr (by decide +kernel) c747tll_closed c747tlr_closed
theorem c747trl_closed : every (GhostNGram.checkLocal c747M c747S 2) c747trl.values = true := by
  decide +kernel
theorem c747trr_closed : every (GhostNGram.checkLocal c747M c747S 2) c747trr.values = true := by
  decide +kernel
theorem c747tr_closed : every (GhostNGram.checkLocal c747M c747S 2) c747tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 99317650) c747trl c747trr (by decide +kernel) c747trl_closed c747trr_closed
theorem c747t_closed : every (GhostNGram.checkLocal c747M c747S 2) c747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2685385267420) c747tl c747tr (by decide +kernel) c747tl_closed c747tr_closed
noncomputable def c747 : VerifiedNonhalting4 := ⟨c747M,
  GhostNGram.check_neverHalts c747M c747S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c747t_closed)⟩
noncomputable def c748M : Machine 4 := unpackMachine4 16671664637
noncomputable def c748tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x93880699d48ce201a675000226b79bc9c66000e29000200699bc00097ade6f0938800038c8ce20000e32713800018000000000600043800018000080000e3004980038a4
noncomputable def c748tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x938800349d8ce2000d27400056ef2010000000c8040000d2f2010008000d2767198d358dc01275bd6372338deb79d48ce29ade750938deb79d4012634d6372719d6f58dc
noncomputable def c748tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 633682491860) c748tll c748tlr
noncomputable def c748trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2716a6b7aaa011b7adeaaa7168069aaa00017adde480468069aaa011a9adeaaa338d6f5bb5000001a5e4800256f5bb524e234d6ed63388d35bb524e35bd6ed400026b7792
noncomputable def c748trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x24e35ba9b3e338d6ea6cf24e234a9b3e3388d2a6cf00095ba9b3c049deb75469c677add518049a6b7546012601a551a71980695469c669add5180020d2a6cf
noncomputable def c748tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2686198708906) c748trl c748trr
noncomputable def c748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 550722485) c748tl c748tr
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x17add35bd6f51a6a01a40018000), (unpackWindows 6 3 5 0x271980938ce249c40020000), c748t⟩
theorem c748tll_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tll.values = true := by
  decide +kernel
theorem c748tlr_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tlr.values = true := by
  decide +kernel
theorem c748tl_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 633682491860) c748tll c748tlr (by decide +kernel) c748tll_closed c748tlr_closed
theorem c748trl_closed : every (GhostNGram.checkLocal c748M c748S 2) c748trl.values = true := by
  decide +kernel
theorem c748trr_closed : every (GhostNGram.checkLocal c748M c748S 2) c748trr.values = true := by
  decide +kernel
theorem c748tr_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2686198708906) c748trl c748trr (by decide +kernel) c748trl_closed c748trr_closed
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 2) c748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 550722485) c748tl c748tr (by decide +kernel) c748tl_closed c748tr_closed
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 1343664637
noncomputable def c749t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcff80fcf3c3f40fc1003f403f200ff0f03c0c3f3f030000c03030000f000c1
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c749t⟩
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 2) c749t.values = true := by
  decide +kernel
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 2623664637
noncomputable def c750tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x9ceb3000039a49d6730000038c012b30000038c03ab3000039a42566700000180000040000038c00000000001800008700000180ace6700000180756730000038c
noncomputable def c750tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x400069ac49ceb3ca6f99a4aceb3ca6f99a400095ca6f99a4aceb31a6f99a4000951a6f99a400095000039a403ab31a6f99a49ceb31a6f99a403ab3ca6f99a4
noncomputable def c750tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3042017961589156) c750tlll c750tllr
noncomputable def c750tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x12b300d37ae40000e00d37ae47567300d37ae49d67300d37ae4001d54df299dcace754df299dc001d5000699dcace75000699dc25675000699dc256754df299dc
noncomputable def c750tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x756730000349d000001a6f971100000ca6f9711000040000349d00000000032010000000d3120175673be537ae49d673be537ae4012b3be537ae400000be531201
noncomputable def c750tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 63322684132) c750tlrl c750tlrr
noncomputable def c750tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 18487614148) c750tll c750tlr
noncomputable def c750trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xe1a6f94d503aac4df29bad9ceac4df29badaceac4df29bad9ceac00069badaceac00069bad012b30000349d0008c00069bad03aac00069bad0008c4df29bad
noncomputable def c750trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xace7500d37cb200000000698920000400d37cb2001d500d37cb275673ca6f94d59d673ca6f94d59d6731a6f94d5012b31a6f94d50000eca6f94d5012b3ca6f94d5
noncomputable def c750trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2065377201722581) c750trll c750trlr
noncomputable def c750trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x3ab34df295ce9ceb3000695ceaceb3000695ce00095000695ce25675be537cb2000004df298ba00004be537cb2001d5be537cb2ace75be537cb203ab3000695ce
noncomputable def c750trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x4be52b657ace75be52b64f25675be52b64f0000400d2b657ace7500d2b64f2567500d2b64faceb34df295ce000954df295ce001d500d2b64f001d5be52b64f
noncomputable def c750trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2760544292607438) c750trrl c750trrr
noncomputable def c750tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 658010478443698) c750trl c750trr
noncomputable def c750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2769064199992477) c750tl c750tr
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 4 5 0xca6f91a6f9be53700d374df29000690000300000), (unpackWindows 13 4 5 0x25675ace75001d500095aceb39ceb303ab3012b39d673756730000e0000400000), c750t⟩
theorem c750tlll_closed : every (GhostNGram.checkLocal c750M c750S 3) c750tlll.values = true := by
  decide +kernel
theorem c750tllr_closed : every (GhostNGram.checkLocal c750M c750S 3) c750tllr.values = true := by
  decide +kernel
theorem c750tll_closed : every (GhostNGram.checkLocal c750M c750S 3) c750tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3042017961589156) c750tlll c750tllr (by decide +kernel) c750tlll_closed c750tllr_closed
theorem c750tlrl_closed : every (GhostNGram.checkLocal c750M c750S 3) c750tlrl.values = true := by
  decide +kernel
theorem c750tlrr_closed : every (GhostNGram.checkLocal c750M c750S 3) c750tlrr.values = true := by
  decide +kernel
theorem c750tlr_closed : every (GhostNGram.checkLocal c750M c750S 3) c750tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 63322684132) c750tlrl c750tlrr (by decide +kernel) c750tlrl_closed c750tlrr_closed
theorem c750tl_closed : every (GhostNGram.checkLocal c750M c750S 3) c750tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 18487614148) c750tll c750tlr (by decide +kernel) c750tll_closed c750tlr_closed
theorem c750trll_closed : every (GhostNGram.checkLocal c750M c750S 3) c750trll.values = true := by
  decide +kernel
theorem c750trlr_closed : every (GhostNGram.checkLocal c750M c750S 3) c750trlr.values = true := by
  decide +kernel
theorem c750trl_closed : every (GhostNGram.checkLocal c750M c750S 3) c750trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2065377201722581) c750trll c750trlr (by decide +kernel) c750trll_closed c750trlr_closed
theorem c750trrl_closed : every (GhostNGram.checkLocal c750M c750S 3) c750trrl.values = true := by
  decide +kernel
theorem c750trrr_closed : every (GhostNGram.checkLocal c750M c750S 3) c750trrr.values = true := by
  decide +kernel
theorem c750trr_closed : every (GhostNGram.checkLocal c750M c750S 3) c750trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2760544292607438) c750trrl c750trrr (by decide +kernel) c750trrl_closed c750trrr_closed
theorem c750tr_closed : every (GhostNGram.checkLocal c750M c750S 3) c750tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 658010478443698) c750trl c750trr (by decide +kernel) c750trl_closed c750trr_closed
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 3) c750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2769064199992477) c750tl c750tr (by decide +kernel) c750tl_closed c750tr_closed
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
noncomputable def c751M : Machine 4 := unpackMachine4 7743664637
noncomputable def c751tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2a7c8003aac012eb6eeab0f9aadae49c0000b6ba24097aadae49c012e000eab0002000038c25ea0000e32f538000180000000006000438000180cd4e0000600f9a800038c
noncomputable def c751tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8b6b8f10002006bbcc010fb5b76e2f54ed6ddb8cd53b5b76e00438d6ddb8bd5235b76e2f53b76bcb4bd4e01af2d3353806bcb4cd4eddaf2d33548d6ddb8
noncomputable def c751tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2919686191788) c751tll c751tlr
noncomputable def c751trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22dbb59d25eab6ed69497a800359d0001b5cc804002000359d3e6a000d67400000032010000d74480497aed6d3ec25ea35b4fb0f9a8d6d3ec3e6bb5b4fb00000d73201
noncomputable def c751trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbd4fb5b5d9f353ed6d7670009b5b5d7ef538d6d767cd4e35b5d9c04bb76b6d6a9f2ddadb5804b806b6d6000001ae648000376b992a9f201adb580020d6d75f
noncomputable def c751tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1072313382309) c751trl c751trr
noncomputable def c751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 594983884) c751tl c751tr
noncomputable def c751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x5b76b6bb6b68d6d6ed601ac0018000), (unpackWindows 8 3 5 0xa9f2025cf9a92f5cd4f7a9c0020000), c751t⟩
theorem c751tll_closed : every (GhostNGram.checkLocal c751M c751S 2) c751tll.values = true := by
  decide +kernel
theorem c751tlr_closed : every (GhostNGram.checkLocal c751M c751S 2) c751tlr.values = true := by
  decide +kernel
theorem c751tl_closed : every (GhostNGram.checkLocal c751M c751S 2) c751tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2919686191788) c751tll c751tlr (by decide +kernel) c751tll_closed c751tlr_closed
theorem c751trl_closed : every (GhostNGram.checkLocal c751M c751S 2) c751trl.values = true := by
  decide +kernel
theorem c751trr_closed : every (GhostNGram.checkLocal c751M c751S 2) c751trr.values = true := by
  decide +kernel
theorem c751tr_closed : every (GhostNGram.checkLocal c751M c751S 2) c751tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1072313382309) c751trl c751trr (by decide +kernel) c751trl_closed c751trr_closed
theorem c751t_closed : every (GhostNGram.checkLocal c751M c751S 2) c751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 594983884) c751tl c751tr (by decide +kernel) c751tl_closed c751tr_closed
noncomputable def c751 : VerifiedNonhalting4 := ⟨c751M,
  GhostNGram.check_neverHalts c751M c751S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c751t_closed)⟩
noncomputable def c752M : Machine 4 := unpackMachine4 14143664637
noncomputable def c752tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3fcfcff003fc3c3f3f0fc0cff0f03cfc0f3f030000c03030000f030fc
noncomputable def c752tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fffffffffcff80fff0fffc03f20cff8f0fd03f0400fdfc3f4f3fe
noncomputable def c752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c752tl c752tr
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c752t⟩
theorem c752tl_closed : every (GhostNGram.checkLocal c752M c752S 2) c752tl.values = true := by
  decide +kernel
theorem c752tr_closed : every (GhostNGram.checkLocal c752M c752S 2) c752tr.values = true := by
  decide +kernel
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 2) c752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c752tl c752tr (by decide +kernel) c752tl_closed c752tr_closed
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
noncomputable def c753M : Machine 4 := unpackMachine4 16703664637
noncomputable def c753t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcff80fff3c3f40fc1003f403f200ff0f03c0c3f3f030000c03030000f000c1
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c753t⟩
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 2) c753t.values = true := by
  decide +kernel
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 20543664637
noncomputable def c754tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffc3cff3f3fc00ff0f0fcfc3f033fcfc0f0003c3c0f3f030000c0303003fc030fc
noncomputable def c754tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffff0fffcfffffcff833fe3cff80ffffc3f400fd3c3f400c13fff3fffc03f0403f2
noncomputable def c754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c754tl c754tr
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c754t⟩
theorem c754tl_closed : every (GhostNGram.checkLocal c754M c754S 2) c754tl.values = true := by
  decide +kernel
theorem c754tr_closed : every (GhostNGram.checkLocal c754M c754S 2) c754tr.values = true := by
  decide +kernel
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 2) c754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c754tl c754tr (by decide +kernel) c754tl_closed c754tr_closed
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 21823664637
noncomputable def c755tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1d9ba56d9a49e6e95b669279b80039a4012a000e691d9b80039a4012a95b6690002000038c25660000e32b338000180000000006000438000180bcce0000603379800038c
noncomputable def c755tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcde6d4af2d00020069ac4cde634af2d0007352bcb42566d4af2d2f3cada9bac001c34af2d00ecada9bacacf201a6eb2f3c8069bacacf2b6a6eb09598d2bcb4
noncomputable def c755tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 63485418412) c755tll c755tlr
noncomputable def c755trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2da98ba012a01a573b379a56d4e5001c95b5394959a56d4e5000001a6248002000349d2566000d27400035312010000000c8040000d31201000095b5c47379800349d
noncomputable def c755trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xacf2d4adb7ef3cb52b6dfacf234adb7ef3c8d2b6df03b2d4adb7c0020d2b6d70008d4adb5dd9bada95ce9e6e01a573804aada95ce9e6eb6a57380ec8d2b6df
noncomputable def c755tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2034606970318) c755trl c755trr
noncomputable def c755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 584751812) c755tl c755tr
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x95b5a958d2b5b5201a40018000), (unpackWindows 11 3 5 0x179e6b3c81d99e6eecdc04ae6f3256600380020000), c755t⟩
theorem c755tll_closed : every (GhostNGram.checkLocal c755M c755S 2) c755tll.values = true := by
  decide +kernel
theorem c755tlr_closed : every (GhostNGram.checkLocal c755M c755S 2) c755tlr.values = true := by
  decide +kernel
theorem c755tl_closed : every (GhostNGram.checkLocal c755M c755S 2) c755tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 63485418412) c755tll c755tlr (by decide +kernel) c755tll_closed c755tlr_closed
theorem c755trl_closed : every (GhostNGram.checkLocal c755M c755S 2) c755trl.values = true := by
  decide +kernel
theorem c755trr_closed : every (GhostNGram.checkLocal c755M c755S 2) c755trr.values = true := by
  decide +kernel
theorem c755tr_closed : every (GhostNGram.checkLocal c755M c755S 2) c755tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2034606970318) c755trl c755trr (by decide +kernel) c755trl_closed c755trr_closed
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 2) c755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 584751812) c755tl c755tr (by decide +kernel) c755tl_closed c755tr_closed
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 23103664637
noncomputable def c756tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x24ee01a6ab2f5b8069aac0126000e29277a80038a4adea000e290002000038c24e20000e327138000180000000006000438000180ac4e0000602f58800038c
noncomputable def c756tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x200699bc000895b66f0049adabbb49deab6aeed2b7aadabbb4012634aeed277a8d2bbb4bd6e95b6ab093bb56daacbd6ed5b6ab2b7a8d2bbb4
noncomputable def c756tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 634486446764) c756tll c756tlr
noncomputable def c756trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9dea01a571ab7a80695c6000095b5e48000356d792012601a5718938800349dbd62000d2740002daf2010000000c8040000d2f2010008000d2740000069792
noncomputable def c756trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x93badab6d7bd6eb6adb5c0022dab6cf24ee34adb5ef5b8d2b6d79dead5b577ab7ab56d5de9dea95b577ab7aa56d5de0126d5b57780020d2b6cf
noncomputable def c756tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 19769251294) c756trl c756trr
noncomputable def c756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 592894396) c756tl c756tr
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xd5b52b6adab1a5601a40018000), (unpackWindows 9 3 5 0x5eb724ef5bd677a8093bd6249c40020000), c756t⟩
theorem c756tll_closed : every (GhostNGram.checkLocal c756M c756S 2) c756tll.values = true := by
  decide +kernel
theorem c756tlr_closed : every (GhostNGram.checkLocal c756M c756S 2) c756tlr.values = true := by
  decide +kernel
theorem c756tl_closed : every (GhostNGram.checkLocal c756M c756S 2) c756tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 634486446764) c756tll c756tlr (by decide +kernel) c756tll_closed c756tlr_closed
theorem c756trl_closed : every (GhostNGram.checkLocal c756M c756S 2) c756trl.values = true := by
  decide +kernel
theorem c756trr_closed : every (GhostNGram.checkLocal c756M c756S 2) c756trr.values = true := by
  decide +kernel
theorem c756tr_closed : every (GhostNGram.checkLocal c756M c756S 2) c756tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 19769251294) c756trl c756trr (by decide +kernel) c756trl_closed c756trr_closed
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 2) c756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 592894396) c756tl c756tr (by decide +kernel) c756tl_closed c756tr_closed
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part091
