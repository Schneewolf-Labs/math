import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part186
noncomputable def c1052M : Machine 4 := unpackMachine4 1430839217
noncomputable def c1052tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcc9b16f40000eac7990196000ea857058003aa10000000ca04003000359500000000600cb4000018082d00000600000326c799
noncomputable def c1052tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xcb800035d582e0c9b1734cb80eac5cd82e03ab17357058eac9c10196c9b2705705b26c9c101963ab2704cb8326c5cd
noncomputable def c1052tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 820692413) c1052tll c1052tlr
noncomputable def c1052trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc01d58b8003559362e32e1564d8ba0b8559362e000d364d8b8cb84d9362e00000194c080004d8f3020001563cc0a0b84d9362e
noncomputable def c1052trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x170580758330197564e0cd705d593833019601d60cc065cd9383382e001d58b8065800040f5c16000103d705cd93833
noncomputable def c1052tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 874026325550) c1052trl c1052trr
noncomputable def c1052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2248415393237) c1052tl c1052tr
noncomputable def c1052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1d6ac9cd931d58c9b00018000), (unpackWindows 6 3 5 0x20b819705c16032c0030000), c1052t⟩
theorem c1052tll_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052tll.values = true := by
  decide +kernel
theorem c1052tlr_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052tlr.values = true := by
  decide +kernel
theorem c1052tl_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 820692413) c1052tll c1052tlr (by decide +kernel) c1052tll_closed c1052tlr_closed
theorem c1052trl_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052trl.values = true := by
  decide +kernel
theorem c1052trr_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052trr.values = true := by
  decide +kernel
theorem c1052tr_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 874026325550) c1052trl c1052trr (by decide +kernel) c1052trl_closed c1052trr_closed
theorem c1052t_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2248415393237) c1052tl c1052tr (by decide +kernel) c1052tl_closed c1052tr_closed
noncomputable def c1052 : VerifiedNonhalting4 := ⟨c1052M,
  GhostNGram.check_neverHalts c1052M c1052S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1052t_closed)⟩
noncomputable def c1053M : Machine 4 := unpackMachine4 1494839217
noncomputable def c1053tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30310f0c4ccf030fc0cff030cc0cf30000c0c030330c0c0f0
noncomputable def c1053tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3d003f433f10ffc4033d003c430f10ccc40f310fcc43cf1
noncomputable def c1053tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c1053tll c1053tlr
noncomputable def c1053trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccce00f3800ce303380cce33038c30e0330803c230038cf0e
noncomputable def c1053trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c300f0f03c330f0f30c33c303f38cfce0c30c3fc3
noncomputable def c1053tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50126) c1053trl c1053trr
noncomputable def c1053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c1053tl c1053tr
noncomputable def c1053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1053t⟩
theorem c1053tll_closed : every (GhostNGram.checkLocal c1053M c1053S 2) c1053tll.values = true := by
  decide +kernel
theorem c1053tlr_closed : every (GhostNGram.checkLocal c1053M c1053S 2) c1053tlr.values = true := by
  decide +kernel
theorem c1053tl_closed : every (GhostNGram.checkLocal c1053M c1053S 2) c1053tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c1053tll c1053tlr (by decide +kernel) c1053tll_closed c1053tlr_closed
theorem c1053trl_closed : every (GhostNGram.checkLocal c1053M c1053S 2) c1053trl.values = true := by
  decide +kernel
theorem c1053trr_closed : every (GhostNGram.checkLocal c1053M c1053S 2) c1053trr.values = true := by
  decide +kernel
theorem c1053tr_closed : every (GhostNGram.checkLocal c1053M c1053S 2) c1053tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50126) c1053trl c1053trr (by decide +kernel) c1053trl_closed c1053trr_closed
theorem c1053t_closed : every (GhostNGram.checkLocal c1053M c1053S 2) c1053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c1053tl c1053tr (by decide +kernel) c1053tl_closed c1053tr_closed
noncomputable def c1053 : VerifiedNonhalting4 := ⟨c1053M,
  GhostNGram.check_neverHalts c1053M c1053S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1053t_closed)⟩
noncomputable def c1054M : Machine 4 := unpackMachine4 1750839217
noncomputable def c1054t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0c300f0330803c200f3830f103cf40f31000c0c030003c400fd
noncomputable def c1054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 2 3 2 0xc0), c1054t⟩
theorem c1054t_closed : every (GhostNGram.checkLocal c1054M c1054S 2) c1054t.values = true := by
  decide +kernel
noncomputable def c1054 : VerifiedNonhalting4 := ⟨c1054M,
  GhostNGram.check_neverHalts c1054M c1054S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1054t_closed)⟩
noncomputable def c1055M : Machine 4 := unpackMachine4 1814839217
noncomputable def c1055tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c4cff0000c4cf30000c0c030330c0c3f0
noncomputable def c1055tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f40c3d03cf43ff1003c430f10f3c4003d
noncomputable def c1055tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c1055tll c1055tlr
noncomputable def c1055tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3c300f0f03c33c30f00c3f030ff0c0fce03c3803ce0003800c20330803c2030383003
noncomputable def c1055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c1055tl c1055tr
noncomputable def c1055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1055t⟩
theorem c1055tll_closed : every (GhostNGram.checkLocal c1055M c1055S 2) c1055tll.values = true := by
  decide +kernel
theorem c1055tlr_closed : every (GhostNGram.checkLocal c1055M c1055S 2) c1055tlr.values = true := by
  decide +kernel
theorem c1055tl_closed : every (GhostNGram.checkLocal c1055M c1055S 2) c1055tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c1055tll c1055tlr (by decide +kernel) c1055tll_closed c1055tlr_closed
theorem c1055tr_closed : every (GhostNGram.checkLocal c1055M c1055S 2) c1055tr.values = true := by
  decide +kernel
theorem c1055t_closed : every (GhostNGram.checkLocal c1055M c1055S 2) c1055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c1055tl c1055tr (by decide +kernel) c1055tl_closed c1055tr_closed
noncomputable def c1055 : VerifiedNonhalting4 := ⟨c1055M,
  GhostNGram.check_neverHalts c1055M c1055S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1055t_closed)⟩
noncomputable def c1056M : Machine 4 := unpackMachine4 2070839217
noncomputable def c1056tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff3d003f43f3dfc3c40f3d3fcf400f10c3c7c030000c0c03003cc4f0f1
noncomputable def c1056tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03ff00f0cfccf3f3fcfcc33ce3cf3803c2fc3f40cc200f3bf3ce
noncomputable def c1056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c1056tl c1056tr
noncomputable def c1056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c1056t⟩
theorem c1056tl_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tl.values = true := by
  decide +kernel
theorem c1056tr_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tr.values = true := by
  decide +kernel
theorem c1056t_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c1056tl c1056tr (by decide +kernel) c1056tl_closed c1056tr_closed
noncomputable def c1056 : VerifiedNonhalting4 := ⟨c1056M,
  GhostNGram.check_neverHalts c1056M c1056S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1056t_closed)⟩
noncomputable def c1057M : Machine 4 := unpackMachine4 2134839217
noncomputable def c1057tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x19e01c3796cf48000302000c3ec9f540000fb2a99019e000fac4cfd800ade5de6c0001e5400000032817a6c0001e55e93000028100000000600cf60000180de4c0000a040030003795
noncomputable def c1057tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xcfd8003cc3019e01f732c067800060f4d9e000120f36780004837ef600032af7bc8005b1a000c01f64f9fbc800050e00000194c080007655302b3d20016c68cfc8003876
noncomputable def c1057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3830171304706) c1057tl c1057tr
noncomputable def c1057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xfa3ec80018000), (unpackWindows 11 3 5 0xfdeccfdef79de6cf4db367a6cf019f67a40030000), c1057t⟩
theorem c1057tl_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057tl.values = true := by
  decide +kernel
theorem c1057tr_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057tr.values = true := by
  decide +kernel
theorem c1057t_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3830171304706) c1057tl c1057tr (by decide +kernel) c1057tl_closed c1057tr_closed
noncomputable def c1057 : VerifiedNonhalting4 := ⟨c1057M,
  GhostNGram.check_neverHalts c1057M c1057S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1057t_closed)⟩
noncomputable def c1058M : Machine 4 := unpackMachine4 2454839217
noncomputable def c1058t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffcc300f03f3803c200f3833f3003f430f103cf40f31000c0c030003c40cc2
noncomputable def c1058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 2 3 2 0xc0), c1058t⟩
theorem c1058t_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058t.values = true := by
  decide +kernel
noncomputable def c1058 : VerifiedNonhalting4 := ⟨c1058M,
  GhostNGram.check_neverHalts c1058M c1058S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1058t_closed)⟩
noncomputable def c1059M : Machine 4 := unpackMachine4 1306039237
noncomputable def c1059tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc40fd33c40f1c3c43f10f300ccc33000c00c3030c0333cc
noncomputable def c1059tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3f3ce3f083ce303cf020f083020ff73fdcc0b3c2
noncomputable def c1059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1059tl c1059tr
noncomputable def c1059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1059t⟩
theorem c1059tl_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059tl.values = true := by
  decide +kernel
theorem c1059tr_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059tr.values = true := by
  decide +kernel
theorem c1059t_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1059tl c1059tr (by decide +kernel) c1059tl_closed c1059tr_closed
noncomputable def c1059 : VerifiedNonhalting4 := ⟨c1059M,
  GhostNGram.check_neverHalts c1059M c1059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1059t_closed)⟩
noncomputable def c1060M : Machine 4 := unpackMachine4 1306039337
noncomputable def c1060tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf300f1c03330cc330f30c3c0c3000c3030ccc33f0
noncomputable def c1060tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3c3ce303cf0f0ff43020fc4ff103f43c2
noncomputable def c1060t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1060tl c1060tr
noncomputable def c1060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1060t⟩
theorem c1060tl_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060tl.values = true := by
  decide +kernel
theorem c1060tr_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060tr.values = true := by
  decide +kernel
theorem c1060t_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1060tl c1060tr (by decide +kernel) c1060tl_closed c1060tr_closed
noncomputable def c1060 : VerifiedNonhalting4 := ⟨c1060M,
  GhostNGram.check_neverHalts c1060M c1060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1060t_closed)⟩
noncomputable def c1061M : Machine 4 := unpackMachine4 1306039357
noncomputable def c1061tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc40f1c3333cc30c73f0c03333000c3030c3c330c
noncomputable def c1061tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf0f38c0f3c3c3020f080fd0fc4ff10ff40ce
noncomputable def c1061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1061tl c1061tr
noncomputable def c1061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1061t⟩
theorem c1061tl_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061tl.values = true := by
  decide +kernel
theorem c1061tr_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061tr.values = true := by
  decide +kernel
theorem c1061t_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1061tl c1061tr (by decide +kernel) c1061tl_closed c1061tr_closed
noncomputable def c1061 : VerifiedNonhalting4 := ⟨c1061M,
  GhostNGram.check_neverHalts c1061M c1061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1061t_closed)⟩
noncomputable def c1062M : Machine 4 := unpackMachine4 1306039437
noncomputable def c1062tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fd30ff400fd00fc4c3f1303f400f10c3c73030000c0c030300f330f1
noncomputable def c1062tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33f30cf30f38300fcc03c3fc2cff0803c20fc0b3f0203f0803ce
noncomputable def c1062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3842) c1062tl c1062tr
noncomputable def c1062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1062t⟩
theorem c1062tl_closed : every (GhostNGram.checkLocal c1062M c1062S 2) c1062tl.values = true := by
  decide +kernel
theorem c1062tr_closed : every (GhostNGram.checkLocal c1062M c1062S 2) c1062tr.values = true := by
  decide +kernel
theorem c1062t_closed : every (GhostNGram.checkLocal c1062M c1062S 2) c1062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3842) c1062tl c1062tr (by decide +kernel) c1062tl_closed c1062tr_closed
noncomputable def c1062 : VerifiedNonhalting4 := ⟨c1062M,
  GhostNGram.check_neverHalts c1062M c1062S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1062t_closed)⟩
noncomputable def c1063M : Machine 4 := unpackMachine4 1306039457
noncomputable def c1063tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccc08c3fd0cc08c0fd30fc400fd00ff730f1303c430f1cc0c40030300c0c03c003c403f1
noncomputable def c1063tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330cfcc03c30cf30f38c0ce00f38300f0ff0b33c203f0803c20fc0b3f020cf0b3fc2
noncomputable def c1063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3842) c1063tl c1063tr
noncomputable def c1063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1063t⟩
theorem c1063tl_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063tl.values = true := by
  decide +kernel
theorem c1063tr_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063tr.values = true := by
  decide +kernel
theorem c1063t_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3842) c1063tl c1063tr (by decide +kernel) c1063tl_closed c1063tr_closed
noncomputable def c1063 : VerifiedNonhalting4 := ⟨c1063M,
  GhostNGram.check_neverHalts c1063M c1063S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1063t_closed)⟩
noncomputable def c1064M : Machine 4 := unpackMachine4 1306039537
noncomputable def c1064tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1c3f33fc03c4ff000c303033c303c
noncomputable def c1064tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cc0f333c3c203f43fd0c083ce
noncomputable def c1064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1064tl c1064tr
noncomputable def c1064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1064t⟩
theorem c1064tl_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064tl.values = true := by
  decide +kernel
theorem c1064tr_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064tr.values = true := by
  decide +kernel
theorem c1064t_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1064tl c1064tr (by decide +kernel) c1064tl_closed c1064tr_closed
noncomputable def c1064 : VerifiedNonhalting4 := ⟨c1064M,
  GhostNGram.check_neverHalts c1064M c1064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1064t_closed)⟩
noncomputable def c1065M : Machine 4 := unpackMachine4 1306039557
noncomputable def c1065tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f133c70fc00c3030c0f33fc
noncomputable def c1065tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cc0f333c3c203f43fd0c083ce
noncomputable def c1065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1065tl c1065tr
noncomputable def c1065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1065t⟩
theorem c1065tl_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tl.values = true := by
  decide +kernel
theorem c1065tr_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tr.values = true := by
  decide +kernel
theorem c1065t_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1065tl c1065tr (by decide +kernel) c1065tl_closed c1065tr_closed
noncomputable def c1065 : VerifiedNonhalting4 := ⟨c1065M,
  GhostNGram.check_neverHalts c1065M c1065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1065t_closed)⟩
noncomputable def c1066M : Machine 4 := unpackMachine4 1501239217
noncomputable def c1066t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f00f0803ce03c0c30f1000c0c030003c400fd
noncomputable def c1066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1066t⟩
theorem c1066t_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066t.values = true := by
  decide +kernel
noncomputable def c1066 : VerifiedNonhalting4 := ⟨c1066M,
  GhostNGram.check_neverHalts c1066M c1066S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1066t_closed)⟩
noncomputable def c1067M : Machine 4 := unpackMachine4 1693239217
noncomputable def c1067tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3c4cff0003c430f1330c0cf30000c0c030030c0c3f0
noncomputable def c1067tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f03c0c300f0f03c03ce003f40cfd00f080fce
noncomputable def c1067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c1067tl c1067tr
noncomputable def c1067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1067t⟩
theorem c1067tl_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067tl.values = true := by
  decide +kernel
theorem c1067tr_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067tr.values = true := by
  decide +kernel
theorem c1067t_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c1067tl c1067tr (by decide +kernel) c1067tl_closed c1067tr_closed
noncomputable def c1067 : VerifiedNonhalting4 := ⟨c1067M,
  GhostNGram.check_neverHalts c1067M c1067S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1067t_closed)⟩
noncomputable def c1068M : Machine 4 := unpackMachine4 1757239217
noncomputable def c1068tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3d030f43cf1003c430f10ffc4c3f033fc0cc30000c0c03033cc00c31
noncomputable def c1068tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf03c3f0f03c0c3f030c03c0fce0c00c03c2033f400c200f383c03
noncomputable def c1068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c1068tl c1068tr
noncomputable def c1068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1068t⟩
theorem c1068tl_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068tl.values = true := by
  decide +kernel
theorem c1068tr_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068tr.values = true := by
  decide +kernel
theorem c1068t_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c1068tl c1068tr (by decide +kernel) c1068tl_closed c1068tr_closed
noncomputable def c1068 : VerifiedNonhalting4 := ⟨c1068M,
  GhostNGram.check_neverHalts c1068M c1068S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1068t_closed)⟩
noncomputable def c1069M : Machine 4 := unpackMachine4 1821239217
noncomputable def c1069tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3133fc00031030c4cf30000c0c030330c0c3f0
noncomputable def c1069tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x203cf400fd033f4003d0c3c43cf10ffc40c3d
noncomputable def c1069tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1069tll c1069tlr
noncomputable def c1069trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303c3803ce03f38000e003080cc200f080c0e
noncomputable def c1069trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f0ff0c300f0f03c3f030300c3c0303c0c33c3
noncomputable def c1069tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12291) c1069trl c1069trr
noncomputable def c1069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3074) c1069tl c1069tr
noncomputable def c1069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1069t⟩
theorem c1069tll_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069tll.values = true := by
  decide +kernel
theorem c1069tlr_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069tlr.values = true := by
  decide +kernel
theorem c1069tl_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1069tll c1069tlr (by decide +kernel) c1069tll_closed c1069tlr_closed
theorem c1069trl_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069trl.values = true := by
  decide +kernel
theorem c1069trr_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069trr.values = true := by
  decide +kernel
theorem c1069tr_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12291) c1069trl c1069trr (by decide +kernel) c1069trl_closed c1069trr_closed
theorem c1069t_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3074) c1069tl c1069tr (by decide +kernel) c1069tl_closed c1069tr_closed
noncomputable def c1069 : VerifiedNonhalting4 := ⟨c1069M,
  GhostNGram.check_neverHalts c1069M c1069S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1069t_closed)⟩
noncomputable def c1070M : Machine 4 := unpackMachine4 1885239217
noncomputable def c1070tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc400f10c3c43cf133cc0c3f0000c0c030330c0cff0
noncomputable def c1070tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c0f030c03c3c0f03f380003033f403c200f380c03
noncomputable def c1070t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c1070tl c1070tr
noncomputable def c1070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1070t⟩
theorem c1070tl_closed : every (GhostNGram.checkLocal c1070M c1070S 2) c1070tl.values = true := by
  decide +kernel
theorem c1070tr_closed : every (GhostNGram.checkLocal c1070M c1070S 2) c1070tr.values = true := by
  decide +kernel
theorem c1070t_closed : every (GhostNGram.checkLocal c1070M c1070S 2) c1070t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c1070tl c1070tr (by decide +kernel) c1070tl_closed c1070tr_closed
noncomputable def c1070 : VerifiedNonhalting4 := ⟨c1070M,
  GhostNGram.check_neverHalts c1070M c1070S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1070t_closed)⟩
noncomputable def c1071M : Machine 4 := unpackMachine4 2077239217
noncomputable def c1071t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccc300f00f0803ce03f3833f10ffc400f1000c0c0300c3c400fd
noncomputable def c1071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1071t⟩
theorem c1071t_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071t.values = true := by
  decide +kernel
noncomputable def c1071 : VerifiedNonhalting4 := ⟨c1071M,
  GhostNGram.check_neverHalts c1071M c1071S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1071t_closed)⟩
noncomputable def c1072M : Machine 4 := unpackMachine4 2141239217
noncomputable def c1072tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c23cf08c0fdf03f403c20c3c730f1000c0c030003c400fd
noncomputable def c1072tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc03cff33ffccc300f03ccc3f3300f38c3cef0f3b3f33
noncomputable def c1072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259010) c1072tl c1072tr
noncomputable def c1072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1072t⟩
theorem c1072tl_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072tl.values = true := by
  decide +kernel
theorem c1072tr_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072tr.values = true := by
  decide +kernel
theorem c1072t_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259010) c1072tl c1072tr (by decide +kernel) c1072tl_closed c1072tr_closed
noncomputable def c1072 : VerifiedNonhalting4 := ⟨c1072M,
  GhostNGram.check_neverHalts c1072M c1072S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1072t_closed)⟩
noncomputable def c1073M : Machine 4 := unpackMachine4 2397239217
noncomputable def c1073t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3c0f330c03c03ce033f403c203f383ff10c3c40cf133fc00030300c0c3f0003c400fd
noncomputable def c1073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1073t⟩
theorem c1073t_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073t.values = true := by
  decide +kernel
noncomputable def c1073 : VerifiedNonhalting4 := ⟨c1073M,
  GhostNGram.check_neverHalts c1073M c1073S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1073t_closed)⟩
noncomputable def c1074M : Machine 4 := unpackMachine4 2461239217
noncomputable def c1074t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffcc300f03ccc03ce03f3833f3033080f3d003f400f1000c0c0300c3c403c2
noncomputable def c1074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 2 3 2 0xc0), c1074t⟩
theorem c1074t_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074t.values = true := by
  decide +kernel
noncomputable def c1074 : VerifiedNonhalting4 := ⟨c1074M,
  GhostNGram.check_neverHalts c1074M c1074S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1074t_closed)⟩
noncomputable def c1075M : Machine 4 := unpackMachine4 2525239217
noncomputable def c1075tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfd0c3c43ff1003f4cff0000c0c03030fc000f1
noncomputable def c1075tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3c0ff30c03c0cf300f380fce03ccc03f3
noncomputable def c1075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c1075tl c1075tr
noncomputable def c1075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1075t⟩
theorem c1075tl_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075tl.values = true := by
  decide +kernel
theorem c1075tr_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075tr.values = true := by
  decide +kernel
theorem c1075t_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c1075tl c1075tr (by decide +kernel) c1075tl_closed c1075tr_closed
noncomputable def c1075 : VerifiedNonhalting4 := ⟨c1075M,
  GhostNGram.check_neverHalts c1075M c1075S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1075t_closed)⟩
noncomputable def c1076M : Machine 4 := unpackMachine4 1315639237
noncomputable def c1076t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f0ffb3fecf0b0fd0f08fc233c40f1c3c700c00c303033300fd
noncomputable def c1076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1076t⟩
theorem c1076t_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076t.values = true := by
  decide +kernel
noncomputable def c1076 : VerifiedNonhalting4 := ⟨c1076M,
  GhostNGram.check_neverHalts c1076M c1076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1076t_closed)⟩
noncomputable def c1077M : Machine 4 := unpackMachine4 1315639277
noncomputable def c1077t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303c3fecff8fc20f0b3c2c0f80fdc3c4cf13330030c0c0c3003c70fd
noncomputable def c1077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1077t⟩
theorem c1077t_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077t.values = true := by
  decide +kernel
noncomputable def c1077 : VerifiedNonhalting4 := ⟨c1077M,
  GhostNGram.check_neverHalts c1077M c1077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1077t_closed)⟩
noncomputable def c1078M : Machine 4 := unpackMachine4 1315639297
noncomputable def c1078t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fcffb00f3f083c2cf083fe03f70f133c4ccc00c303003c70fd
noncomputable def c1078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1078t⟩
theorem c1078t_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078t.values = true := by
  decide +kernel
noncomputable def c1078 : VerifiedNonhalting4 := ⟨c1078M,
  GhostNGram.check_neverHalts c1078M c1078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1078t_closed)⟩
noncomputable def c1079M : Machine 4 := unpackMachine4 1315639337
noncomputable def c1079tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc330cccc03030ccc30f30c3c0c3000c3030ccc33f0
noncomputable def c1079tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf0ff8c0f3c3c0fd0ff4cf13f300f13fc43c2
noncomputable def c1079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c1079tl c1079tr
noncomputable def c1079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1079t⟩
theorem c1079tl_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079tl.values = true := by
  decide +kernel
theorem c1079tr_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079tr.values = true := by
  decide +kernel
theorem c1079t_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c1079tl c1079tr (by decide +kernel) c1079tl_closed c1079tr_closed
noncomputable def c1079 : VerifiedNonhalting4 := ⟨c1079M,
  GhostNGram.check_neverHalts c1079M c1079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1079t_closed)⟩
noncomputable def c1080M : Machine 4 := unpackMachine4 1315639437
noncomputable def c1080tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f3f00f133c7c3c00c3030f0c0cfc
noncomputable def c1080tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fffe303c3fe33f7cfd0f08ffe
noncomputable def c1080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1080tl c1080tr
noncomputable def c1080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1080t⟩
theorem c1080tl_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080tl.values = true := by
  decide +kernel
theorem c1080tr_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080tr.values = true := by
  decide +kernel
theorem c1080t_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1080tl c1080tr (by decide +kernel) c1080tl_closed c1080tr_closed
noncomputable def c1080 : VerifiedNonhalting4 := ⟨c1080M,
  GhostNGram.check_neverHalts c1080M c1080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1080t_closed)⟩
noncomputable def c1081M : Machine 4 := unpackMachine4 1315639477
noncomputable def c1081tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03c4cf1f3c4cfc00c3030f0c3cfc
noncomputable def c1081tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fffe303c3fef3f43c2f0f8ffe
noncomputable def c1081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1081tl c1081tr
noncomputable def c1081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1081t⟩
theorem c1081tl_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081tl.values = true := by
  decide +kernel
theorem c1081tr_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081tr.values = true := by
  decide +kernel
theorem c1081t_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1081tl c1081tr (by decide +kernel) c1081tl_closed c1081tr_closed
noncomputable def c1081 : VerifiedNonhalting4 := ⟨c1081M,
  GhostNGram.check_neverHalts c1081M c1081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1081t_closed)⟩
noncomputable def c1082M : Machine 4 := unpackMachine4 1315639497
noncomputable def c1082t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f3ff83c20ffbffef3c40f133c4cfc00c3030f3f00fd
noncomputable def c1082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1082t⟩
theorem c1082t_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082t.values = true := by
  decide +kernel
noncomputable def c1082 : VerifiedNonhalting4 := ⟨c1082M,
  GhostNGram.check_neverHalts c1082M c1082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1082t_closed)⟩
noncomputable def c1083M : Machine 4 := unpackMachine4 1315639537
noncomputable def c1083tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff30fc33f03fc0fc0ff000c303033c303c
noncomputable def c1083tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3fe303cccf03f43fd03c4cf10fc43c2
noncomputable def c1083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1083tl c1083tr
noncomputable def c1083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1083t⟩
theorem c1083tl_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tl.values = true := by
  decide +kernel
theorem c1083tr_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tr.values = true := by
  decide +kernel
theorem c1083t_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1083tl c1083tr (by decide +kernel) c1083tl_closed c1083tr_closed
noncomputable def c1083 : VerifiedNonhalting4 := ⟨c1083M,
  GhostNGram.check_neverHalts c1083M c1083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1083t_closed)⟩
noncomputable def c1084M : Machine 4 := unpackMachine4 1315639557
noncomputable def c1084t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cccf0ff43c20ff80f133c703c00c303033f00fd
noncomputable def c1084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1084t⟩
theorem c1084t_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084t.values = true := by
  decide +kernel
noncomputable def c1084 : VerifiedNonhalting4 := ⟨c1084M,
  GhostNGram.check_neverHalts c1084M c1084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1084t_closed)⟩
noncomputable def c1085M : Machine 4 := unpackMachine4 1315639577
noncomputable def c1085t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03f43c20ff80f100c303033f0cf1
noncomputable def c1085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1085t⟩
theorem c1085t_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085t.values = true := by
  decide +kernel
noncomputable def c1085 : VerifiedNonhalting4 := ⟨c1085M,
  GhostNGram.check_neverHalts c1085M c1085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1085t_closed)⟩
noncomputable def c1086M : Machine 4 := unpackMachine4 1318839217
noncomputable def c1086t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f3ff83c20ffbffe33f7cf103f40f100c303033c7cfd
noncomputable def c1086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1086t⟩
theorem c1086t_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086t.values = true := by
  decide +kernel
noncomputable def c1086 : VerifiedNonhalting4 := ⟨c1086M,
  GhostNGram.check_neverHalts c1086M c1086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1086t_closed)⟩
noncomputable def c1087M : Machine 4 := unpackMachine4 1386039217
noncomputable def c1087tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc2f30b0fdc0f40fdf00b0f133c703100c303003c7cf1
noncomputable def c1087tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300cc0fcff8ffefff8cfef3fbfc2cf08fc2f0f83fe
noncomputable def c1087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1087tl c1087tr
noncomputable def c1087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1087t⟩
theorem c1087tl_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tl.values = true := by
  decide +kernel
theorem c1087tr_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tr.values = true := by
  decide +kernel
theorem c1087t_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1087tl c1087tr (by decide +kernel) c1087tl_closed c1087tr_closed
noncomputable def c1087 : VerifiedNonhalting4 := ⟨c1087M,
  GhostNGram.check_neverHalts c1087M c1087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1087t_closed)⟩
noncomputable def c1088M : Machine 4 := unpackMachine4 1450039217
noncomputable def c1088tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc2f30b0fdc0f40fdf00b0f133c703100c303003c7cf1
noncomputable def c1088tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300cc0fcff8ffefff8cfef3fbfc2cf08fc2f0f83fe
noncomputable def c1088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1088tl c1088tr
noncomputable def c1088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1088t⟩
theorem c1088tl_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tl.values = true := by
  decide +kernel
theorem c1088tr_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tr.values = true := by
  decide +kernel
theorem c1088t_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1088tl c1088tr (by decide +kernel) c1088tl_closed c1088tr_closed
noncomputable def c1088 : VerifiedNonhalting4 := ⟨c1088M,
  GhostNGram.check_neverHalts c1088M c1088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1088t_closed)⟩
noncomputable def c1089M : Machine 4 := unpackMachine4 1514039217
noncomputable def c1089tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc2c00bc0203f403dc0f70fd33c40f1c3c403100c3030c0c7cf1
noncomputable def c1089tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0ffff8c03cffbcfe0ff8ffef0f8fc2ff083c2330bcc2cf08cfe
noncomputable def c1089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c1089tl c1089tr
noncomputable def c1089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1089t⟩
theorem c1089tl_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tl.values = true := by
  decide +kernel
theorem c1089tr_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tr.values = true := by
  decide +kernel
theorem c1089t_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c1089tl c1089tr (by decide +kernel) c1089tl_closed c1089tr_closed
noncomputable def c1089 : VerifiedNonhalting4 := ⟨c1089M,
  GhostNGram.check_neverHalts c1089M c1089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1089t_closed)⟩
noncomputable def c1090M : Machine 4 := unpackMachine4 1578039217
noncomputable def c1090tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3083c2f0080fdc3f4cc2f3c70f133c703100c303003c703d
noncomputable def c1090tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03303c0033ffbffec00fcfe0ffbc3e3f0bfc233fb3fe
noncomputable def c1090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1090tl c1090tr
noncomputable def c1090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1090t⟩
theorem c1090tl_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090tl.values = true := by
  decide +kernel
theorem c1090tr_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090tr.values = true := by
  decide +kernel
theorem c1090t_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1090tl c1090tr (by decide +kernel) c1090tl_closed c1090tr_closed
noncomputable def c1090 : VerifiedNonhalting4 := ⟨c1090M,
  GhostNGram.check_neverHalts c1090M c1090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1090t_closed)⟩
noncomputable def c1091M : Machine 4 := unpackMachine4 1770039217
noncomputable def c1091tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0233080fd00f703dc3f70f133c703100c303003c7cf1
noncomputable def c1091tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03303cffe0ffb3fefffbc3e33f8fc20f0b3c2ff0bcfe
noncomputable def c1091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c1091tl c1091tr
noncomputable def c1091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1091t⟩
theorem c1091tl_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tl.values = true := by
  decide +kernel
theorem c1091tr_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tr.values = true := by
  decide +kernel
theorem c1091t_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c1091tl c1091tr (by decide +kernel) c1091tl_closed c1091tr_closed
noncomputable def c1091 : VerifiedNonhalting4 := ⟨c1091M,
  GhostNGram.check_neverHalts c1091M c1091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1091t_closed)⟩
noncomputable def c1092M : Machine 4 := unpackMachine4 1834039217
noncomputable def c1092tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330bcc230080fdc3f7c02f3c70f133c703100c303003c703d
noncomputable def c1092tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300cc0f3ff83fecffbffe33fb03ef0fbfc2cf08fc200fbcfe
noncomputable def c1092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1092tl c1092tr
noncomputable def c1092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1092t⟩
theorem c1092tl_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092tl.values = true := by
  decide +kernel
theorem c1092tr_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092tr.values = true := by
  decide +kernel
theorem c1092t_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1092tl c1092tr (by decide +kernel) c1092tl_closed c1092tr_closed
noncomputable def c1092 : VerifiedNonhalting4 := ⟨c1092M,
  GhostNGram.check_neverHalts c1092M c1092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1092t_closed)⟩
noncomputable def c1093M : Machine 4 := unpackMachine4 1898039217
noncomputable def c1093tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3083c2f0080fdc3f4cc2f3c70f133c703100c303003c703d
noncomputable def c1093tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300f303cc033ffbffe003fcfe0ffbc3e3f0bfc233fb3fe
noncomputable def c1093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1093tl c1093tr
noncomputable def c1093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1093t⟩
theorem c1093tl_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093tl.values = true := by
  decide +kernel
theorem c1093tr_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093tr.values = true := by
  decide +kernel
theorem c1093t_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1093tl c1093tr (by decide +kernel) c1093tl_closed c1093tr_closed
noncomputable def c1093 : VerifiedNonhalting4 := ⟨c1093M,
  GhostNGram.check_neverHalts c1093M c1093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1093t_closed)⟩
noncomputable def c1094M : Machine 4 := unpackMachine4 2026039217
noncomputable def c1094tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc2f3f7c02c3f703d03f4cfd33c40f1c3c7c3000c3030c0c7cf1
noncomputable def c1094tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ffffb3fe3ff8c33f3fbc3e33f8fc20f0b3c2ff083fe
noncomputable def c1094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c1094tl c1094tr
noncomputable def c1094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1094t⟩
theorem c1094tl_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tl.values = true := by
  decide +kernel
theorem c1094tr_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tr.values = true := by
  decide +kernel
theorem c1094t_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c1094tl c1094tr (by decide +kernel) c1094tl_closed c1094tr_closed
noncomputable def c1094 : VerifiedNonhalting4 := ⟨c1094M,
  GhostNGram.check_neverHalts c1094M c1094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1094t_closed)⟩
noncomputable def c1095M : Machine 4 := unpackMachine4 2090039217
noncomputable def c1095tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0233080fdf3c703dc3f40f1c3c703100c3030f0c4cf1
noncomputable def c1095tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33303cffe0ffb3fefffbc3e33f8fc20f0b3c2ff0bcfe
noncomputable def c1095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c1095tl c1095tr
noncomputable def c1095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1095t⟩
theorem c1095tl_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tl.values = true := by
  decide +kernel
theorem c1095tr_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tr.values = true := by
  decide +kernel
theorem c1095t_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c1095tl c1095tr (by decide +kernel) c1095tl_closed c1095tr_closed
noncomputable def c1095 : VerifiedNonhalting4 := ⟨c1095M,
  GhostNGram.check_neverHalts c1095M c1095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1095t_closed)⟩
noncomputable def c1096M : Machine 4 := unpackMachine4 2154039217
noncomputable def c1096tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc2f30b0fdc0f40fdf00b0f133c703100c303003c7cf1
noncomputable def c1096tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc0fcff8ffefff8cfef3fbfc2cf08fc2f0f83fe
noncomputable def c1096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1096tl c1096tr
noncomputable def c1096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1096t⟩
theorem c1096tl_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tl.values = true := by
  decide +kernel
theorem c1096tr_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tr.values = true := by
  decide +kernel
theorem c1096t_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1096tl c1096tr (by decide +kernel) c1096tl_closed c1096tr_closed
noncomputable def c1096 : VerifiedNonhalting4 := ⟨c1096M,
  GhostNGram.check_neverHalts c1096M c1096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1096t_closed)⟩
noncomputable def c1097M : Machine 4 := unpackMachine4 2218039217
noncomputable def c1097tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc2f30b0fdc0f40fdf00b0f133c703100c303003c7cf1
noncomputable def c1097tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33303fffecff8ffe30cccfef3fbfc2cf08fc2f0f83fe
noncomputable def c1097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1097tl c1097tr
noncomputable def c1097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1097t⟩
theorem c1097tl_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097tl.values = true := by
  decide +kernel
theorem c1097tr_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097tr.values = true := by
  decide +kernel
theorem c1097t_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1097tl c1097tr (by decide +kernel) c1097tl_closed c1097tr_closed
noncomputable def c1097 : VerifiedNonhalting4 := ⟨c1097M,
  GhostNGram.check_neverHalts c1097M c1097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1097t_closed)⟩
noncomputable def c1098M : Machine 4 := unpackMachine4 2410039217
noncomputable def c1098tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc2f30b0fdc0f40fdf00b0f133c703100c303003c7cf1
noncomputable def c1098tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc0fcff8ffefff8cfef3fbfc2cf08fc2f0f83fe
noncomputable def c1098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1098tl c1098tr
noncomputable def c1098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1098t⟩
theorem c1098tl_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tl.values = true := by
  decide +kernel
theorem c1098tr_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tr.values = true := by
  decide +kernel
theorem c1098t_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1098tl c1098tr (by decide +kernel) c1098tl_closed c1098tr_closed
noncomputable def c1098 : VerifiedNonhalting4 := ⟨c1098M,
  GhostNGram.check_neverHalts c1098M c1098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1098t_closed)⟩
noncomputable def c1099M : Machine 4 := unpackMachine4 2474039217
noncomputable def c1099tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3083c2f0080fdc3f4cc2f3c70f133c703100c303003c703d
noncomputable def c1099tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccc0f3ff83fecffbffe33f80fec3f8c3e3f0bfc2f0fbcfe
noncomputable def c1099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1099tl c1099tr
noncomputable def c1099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1099t⟩
theorem c1099tl_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tl.values = true := by
  decide +kernel
theorem c1099tr_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tr.values = true := by
  decide +kernel
theorem c1099t_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1099tl c1099tr (by decide +kernel) c1099tl_closed c1099tr_closed
noncomputable def c1099 : VerifiedNonhalting4 := ⟨c1099M,
  GhostNGram.check_neverHalts c1099M c1099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1099t_closed)⟩
noncomputable def c1100M : Machine 4 := unpackMachine4 1325239237
noncomputable def c1100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccfcff8c0f3f083c2cf083fe03f70f133c700c00c303003c70fd
noncomputable def c1100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1100t⟩
theorem c1100t_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100t.values = true := by
  decide +kernel
noncomputable def c1100 : VerifiedNonhalting4 := ⟨c1100M,
  GhostNGram.check_neverHalts c1100M c1100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1100t_closed)⟩
noncomputable def c1101M : Machine 4 := unpackMachine4 1325239337
noncomputable def c1101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f333c0fd0f083fec0300f100c303030c0cf1
noncomputable def c1101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1101t⟩
theorem c1101t_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101t.values = true := by
  decide +kernel
noncomputable def c1101 : VerifiedNonhalting4 := ⟨c1101M,
  GhostNGram.check_neverHalts c1101M c1101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1101t_closed)⟩
noncomputable def c1102M : Machine 4 := unpackMachine4 1325239357
noncomputable def c1102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cccf0f080fe0ff80f133c700c00c303030c40fd
noncomputable def c1102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1102t⟩
theorem c1102t_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102t.values = true := by
  decide +kernel
noncomputable def c1102 : VerifiedNonhalting4 := ⟨c1102M,
  GhostNGram.check_neverHalts c1102M c1102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1102t_closed)⟩
noncomputable def c1103M : Machine 4 := unpackMachine4 1325239437
noncomputable def c1103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333f3fe303cfc20f0b3c20ff80fdc3c4cf1c0f0030c0c0c3003c70fd
noncomputable def c1103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1103t⟩
theorem c1103t_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103t.values = true := by
  decide +kernel
noncomputable def c1103 : VerifiedNonhalting4 := ⟨c1103M,
  GhostNGram.check_neverHalts c1103M c1103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1103t_closed)⟩
noncomputable def c1104M : Machine 4 := unpackMachine4 1325239457
noncomputable def c1104tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc3c4cf103f4c3100c3030c0f00f1
noncomputable def c1104tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333f3fe303f0fecf08fc203f83fe
noncomputable def c1104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1104tl c1104tr
noncomputable def c1104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1104t⟩
theorem c1104tl_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104tl.values = true := by
  decide +kernel
theorem c1104tr_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104tr.values = true := by
  decide +kernel
theorem c1104t_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1104tl c1104tr (by decide +kernel) c1104tl_closed c1104tr_closed
noncomputable def c1104 : VerifiedNonhalting4 := ⟨c1104M,
  GhostNGram.check_neverHalts c1104M c1104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1104t_closed)⟩
noncomputable def c1105M : Machine 4 := unpackMachine4 1325239537
noncomputable def c1105t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cccf0ff43c20ff80f133c4cf000c3030c0f00fd
noncomputable def c1105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1105t⟩
theorem c1105t_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105t.values = true := by
  decide +kernel
noncomputable def c1105 : VerifiedNonhalting4 := ⟨c1105M,
  GhostNGram.check_neverHalts c1105M c1105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1105t_closed)⟩
noncomputable def c1106M : Machine 4 := unpackMachine4 1325239557
noncomputable def c1106t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c3c20ff8c0f03c4cf100c3030c0f00fd
noncomputable def c1106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1106t⟩
theorem c1106t_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106t.values = true := by
  decide +kernel
noncomputable def c1106 : VerifiedNonhalting4 := ⟨c1106M,
  GhostNGram.check_neverHalts c1106M c1106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1106t_closed)⟩
noncomputable def c1107M : Machine 4 := unpackMachine4 1331639237
noncomputable def c1107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c4cf1cf330cc0f300f1c030ff000303f000c3030cfc00cc
noncomputable def c1107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcfcff8fc20ff8c0f0f083fdcff40fdcfc4ff1c3f73c2
noncomputable def c1107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1107tl c1107tr
noncomputable def c1107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1107t⟩
theorem c1107tl_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107tl.values = true := by
  decide +kernel
theorem c1107tr_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107tr.values = true := by
  decide +kernel
theorem c1107t_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1107tl c1107tr (by decide +kernel) c1107tl_closed c1107tr_closed
noncomputable def c1107 : VerifiedNonhalting4 := ⟨c1107M,
  GhostNGram.check_neverHalts c1107M c1107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1107t_closed)⟩
noncomputable def c1108M : Machine 4 := unpackMachine4 1331639257
noncomputable def c1108tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3350f5d64f0cd4007593c935001d64f00000eaf89800000000600cd40000180935000006000002eaf898
noncomputable def c1108tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd57c5a5400055f1281000c000da564d42eaf5c833503abd7224d40eaf5c83350babd7200000003281
noncomputable def c1108tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2530873923900) c1108tll c1108tlr
noncomputable def c1108trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc01d5ed800000653020000f894c09a8900036d5449a000ea84066d5ebaa1449b57aea85a8955eb6d5
noncomputable def c1108trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x19ababd11d126aeaf42f019a3abd11d126800040f000cf5d5ed9a893d757b6019a000103d1268eaf42f
noncomputable def c1108tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1823482533814) c1108trl c1108trr
noncomputable def c1108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27514649249) c1108tl c1108tr
noncomputable def c1108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x7aea01d6af8aeaf1d5f57ac0018000), (unpackWindows 7 3 5 0xd44912680cd935066a00030000), c1108t⟩
theorem c1108tll_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108tll.values = true := by
  decide +kernel
theorem c1108tlr_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108tlr.values = true := by
  decide +kernel
theorem c1108tl_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2530873923900) c1108tll c1108tlr (by decide +kernel) c1108tll_closed c1108tlr_closed
theorem c1108trl_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108trl.values = true := by
  decide +kernel
theorem c1108trr_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108trr.values = true := by
  decide +kernel
theorem c1108tr_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1823482533814) c1108trl c1108trr (by decide +kernel) c1108trl_closed c1108trr_closed
theorem c1108t_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27514649249) c1108tl c1108tr (by decide +kernel) c1108tl_closed c1108tr_closed
noncomputable def c1108 : VerifiedNonhalting4 := ⟨c1108M,
  GhostNGram.check_neverHalts c1108M c1108S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1108t_closed)⟩
noncomputable def c1109M : Machine 4 := unpackMachine4 1331639277
noncomputable def c1109tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc000da540035e336953350f5bd7400000003281000178cca04cd40077a443350f5de9100000ef199800000000600cd400001800000bbc6660cd4006f5d0
noncomputable def c1109tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x19a3bc513c066aef144f6a2837adf79a8a2deb7de019a000103c00300778b6000cf5de2d80000065302019a37aee84066adebba100011994c09a8a00037de
noncomputable def c1109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27514649505) c1109tl c1109tr
noncomputable def c1109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xf5dc03bde335de23bc5eb7806f5bd637ac0018000), (unpackWindows 4 3 5 0x19a66a00030000), c1109t⟩
theorem c1109tl_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109tl.values = true := by
  decide +kernel
theorem c1109tr_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109tr.values = true := by
  decide +kernel
theorem c1109t_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27514649505) c1109tl c1109tr (by decide +kernel) c1109tl_closed c1109tr_closed
noncomputable def c1109 : VerifiedNonhalting4 := ⟨c1109M,
  GhostNGram.check_neverHalts c1109M c1109S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1109t_closed)⟩
noncomputable def c1110M : Machine 4 := unpackMachine4 1331639337
noncomputable def c1110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3333cccfc300ccc30f30c3c0c3000c3030ccc03f0
noncomputable def c1110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3c3fe303cf0f03f43fd33c43f13fc43c2
noncomputable def c1110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1110tl c1110tr
noncomputable def c1110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1110t⟩
theorem c1110tl_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110tl.values = true := by
  decide +kernel
theorem c1110tr_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110tr.values = true := by
  decide +kernel
theorem c1110t_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1110tl c1110tr (by decide +kernel) c1110tl_closed c1110tr_closed
noncomputable def c1110 : VerifiedNonhalting4 := ⟨c1110M,
  GhostNGram.check_neverHalts c1110M c1110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1110t_closed)⟩
noncomputable def c1111M : Machine 4 := unpackMachine4 1331639357
noncomputable def c1111tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c4f31cc330cccf303f0cfc333000c3030c3c300c
noncomputable def c1111tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf0ff8c0f3c3c3fd0f08ff133c43f103f40fe
noncomputable def c1111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1111tl c1111tr
noncomputable def c1111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1111t⟩
theorem c1111tl_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111tl.values = true := by
  decide +kernel
theorem c1111tr_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111tr.values = true := by
  decide +kernel
theorem c1111t_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1111tl c1111tr (by decide +kernel) c1111tl_closed c1111tr_closed
noncomputable def c1111 : VerifiedNonhalting4 := ⟨c1111M,
  GhostNGram.check_neverHalts c1111M c1111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1111t_closed)⟩
noncomputable def c1112M : Machine 4 := unpackMachine4 1331639437
noncomputable def c1112tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f30fcffc303c30f03f0cfc0c3000c3030f0c0ff0
noncomputable def c1112tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf13ff3ffcf3f03fccff00f1
noncomputable def c1112tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1112tll c1112tlr
noncomputable def c1112trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c2cf0b3fd3ff7ffd33f7cfdffc40fdc3f43fd
noncomputable def c1112trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fc0f333fccf3ffbffeff083fecff8c0f
noncomputable def c1112tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1112trl c1112trr
noncomputable def c1112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1112tl c1112tr
noncomputable def c1112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1112t⟩
theorem c1112tll_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112tll.values = true := by
  decide +kernel
theorem c1112tlr_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112tlr.values = true := by
  decide +kernel
theorem c1112tl_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1112tll c1112tlr (by decide +kernel) c1112tll_closed c1112tlr_closed
theorem c1112trl_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112trl.values = true := by
  decide +kernel
theorem c1112trr_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112trr.values = true := by
  decide +kernel
theorem c1112tr_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1112trl c1112trr (by decide +kernel) c1112trl_closed c1112trr_closed
theorem c1112t_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1112tl c1112tr (by decide +kernel) c1112tl_closed c1112tr_closed
noncomputable def c1112 : VerifiedNonhalting4 := ⟨c1112M,
  GhostNGram.check_neverHalts c1112M c1112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1112t_closed)⟩
noncomputable def c1113M : Machine 4 := unpackMachine4 1331639477
noncomputable def c1113tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x30003695335001bd7500000003281000198cca04cd400775ac00000000600cd4000018000003cc6660cd40079ac4
noncomputable def c1113tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x668f3144f6a16000ef79a8a80037e6019a000103c00300798b6019a000f284000006530200011994c09a858003bbe
noncomputable def c1113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 912471701) c1113tl c1113tr
noncomputable def c1113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x79cc663cc40018000), (unpackWindows 4 3 5 0x19a66a00030000), c1113t⟩
theorem c1113tl_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113tl.values = true := by
  decide +kernel
theorem c1113tr_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113tr.values = true := by
  decide +kernel
theorem c1113t_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 912471701) c1113tl c1113tr (by decide +kernel) c1113tl_closed c1113tr_closed
noncomputable def c1113 : VerifiedNonhalting4 := ⟨c1113M,
  GhostNGram.check_neverHalts c1113M c1113S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1113t_closed)⟩
noncomputable def c1114M : Machine 4 := unpackMachine4 1331639537
noncomputable def c1114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1c0f30fccff03f000c303033c0ff0
noncomputable def c1114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cc0f333c3c20fc40fd0ff43fe
noncomputable def c1114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1114tl c1114tr
noncomputable def c1114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1114t⟩
theorem c1114tl_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114tl.values = true := by
  decide +kernel
theorem c1114tr_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114tr.values = true := by
  decide +kernel
theorem c1114t_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1114tl c1114tr (by decide +kernel) c1114tl_closed c1114tr_closed
noncomputable def c1114 : VerifiedNonhalting4 := ⟨c1114M,
  GhostNGram.check_neverHalts c1114M c1114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1114t_closed)⟩
noncomputable def c1115M : Machine 4 := unpackMachine4 1331639557
noncomputable def c1115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c73fc03c703c00c30300fc30fc
noncomputable def c1115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cc0f333c3c23fc40fd0ff43fe
noncomputable def c1115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1115tl c1115tr
noncomputable def c1115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1115t⟩
theorem c1115tl_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115tl.values = true := by
  decide +kernel
theorem c1115tr_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115tr.values = true := by
  decide +kernel
theorem c1115t_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1115tl c1115tr (by decide +kernel) c1115tl_closed c1115tr_closed
noncomputable def c1115 : VerifiedNonhalting4 := ⟨c1115M,
  GhostNGram.check_neverHalts c1115M c1115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1115t_closed)⟩
noncomputable def c1116M : Machine 4 := unpackMachine4 1334839237
noncomputable def c1116tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f1cfc70f1cf300f133c40ccc33000c00c3030c0303cc
noncomputable def c1116tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf0ffb3fe303c3c2cf083fd03f70fdcff4fc2
noncomputable def c1116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1116tl c1116tr
noncomputable def c1116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1116t⟩
theorem c1116tl_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116tl.values = true := by
  decide +kernel
theorem c1116tr_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116tr.values = true := by
  decide +kernel
theorem c1116t_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1116tl c1116tr (by decide +kernel) c1116tl_closed c1116tr_closed
noncomputable def c1116 : VerifiedNonhalting4 := ⟨c1116M,
  GhostNGram.check_neverHalts c1116M c1116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1116t_closed)⟩
noncomputable def c1117M : Machine 4 := unpackMachine4 1334839277
noncomputable def c1117tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xd1e00098b500003dcea640688003da9000c000e25791c000376c0000000ca040004eb3a99e4703dcdd5391c4eb375434703dcdd5391c000018000000000600d15000018034713acdd50d1c000376c
noncomputable def c1117tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x23c8ceb3af18f22000f784068ceb3af1000d3ace354d1c0f776b9e4703dddae40030f738d534713addae4d1c00096b9e4700025ae4d1e0f778b534793ade2d791e4eb78b5e4783dde2d791c4eb76b9
noncomputable def c1117tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3925063276725) c1117tll c1117tlr
noncomputable def c1117trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x23875675bce347801ee71b91e007b9c6e479b9d67180036e759c63479b9d6718003007b9c6347959d671a387000048e000d59d671800056753028f223dcebc400000653020001b9d4c0b91e56759c6
noncomputable def c1117trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x23c8807bc5f8f2359d717e3c8ee75c5f01a3b9d713e3c88000c2701a359d713c068807bc4f8f23bbb798a3c8d6ede6201a3bbb798a3c8812de628e1c01eef38068812de6201a35bb7988068800050f
noncomputable def c1117tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2441536297934) c1117trl c1117trr
noncomputable def c1117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28067707633) c1117tl c1117tr
noncomputable def c1117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x3d8f779d6fb9d6b3a8f739d6600240018000), (unpackWindows 8 3 5 0xe47868f391c1a388f2203440030000), c1117t⟩
theorem c1117tll_closed : every (GhostNGram.checkLocal c1117M c1117S 2) c1117tll.values = true := by
  decide +kernel
theorem c1117tlr_closed : every (GhostNGram.checkLocal c1117M c1117S 2) c1117tlr.values = true := by
  decide +kernel
theorem c1117tl_closed : every (GhostNGram.checkLocal c1117M c1117S 2) c1117tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3925063276725) c1117tll c1117tlr (by decide +kernel) c1117tll_closed c1117tlr_closed
theorem c1117trl_closed : every (GhostNGram.checkLocal c1117M c1117S 2) c1117trl.values = true := by
  decide +kernel
theorem c1117trr_closed : every (GhostNGram.checkLocal c1117M c1117S 2) c1117trr.values = true := by
  decide +kernel
theorem c1117tr_closed : every (GhostNGram.checkLocal c1117M c1117S 2) c1117tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2441536297934) c1117trl c1117trr (by decide +kernel) c1117trl_closed c1117trr_closed
theorem c1117t_closed : every (GhostNGram.checkLocal c1117M c1117S 2) c1117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28067707633) c1117tl c1117tr (by decide +kernel) c1117tl_closed c1117tr_closed
noncomputable def c1117 : VerifiedNonhalting4 := ⟨c1117M,
  GhostNGram.check_neverHalts c1117M c1117S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1117t_closed)⟩
noncomputable def c1118M : Machine 4 := unpackMachine4 1334839297
noncomputable def c1118tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x30ef17cd33e83bc66a70fa0ef19a9019e000ee840000ef19997d18000ee868a78003ba10000000ca04cfa000365cc3e8000d970cf40000180000000006028c4000018053d000006000030003795
noncomputable def c1118tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1f878077a47a29e000103c0678077a477d18000103c067de33c527e1f78cf148067800040f000c01de2f8cfa0077532c3e801dd4c80000065302c3f03bc5f35f4500037dd000178ccc09f4500778be
noncomputable def c1118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 892295124941) c1118tl c1118tr
noncomputable def c1118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xee3bc40018000), (unpackWindows 11 3 5 0x187e0cfc61f433e8fc3e8a780cf7d18fa280030000), c1118t⟩
theorem c1118tl_closed : every (GhostNGram.checkLocal c1118M c1118S 2) c1118tl.values = true := by
  decide +kernel
theorem c1118tr_closed : every (GhostNGram.checkLocal c1118M c1118S 2) c1118tr.values = true := by
  decide +kernel
theorem c1118t_closed : every (GhostNGram.checkLocal c1118M c1118S 2) c1118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 892295124941) c1118tl c1118tr (by decide +kernel) c1118tl_closed c1118tr_closed
noncomputable def c1118 : VerifiedNonhalting4 := ⟨c1118M,
  GhostNGram.check_neverHalts c1118M c1118S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1118t_closed)⟩
noncomputable def c1119M : Machine 4 := unpackMachine4 1334839337
noncomputable def c1119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cccf333f0c03330cccc0f3000c303030c30f0
noncomputable def c1119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3c3fe303cf0f03f43fd33c43f13fc43c2
noncomputable def c1119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1119tl c1119tr
noncomputable def c1119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1119t⟩
theorem c1119tl_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tl.values = true := by
  decide +kernel
theorem c1119tr_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tr.values = true := by
  decide +kernel
theorem c1119t_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1119tl c1119tr (by decide +kernel) c1119tl_closed c1119tr_closed
noncomputable def c1119 : VerifiedNonhalting4 := ⟨c1119M,
  GhostNGram.check_neverHalts c1119M c1119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1119t_closed)⟩
noncomputable def c1120M : Machine 4 := unpackMachine4 1334839357
noncomputable def c1120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc40f1c3333cc30c73f0c03333000c3030c3c330c
noncomputable def c1120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3c3fe303cf0f0ff43c20fc4ff103f40fe
noncomputable def c1120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1120tl c1120tr
noncomputable def c1120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1120t⟩
theorem c1120tl_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120tl.values = true := by
  decide +kernel
theorem c1120tr_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120tr.values = true := by
  decide +kernel
theorem c1120t_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1120tl c1120tr (by decide +kernel) c1120tl_closed c1120tr_closed
noncomputable def c1120 : VerifiedNonhalting4 := ⟨c1120M,
  GhostNGram.check_neverHalts c1120M c1120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1120t_closed)⟩
noncomputable def c1121M : Machine 4 := unpackMachine4 1334839377
noncomputable def c1121tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x33e8000deb40678003ca17d1e000f28400046719990000000ca04003000379500003cc6664cfb000366433ec3cc59328fb0f3164c33ed19c5930000000018033d000006028f40000180a3ed19c59328fb0003664
noncomputable def c1121tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x678f319d1019f19c6745f47c6719d1000d19c5f34cfd0f315b1a3f43cc56c40030f317cd33f519c56c4cfd00035b1a3f4000d6c4cfa0f317ad33e919c5eb68fa46717ada3e83cc5eb68fd46715b1
noncomputable def c1121tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2815887947693) c1121tll c1121tlr
noncomputable def c1121trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7d1f38b3569f47806cd5a019f38b356a8fa00798be000c01e62f8cfa00798be019e01b3568cfa66338bea3e938ce2f800366338be000d38ce2f80000065302000138ccc08000663330233e938ce2fa8fa66338be
noncomputable def c1121trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1f478079b477d1f98ced1c0678079b477d1f38ced1df47800040f019f38ced1c067e633b477d1f98ae9a9f47ce2ba6a019f98ae9a9f47806ba6a7d1f98b3568067806ba6a019f38ae9a8067800040f
noncomputable def c1121tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27890208090) c1121trl c1121trr
noncomputable def c1121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2149512845777) c1121tl c1121tr
noncomputable def c1121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1e7319ce331e6319c40018000), (unpackWindows 6 3 5 0x28fa19f47d1e033c0030000), c1121t⟩
theorem c1121tll_closed : every (GhostNGram.checkLocal c1121M c1121S 2) c1121tll.values = true := by
  decide +kernel
theorem c1121tlr_closed : every (GhostNGram.checkLocal c1121M c1121S 2) c1121tlr.values = true := by
  decide +kernel
theorem c1121tl_closed : every (GhostNGram.checkLocal c1121M c1121S 2) c1121tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2815887947693) c1121tll c1121tlr (by decide +kernel) c1121tll_closed c1121tlr_closed
theorem c1121trl_closed : every (GhostNGram.checkLocal c1121M c1121S 2) c1121trl.values = true := by
  decide +kernel
theorem c1121trr_closed : every (GhostNGram.checkLocal c1121M c1121S 2) c1121trr.values = true := by
  decide +kernel
theorem c1121tr_closed : every (GhostNGram.checkLocal c1121M c1121S 2) c1121tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27890208090) c1121trl c1121trr (by decide +kernel) c1121trl_closed c1121trr_closed
theorem c1121t_closed : every (GhostNGram.checkLocal c1121M c1121S 2) c1121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2149512845777) c1121tl c1121tr (by decide +kernel) c1121tl_closed c1121tr_closed
noncomputable def c1121 : VerifiedNonhalting4 := ⟨c1121M,
  GhostNGram.check_neverHalts c1121M c1121S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1121t_closed)⟩
noncomputable def c1122M : Machine 4 := unpackMachine4 1334839437
noncomputable def c1122tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3cc3f0cfcf0c303c00c303030c0c3c
noncomputable def c1122tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1c3c4cf13ff3ffc03c7cf1
noncomputable def c1122tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1122tll c1122tlr
noncomputable def c1122trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0bffd0f0b3c20ff73fdc3f4cfdf3f4ffd
noncomputable def c1122trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcffff8c0f0ffb3fe3ffbc0f
noncomputable def c1122tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c1122trl c1122trr
noncomputable def c1122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1122tl c1122tr
noncomputable def c1122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1122t⟩
theorem c1122tll_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122tll.values = true := by
  decide +kernel
theorem c1122tlr_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122tlr.values = true := by
  decide +kernel
theorem c1122tl_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1122tll c1122tlr (by decide +kernel) c1122tll_closed c1122tlr_closed
theorem c1122trl_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122trl.values = true := by
  decide +kernel
theorem c1122trr_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122trr.values = true := by
  decide +kernel
theorem c1122tr_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c1122trl c1122trr (by decide +kernel) c1122trl_closed c1122trr_closed
theorem c1122t_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1122tl c1122tr (by decide +kernel) c1122tl_closed c1122tr_closed
noncomputable def c1122 : VerifiedNonhalting4 := ⟨c1122M,
  GhostNGram.check_neverHalts c1122M c1122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1122t_closed)⟩
noncomputable def c1123M : Machine 4 := unpackMachine4 1334839477
noncomputable def c1123tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf73a9900013dcea640000003281c3713dcdfb0d1c4f737ec000c000e254d1c00037ecc3703dcdfb30dc000018000000000600d150000180c370000dfb0d1c0f737ec
noncomputable def c1123tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6e1a3dcf7863868f73de1000d3dce355b868003de18e1a000f7870dc4f776bd34713dddaf70dc0f776bdc3700025af4d1c00096bd34703dddaf40030f738d5
noncomputable def c1123tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28051520937) c1123tll c1123tlr
noncomputable def c1123trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3007b9c6000db9ee71b0dc6e7b9b6c37001ee6d8d1c007b9b63471b9ee6d80006e753026e1e0001238068cf73de16e1b3dcf786386cf73de100000194c0a387800048e
noncomputable def c1123trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6e1bb9ef17e386ee7bc5f01a3b9ef13db86807bc5f8e1a01ef17db868000c278e1a000309e387ee7bbce8e1e01eef39b87ee7bbce01a2000143c068807bc4f
noncomputable def c1123tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1891799382990) c1123trl c1123trr
noncomputable def c1123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28067708385) c1123tl c1123tr
noncomputable def c1123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x373d807b9ee63dcc0018000), (unpackWindows 7 3 5 0x68e30dc00d18e1adc340030000), c1123t⟩
theorem c1123tll_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123tll.values = true := by
  decide +kernel
theorem c1123tlr_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123tlr.values = true := by
  decide +kernel
theorem c1123tl_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28051520937) c1123tll c1123tlr (by decide +kernel) c1123tll_closed c1123tlr_closed
theorem c1123trl_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123trl.values = true := by
  decide +kernel
theorem c1123trr_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123trr.values = true := by
  decide +kernel
theorem c1123tr_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1891799382990) c1123trl c1123trr (by decide +kernel) c1123trl_closed c1123trr_closed
theorem c1123t_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28067708385) c1123tl c1123tr (by decide +kernel) c1123tl_closed c1123tr_closed
noncomputable def c1123 : VerifiedNonhalting4 := ⟨c1123M,
  GhostNGram.check_neverHalts c1123M c1123S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1123t_closed)⟩
noncomputable def c1124M : Machine 4 := unpackMachine4 1334839497
noncomputable def c1124tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca04cfa0eeb6dca368bbadb70cfa2eeb6dca368000db70cfa00036dc000000006028d4000018033d000006028da0eeb6dc
noncomputable def c1124tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f468eebbd1000c3bc5f340032ef17cd6d1a3baef45f468003ba100003bc66640002ef19996d1a000ee840678003ba1
noncomputable def c1124tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 805320597) c1124tll c1124tlr
noncomputable def c1124trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc01de2f8cfa00775b6a36975dd6d8cfa5d775b600000194c080005e333026d1abbaef45f46aeebbd1019ebbaef468da00775b6
noncomputable def c1124trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x67dd77a476d1b75de8bdf46dd77a2f019e01de91db468077a2f6d1a000103df46800040f019e000103df468077a2f
noncomputable def c1124tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 903313598) c1124trl c1124trr
noncomputable def c1124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27798715345) c1124tl c1124tr
noncomputable def c1124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbaee01dd7788ef15dd63bac0018000), (unpackWindows 7 3 5 0x67d28da00cf7d1ada340030000), c1124t⟩
theorem c1124tll_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124tll.values = true := by
  decide +kernel
theorem c1124tlr_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124tlr.values = true := by
  decide +kernel
theorem c1124tl_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 805320597) c1124tll c1124tlr (by decide +kernel) c1124tll_closed c1124tlr_closed
theorem c1124trl_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124trl.values = true := by
  decide +kernel
theorem c1124trr_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124trr.values = true := by
  decide +kernel
theorem c1124tr_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 903313598) c1124trl c1124trr (by decide +kernel) c1124trl_closed c1124trr_closed
theorem c1124t_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27798715345) c1124tl c1124tr (by decide +kernel) c1124tl_closed c1124tr_closed
noncomputable def c1124 : VerifiedNonhalting4 := ⟨c1124M,
  GhostNGram.check_neverHalts c1124M c1124S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1124t_closed)⟩
noncomputable def c1125M : Machine 4 := unpackMachine4 1334839537
noncomputable def c1125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c70fccff0ff000c303033c303c
noncomputable def c1125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cc0f333c3c20fc40fd0ff43fe
noncomputable def c1125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1125tl c1125tr
noncomputable def c1125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1125t⟩
theorem c1125tl_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125tl.values = true := by
  decide +kernel
theorem c1125tr_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125tr.values = true := by
  decide +kernel
theorem c1125t_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1125tl c1125tr (by decide +kernel) c1125tl_closed c1125tr_closed
noncomputable def c1125 : VerifiedNonhalting4 := ⟨c1125M,
  GhostNGram.check_neverHalts c1125M c1125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1125t_closed)⟩
noncomputable def c1126M : Machine 4 := unpackMachine4 1334839557
noncomputable def c1126t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cc0f333c3c203f43fd0ff83f103c4cf1c3f0030c0c303ccff0ff1
noncomputable def c1126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1126t⟩
theorem c1126t_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126t.values = true := by
  decide +kernel
noncomputable def c1126 : VerifiedNonhalting4 := ⟨c1126M,
  GhostNGram.check_neverHalts c1126M c1126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1126t_closed)⟩
noncomputable def c1127M : Machine 4 := unpackMachine4 1334839577
noncomputable def c1127tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1f858003ba100003bc66657858003ba1000c000de54cfa00036dc0000000ca04000467199933e83bc5b30cfa46716ccc2e83bc5b30cf40000180000000006030b40000180c2e919c5b330ba00036dc
noncomputable def c1127tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x653027e163bc67840678ef19e1019f19c6785785c6719e17e1719c67857858ef19e1000d19c5f370bc0ef15b533f03bc56d70bc46715b5c2f0000d6d4cfc00035b533f119c56d40030ef17cd
noncomputable def c1127tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27783084961) c1127tll c1127tlr
noncomputable def c1127trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1f85ce2dc52019e01b7149785ce2dc525e1601b71480035e338be000c01de2f9f85806dc5233f001de2b8cfc5e338aec2f001de2b8cfc4e338ae000178ccc0b0bc4e338aec2f178ce2b80034e338be
noncomputable def c1127trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x678077a475e1601de91df858077a477e1778ce91c067ce33a475e1778ce91c067de33a475e1738ce91df85800040f019e000103c067de2dc525e1778b7149f85de2dc525e16000103df85ce33a47
noncomputable def c1127tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27865046098) c1127trl c1127trr
noncomputable def c1127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81998594) c1127tl c1127tr
noncomputable def c1127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1def19ce331de319c40018000), (unpackWindows 7 3 5 0x67e30bc00cf7e16bc2c0030000), c1127t⟩
theorem c1127tll_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127tll.values = true := by
  decide +kernel
theorem c1127tlr_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127tlr.values = true := by
  decide +kernel
theorem c1127tl_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27783084961) c1127tll c1127tlr (by decide +kernel) c1127tll_closed c1127tlr_closed
theorem c1127trl_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127trl.values = true := by
  decide +kernel
theorem c1127trr_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127trr.values = true := by
  decide +kernel
theorem c1127tr_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27865046098) c1127trl c1127trr (by decide +kernel) c1127trl_closed c1127trr_closed
theorem c1127t_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81998594) c1127tl c1127tr (by decide +kernel) c1127tl_closed c1127tr_closed
noncomputable def c1127 : VerifiedNonhalting4 := ⟨c1127M,
  GhostNGram.check_neverHalts c1127M c1127S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1127t_closed)⟩
noncomputable def c1128M : Machine 4 := unpackMachine4 1338039237
noncomputable def c1128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f133c43cccf300f1c0300cc00c303000330cc
noncomputable def c1128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3c3fecff8c0f0f0b3c2c3f43fdcff4fc2
noncomputable def c1128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1128tl c1128tr
noncomputable def c1128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1128t⟩
theorem c1128tl_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128tl.values = true := by
  decide +kernel
theorem c1128tr_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128tr.values = true := by
  decide +kernel
theorem c1128t_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1128tl c1128tr (by decide +kernel) c1128tl_closed c1128tr_closed
noncomputable def c1128 : VerifiedNonhalting4 := ⟨c1128M,
  GhostNGram.check_neverHalts c1128M c1128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1128t_closed)⟩
noncomputable def c1129M : Machine 4 := unpackMachine4 1338039337
noncomputable def c1129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cccf333f0c03330cccc0f3000c303030c30f0
noncomputable def c1129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cc0f3c3cccf0ff43c233c4ff103f43fe
noncomputable def c1129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1129tl c1129tr
noncomputable def c1129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1129t⟩
theorem c1129tl_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129tl.values = true := by
  decide +kernel
theorem c1129tr_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129tr.values = true := by
  decide +kernel
theorem c1129t_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1129tl c1129tr (by decide +kernel) c1129tl_closed c1129tr_closed
noncomputable def c1129 : VerifiedNonhalting4 := ⟨c1129M,
  GhostNGram.check_neverHalts c1129M c1129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1129t_closed)⟩
noncomputable def c1130M : Machine 4 := unpackMachine4 1338039357
noncomputable def c1130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc313cc730cc3333ccc3c33f000c3030ccc300c
noncomputable def c1130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3c3fe303cf0f0ff43c233c4ff103f40fe
noncomputable def c1130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1130tl c1130tr
noncomputable def c1130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1130t⟩
theorem c1130tl_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130tl.values = true := by
  decide +kernel
theorem c1130tr_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130tr.values = true := by
  decide +kernel
theorem c1130t_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1130tl c1130tr (by decide +kernel) c1130tl_closed c1130tr_closed
noncomputable def c1130 : VerifiedNonhalting4 := ⟨c1130M,
  GhostNGram.check_neverHalts c1130M c1130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1130t_closed)⟩
noncomputable def c1131M : Machine 4 := unpackMachine4 1338039437
noncomputable def c1131tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f0c3cf0f3c3000c303030c303c
noncomputable def c1131tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c70f133c7ffcf3f33fc3ff00f1
noncomputable def c1131tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1131tll c1131tlr
noncomputable def c1131trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f083c2cf083fdc3f4cfdf3f73fd
noncomputable def c1131trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3fc0f333fffe0ffb3fe3ff8c0f
noncomputable def c1131tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c1131trl c1131trr
noncomputable def c1131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1131tl c1131tr
noncomputable def c1131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1131t⟩
theorem c1131tll_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131tll.values = true := by
  decide +kernel
theorem c1131tlr_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131tlr.values = true := by
  decide +kernel
theorem c1131tl_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1131tll c1131tlr (by decide +kernel) c1131tll_closed c1131tlr_closed
theorem c1131trl_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131trl.values = true := by
  decide +kernel
theorem c1131trr_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131trr.values = true := by
  decide +kernel
theorem c1131tr_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c1131trl c1131trr (by decide +kernel) c1131trl_closed c1131trr_closed
theorem c1131t_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1131tl c1131tr (by decide +kernel) c1131tl_closed c1131tr_closed
noncomputable def c1131 : VerifiedNonhalting4 := ⟨c1131M,
  GhostNGram.check_neverHalts c1131M c1131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1131t_closed)⟩
noncomputable def c1132M : Machine 4 := unpackMachine4 1338039457
noncomputable def c1132tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ff403c2003f4c0fd00ff400f10c3c4c03c000c0c030cc0c730f1
noncomputable def c1132tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cfcc33cc3fe0c03f300fcff08c0feccf080fc20ff0803fe
noncomputable def c1132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13250) c1132tl c1132tr
noncomputable def c1132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1132t⟩
theorem c1132tl_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132tl.values = true := by
  decide +kernel
theorem c1132tr_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132tr.values = true := by
  decide +kernel
theorem c1132t_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13250) c1132tl c1132tr (by decide +kernel) c1132tl_closed c1132tr_closed
noncomputable def c1132 : VerifiedNonhalting4 := ⟨c1132M,
  GhostNGram.check_neverHalts c1132M c1132S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1132t_closed)⟩
noncomputable def c1133M : Machine 4 := unpackMachine4 1338039537
noncomputable def c1133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cc0f333c3c203f43fd0ff80f1c3f33fc3fc0030c0c0cf0c0f0cf1
noncomputable def c1133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1133t⟩
theorem c1133t_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133t.values = true := by
  decide +kernel
noncomputable def c1133 : VerifiedNonhalting4 := ⟨c1133M,
  GhostNGram.check_neverHalts c1133M c1133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1133t_closed)⟩
noncomputable def c1134M : Machine 4 := unpackMachine4 1338039557
noncomputable def c1134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf303cccf0f080fd0ff43fe33c73fc03c703c00c3030c3f0ff1
noncomputable def c1134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1134t⟩
theorem c1134t_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134t.values = true := by
  decide +kernel
noncomputable def c1134 : VerifiedNonhalting4 := ⟨c1134M,
  GhostNGram.check_neverHalts c1134M c1134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1134t_closed)⟩
noncomputable def c1135M : Machine 4 := unpackMachine4 1533239217
noncomputable def c1135t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f00f0803fe03f0c30f1000c0c030003c400fd
noncomputable def c1135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1135t⟩
theorem c1135t_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135t.values = true := by
  decide +kernel
noncomputable def c1135 : VerifiedNonhalting4 := ⟨c1135M,
  GhostNGram.check_neverHalts c1135M c1135S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1135t_closed)⟩
noncomputable def c1136M : Machine 4 := unpackMachine4 1725239217
noncomputable def c1136tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c400f10c3c4c3f0000c0c03003cc0cff0
noncomputable def c1136tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3c0fc30c03c03fe003f40cfd00f080ffe
noncomputable def c1136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c1136tl c1136tr
noncomputable def c1136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1136t⟩
theorem c1136tl_closed : every (GhostNGram.checkLocal c1136M c1136S 2) c1136tl.values = true := by
  decide +kernel
theorem c1136tr_closed : every (GhostNGram.checkLocal c1136M c1136S 2) c1136tr.values = true := by
  decide +kernel
theorem c1136t_closed : every (GhostNGram.checkLocal c1136M c1136S 2) c1136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c1136tl c1136tr (by decide +kernel) c1136tl_closed c1136tr_closed
noncomputable def c1136 : VerifiedNonhalting4 := ⟨c1136M,
  GhostNGram.check_neverHalts c1136M c1136S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1136t_closed)⟩
noncomputable def c1137M : Machine 4 := unpackMachine4 1789239217
noncomputable def c1137t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff0c300f0cf0c03c200ff80fc3003f430f103cf40f31000c0c030003c40cc2
noncomputable def c1137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 2 3 2 0xc0), c1137t⟩
theorem c1137t_closed : every (GhostNGram.checkLocal c1137M c1137S 2) c1137t.values = true := by
  decide +kernel
noncomputable def c1137 : VerifiedNonhalting4 := ⟨c1137M,
  GhostNGram.check_neverHalts c1137M c1137S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1137t_closed)⟩
noncomputable def c1138M : Machine 4 := unpackMachine4 1917239217
noncomputable def c1138tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff1003f400f10c3c43cf133cc0c3f0000c0c030330c0cff0
noncomputable def c1138tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c0fc30c03c3c0f0000c0c0300f0803fe03ff80f03
noncomputable def c1138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c1138tl c1138tr
noncomputable def c1138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1138t⟩
theorem c1138tl_closed : every (GhostNGram.checkLocal c1138M c1138S 2) c1138tl.values = true := by
  decide +kernel
theorem c1138tr_closed : every (GhostNGram.checkLocal c1138M c1138S 2) c1138tr.values = true := by
  decide +kernel
theorem c1138t_closed : every (GhostNGram.checkLocal c1138M c1138S 2) c1138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c1138tl c1138tr (by decide +kernel) c1138tl_closed c1138tr_closed
noncomputable def c1138 : VerifiedNonhalting4 := ⟨c1138M,
  GhostNGram.check_neverHalts c1138M c1138S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1138t_closed)⟩
noncomputable def c1139M : Machine 4 := unpackMachine4 2557239217
noncomputable def c1139t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f00f0803fe03fcc30f1000c0c030003c400fd
noncomputable def c1139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1139t⟩
theorem c1139t_closed : every (GhostNGram.checkLocal c1139M c1139S 2) c1139t.values = true := by
  decide +kernel
noncomputable def c1139 : VerifiedNonhalting4 := ⟨c1139M,
  GhostNGram.check_neverHalts c1139M c1139S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1139t_closed)⟩
noncomputable def c1140M : Machine 4 := unpackMachine4 2630839217
noncomputable def c1140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4cf1c0f40f100c3030c0c70f1
noncomputable def c1140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f3ce300cfc233083c2cf083ce
noncomputable def c1140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1140tl c1140tr
noncomputable def c1140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1140t⟩
theorem c1140tl_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tl.values = true := by
  decide +kernel
theorem c1140tr_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tr.values = true := by
  decide +kernel
theorem c1140t_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1140tl c1140tr (by decide +kernel) c1140tl_closed c1140tr_closed
noncomputable def c1140 : VerifiedNonhalting4 := ⟨c1140M,
  GhostNGram.check_neverHalts c1140M c1140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1140t_closed)⟩
noncomputable def c1141M : Machine 4 := unpackMachine4 2634039217
noncomputable def c1141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f400200f703d03f40f1c3c403100c3030c0c4cf1
noncomputable def c1141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03303c0ce0f3b3cecf08fc2c308cc20f0800e
noncomputable def c1141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1141tl c1141tr
noncomputable def c1141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1141t⟩
theorem c1141tl_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tl.values = true := by
  decide +kernel
theorem c1141tr_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tr.values = true := by
  decide +kernel
theorem c1141t_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1141tl c1141tr (by decide +kernel) c1141tl_closed c1141tr_closed
noncomputable def c1141 : VerifiedNonhalting4 := ⟨c1141M,
  GhostNGram.check_neverHalts c1141M c1141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1141t_closed)⟩
noncomputable def c1142M : Machine 4 := unpackMachine4 2637239217
noncomputable def c1142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd33c403dc0f40f100c3030c0c70f1
noncomputable def c1142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfcf38c03303cfc233083c2cf083ce
noncomputable def c1142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1142tl c1142tr
noncomputable def c1142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1142t⟩
theorem c1142tl_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142tl.values = true := by
  decide +kernel
theorem c1142tr_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142tr.values = true := by
  decide +kernel
theorem c1142t_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1142tl c1142tr (by decide +kernel) c1142tl_closed c1142tr_closed
noncomputable def c1142 : VerifiedNonhalting4 := ⟨c1142M,
  GhostNGram.check_neverHalts c1142M c1142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1142t_closed)⟩
noncomputable def c1143M : Machine 4 := unpackMachine4 2643639217
noncomputable def c1143tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xcf600002810000000ca040698f74bf87fa63dd2fe27e98f74bf87f9e3dd3b027e78f74ec0000000006020b40000180f3d000006000678f74bf8
noncomputable def c1143tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x36e979cd33fdba5e734cff6e9d9bd34fdba766f7d3f6e9d9bd7f9e000f6867e78003da133fc0001e5400300037957c16000f6840036e979bd
noncomputable def c1143tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4189740598669) c1143tll c1143tlr
noncomputable def c1143trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1fe98f79f329fa63de7ccbcf8007ba2e019e0017cc80698f79f3234fc01edf97d3f007b7e5f4fdba5e734d36007bcd1f4d801ef3440000065302
noncomputable def c1143trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1fe98f746779fa63dd19ddfe98f7465f9fa63dd197e7e7800386f7f9e000100c067800060f34fc01ee8fbd3f007ba3e7c16000100c0698f7465f
noncomputable def c1143tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 893085268542) c1143trl c1143trr
noncomputable def c1143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 910380595661) c1143tl c1143tr
noncomputable def c1143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xf63dd00018000), (unpackWindows 13 3 5 0x7a7e34fc67fa7e9bfd301a7e7c27e7bfcf019ef82c0030000), c1143t⟩
theorem c1143tll_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143tll.values = true := by
  decide +kernel
theorem c1143tlr_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143tlr.values = true := by
  decide +kernel
theorem c1143tl_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4189740598669) c1143tll c1143tlr (by decide +kernel) c1143tll_closed c1143tlr_closed
theorem c1143trl_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143trl.values = true := by
  decide +kernel
theorem c1143trr_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143trr.values = true := by
  decide +kernel
theorem c1143tr_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 893085268542) c1143trl c1143trr (by decide +kernel) c1143trl_closed c1143trr_closed
theorem c1143t_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 910380595661) c1143tl c1143tr (by decide +kernel) c1143tl_closed c1143tr_closed
noncomputable def c1143 : VerifiedNonhalting4 := ⟨c1143M,
  GhostNGram.check_neverHalts c1143M c1143S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1143t_closed)⟩
noncomputable def c1144M : Machine 4 := unpackMachine4 2650039217
noncomputable def c1144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fdcff40fdcfc703dc3f70f133c703100c303003c43f1
noncomputable def c1144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcfcf38c03303f3c23f08cc2cc08f020f083ce
noncomputable def c1144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1144tl c1144tr
noncomputable def c1144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1144t⟩
theorem c1144tl_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144tl.values = true := by
  decide +kernel
theorem c1144tr_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144tr.values = true := by
  decide +kernel
theorem c1144t_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1144tl c1144tr (by decide +kernel) c1144tl_closed c1144tr_closed
noncomputable def c1144 : VerifiedNonhalting4 := ⟨c1144M,
  GhostNGram.check_neverHalts c1144M c1144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1144t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part186
