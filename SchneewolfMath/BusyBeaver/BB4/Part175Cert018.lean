import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c1056M : Machine 4 := unpackMachine4 741821397
noncomputable def c1056tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x310cc7ff003303cc33c3cf000c3c30fcc0ff0
noncomputable def c1056tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3e0ccccf23fc8c3e3f34c320c34ccd0f34f32
noncomputable def c1056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1056tl c1056tr
noncomputable def c1056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1056t⟩
theorem c1056tl_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056tl.values = true := by
  decide +kernel
theorem c1056tr_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056tr.values = true := by
  decide +kernel
theorem c1056t_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1056tl c1056tr (by decide +kernel) c1056tl_closed c1056tr_closed
noncomputable def c1056 : VerifiedNonhalting4 := ⟨c1056M,
  GhostNGram.check_neverHalts c1056M c1056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1056t_closed)⟩
noncomputable def c1057M : Machine 4 := unpackMachine4 805821397
noncomputable def c1057tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c3f3303fcc3ff303f0c3fc30000c0f030fc0c0f330
noncomputable def c1057tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf1030c400f10c3c40cccfcfc3fff0003300031
noncomputable def c1057tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261360) c1057tll c1057tlr
noncomputable def c1057trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c8fccd3cf34ffcd0c334f0cd00c34330d0fc343ccd
noncomputable def c1057trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3333f0f8f33e3fcf8f03e0ccc83f320c0f83c3e
noncomputable def c1057tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c1057trl c1057trr
noncomputable def c1057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3085) c1057tl c1057tr
noncomputable def c1057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1057t⟩
theorem c1057tll_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057tll.values = true := by
  decide +kernel
theorem c1057tlr_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057tlr.values = true := by
  decide +kernel
theorem c1057tl_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261360) c1057tll c1057tlr (by decide +kernel) c1057tll_closed c1057tlr_closed
theorem c1057trl_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057trl.values = true := by
  decide +kernel
theorem c1057trr_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057trr.values = true := by
  decide +kernel
theorem c1057tr_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c1057trl c1057trr (by decide +kernel) c1057trl_closed c1057trr_closed
theorem c1057t_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3085) c1057tl c1057tr (by decide +kernel) c1057tl_closed c1057tr_closed
noncomputable def c1057 : VerifiedNonhalting4 := ⟨c1057M,
  GhostNGram.check_neverHalts c1057M c1057S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1057t_closed)⟩
noncomputable def c1058M : Machine 4 := unpackMachine4 869821397
noncomputable def c1058tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf103303cc00c7cf000c3c30fcc3ff0
noncomputable def c1058tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3333fc8c3e3cf8f323334fcd30c8cf2
noncomputable def c1058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1058tl c1058tr
noncomputable def c1058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1058t⟩
theorem c1058tl_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058tl.values = true := by
  decide +kernel
theorem c1058tr_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058tr.values = true := by
  decide +kernel
theorem c1058t_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1058tl c1058tr (by decide +kernel) c1058tl_closed c1058tr_closed
noncomputable def c1058 : VerifiedNonhalting4 := ⟨c1058M,
  GhostNGram.check_neverHalts c1058M c1058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1058t_closed)⟩
noncomputable def c1059M : Machine 4 := unpackMachine4 1125821397
noncomputable def c1059t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccc3e3cf8c323334fcd3cc80f10330031f3c0030f0c3f30ffc030d
noncomputable def c1059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1059t⟩
theorem c1059t_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059t.values = true := by
  decide +kernel
noncomputable def c1059 : VerifiedNonhalting4 := ⟨c1059M,
  GhostNGram.check_neverHalts c1059M c1059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1059t_closed)⟩
noncomputable def c1060M : Machine 4 := unpackMachine4 1253821397
noncomputable def c1060tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d033003103c7cf000c3c30fcc3ff0
noncomputable def c1060tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33303ccc3e3f34c323cc8f3e
noncomputable def c1060t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1060tl c1060tr
noncomputable def c1060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1060t⟩
theorem c1060tl_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060tl.values = true := by
  decide +kernel
theorem c1060tr_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060tr.values = true := by
  decide +kernel
theorem c1060t_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1060tl c1060tr (by decide +kernel) c1060tl_closed c1060tr_closed
noncomputable def c1060 : VerifiedNonhalting4 := ⟨c1060M,
  GhostNGram.check_neverHalts c1060M c1060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1060t_closed)⟩
noncomputable def c1061M : Machine 4 := unpackMachine4 2597821497
noncomputable def c1061tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c4c0f13f0c43c31cf0c7fc31ff3f33cfc3f3f00cfc000c0f0300f3f00c31
noncomputable def c1061tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf30ffcc3f303efccc8303e0cc3f30cd0cccbc30d00c34c30d0c334f332
noncomputable def c1061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246001) c1061tl c1061tr
noncomputable def c1061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1061t⟩
theorem c1061tl_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061tl.values = true := by
  decide +kernel
theorem c1061tr_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061tr.values = true := by
  decide +kernel
theorem c1061t_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246001) c1061tl c1061tr (by decide +kernel) c1061tl_closed c1061tr_closed
noncomputable def c1061 : VerifiedNonhalting4 := ⟨c1061M,
  GhostNGram.check_neverHalts c1061M c1061S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1061t_closed)⟩
noncomputable def c1062M : Machine 4 := unpackMachine4 14117821497
noncomputable def c1062tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c40fc00c7cf000c3c30fcc3ff0
noncomputable def c1062tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcf3e30fcf323334fcd30c8c3e
noncomputable def c1062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1062tl c1062tr
noncomputable def c1062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1062t⟩
theorem c1062tl_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062tl.values = true := by
  decide +kernel
theorem c1062tr_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062tr.values = true := by
  decide +kernel
theorem c1062t_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1062tl c1062tr (by decide +kernel) c1062tl_closed c1062tr_closed
noncomputable def c1062 : VerifiedNonhalting4 := ⟨c1062M,
  GhostNGram.check_neverHalts c1062M c1062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1062t_closed)⟩
noncomputable def c1063M : Machine 4 := unpackMachine4 15397821497
noncomputable def c1063tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x26b9b2d15bc0000000ca066b9a2d15bc9ae63a456f00b9a2d15bc02e6cb456f000022d15940000cb456526f3800018000000000600053800018000003a456500b98e915bc
noncomputable def c1063tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb9807463d9ae601d18f40b9d19642d9ae764590b4000519642d9ae746590b57378003a1d000164590b400000746150000cb20a040000e8c281000a000e8740b9d91642d
noncomputable def c1063tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 36471425) c1063tll c1063tlr
noncomputable def c1063trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb98e8c7d99ae63a31f640b9b2c87d902e68b21f666b9a2c87d99ae6cb21f657358e8cb4d02e6000df45735b2c8b4d5cd68b22d34005b2c8b4d00163a32d366b980037d1
noncomputable def c1063trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5d1969c75cd7465a71c005d9169c7001601d271d73580749c75cd7645a71d737d1968a2000a01d22c9737d9168a25cde0000e38002d9168a2000b465a28973780748b2
noncomputable def c1063tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089550) c1063trl c1063trr
noncomputable def c1063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1512868685) c1063tl c1063tr
noncomputable def c1063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xa32d645803a0e8c65908b200018000), (unpackWindows 7 3 5 0x135cc0b9ae6f5cd6002c0028000), c1063t⟩
theorem c1063tll_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063tll.values = true := by
  decide +kernel
theorem c1063tlr_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063tlr.values = true := by
  decide +kernel
theorem c1063tl_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 36471425) c1063tll c1063tlr (by decide +kernel) c1063tll_closed c1063tlr_closed
theorem c1063trl_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063trl.values = true := by
  decide +kernel
theorem c1063trr_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063trr.values = true := by
  decide +kernel
theorem c1063tr_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089550) c1063trl c1063trr (by decide +kernel) c1063trl_closed c1063trr_closed
theorem c1063t_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1512868685) c1063tl c1063tr (by decide +kernel) c1063tl_closed c1063tr_closed
noncomputable def c1063 : VerifiedNonhalting4 := ⟨c1063M,
  GhostNGram.check_neverHalts c1063M c1063S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1063t_closed)⟩
noncomputable def c1064M : Machine 4 := unpackMachine4 16677821497
noncomputable def c1064tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2ea843eb1175aa10fac45d6a01beb12b5a806fac40016843eb10000590f5940000393d652b1380001800000000060005380001800000843d650005806fac4
noncomputable def c1064tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x175acacfac4ad6b2b3eb12b5a8e4fac400172b3eb100bacacfac4ad6b643eb100ba8e4fac40017643eb100bad90fac45d6b643eb1175a8e4fac4
noncomputable def c1064tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2979265575620) c1064tlll c1064tllr
noncomputable def c1064tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4ac842d02ea01cad16b58800391d000084210b4000590842d000001c9854002800391d00008420a04000590828100003930a05758800391d
noncomputable def c1064tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5cac845502eb2b211540bad9084555d6b6421156b5ad9084555d6a8421156b5aa108455ad6a01cad14005a10845502ea8421154005d908455
noncomputable def c1064tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1604841843525) c1064tlrl c1064tlrr
noncomputable def c1064tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1064tll c1064tlr
noncomputable def c1064trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5d628421e8ab58a1087a2ad620000e38002a1087a202e28421e8ab5a8e56455000a0000e380ba8e56455ad6b2b211540058e564555d6a3959155758800038e
noncomputable def c1064trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b588e567a2000a01c9ecab58cac87a202e23959e897588e567a2000b2b21e880b8cac87a202e36421e89758d9087a2ad636421e89758cac87a2
noncomputable def c1064trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 764446626) c1064trll c1064trlr
noncomputable def c1064trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5d9088bf02eb64222fc0baa1088bf5d6a84222feb5aa1088bf02ea000e2feb5a80038bfad62000df2975880727daad6201c9f68005a1088bf
noncomputable def c1064trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x175a8e568bfad6a395a2fd75a80728bfad6a01ca2fc0ba8e568bf5d6b2b222feb5acac88bfad6b64222fc005cac88bf02eb2b222fc00580728bf
noncomputable def c1064trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1604934731967) c1064trrl c1064trrr
noncomputable def c1064tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 49526355914) c1064trl c1064trr
noncomputable def c1064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1604919788629) c1064tl c1064tr
noncomputable def c1064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x39580394ac8b21084200018000), (unpackWindows 8 3 5 0xad6abad40bad6b15d62002c0028000), c1064t⟩
theorem c1064tlll_closed : every (GhostNGram.checkLocal c1064M c1064S 2) c1064tlll.values = true := by
  decide +kernel
theorem c1064tllr_closed : every (GhostNGram.checkLocal c1064M c1064S 2) c1064tllr.values = true := by
  decide +kernel
theorem c1064tll_closed : every (GhostNGram.checkLocal c1064M c1064S 2) c1064tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2979265575620) c1064tlll c1064tllr (by decide +kernel) c1064tlll_closed c1064tllr_closed
theorem c1064tlrl_closed : every (GhostNGram.checkLocal c1064M c1064S 2) c1064tlrl.values = true := by
  decide +kernel
theorem c1064tlrr_closed : every (GhostNGram.checkLocal c1064M c1064S 2) c1064tlrr.values = true := by
  decide +kernel
theorem c1064tlr_closed : every (GhostNGram.checkLocal c1064M c1064S 2) c1064tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1604841843525) c1064tlrl c1064tlrr (by decide +kernel) c1064tlrl_closed c1064tlrr_closed
theorem c1064tl_closed : every (GhostNGram.checkLocal c1064M c1064S 2) c1064tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1064tll c1064tlr (by decide +kernel) c1064tll_closed c1064tlr_closed
theorem c1064trll_closed : every (GhostNGram.checkLocal c1064M c1064S 2) c1064trll.values = true := by
  decide +kernel
theorem c1064trlr_closed : every (GhostNGram.checkLocal c1064M c1064S 2) c1064trlr.values = true := by
  decide +kernel
theorem c1064trl_closed : every (GhostNGram.checkLocal c1064M c1064S 2) c1064trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 764446626) c1064trll c1064trlr (by decide +kernel) c1064trll_closed c1064trlr_closed
theorem c1064trrl_closed : every (GhostNGram.checkLocal c1064M c1064S 2) c1064trrl.values = true := by
  decide +kernel
theorem c1064trrr_closed : every (GhostNGram.checkLocal c1064M c1064S 2) c1064trrr.values = true := by
  decide +kernel
theorem c1064trr_closed : every (GhostNGram.checkLocal c1064M c1064S 2) c1064trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1604934731967) c1064trrl c1064trrr (by decide +kernel) c1064trrl_closed c1064trrr_closed
theorem c1064tr_closed : every (GhostNGram.checkLocal c1064M c1064S 2) c1064tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 49526355914) c1064trl c1064trr (by decide +kernel) c1064trl_closed c1064trr_closed
theorem c1064t_closed : every (GhostNGram.checkLocal c1064M c1064S 2) c1064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1604919788629) c1064tl c1064tr (by decide +kernel) c1064tl_closed c1064tr_closed
noncomputable def c1064 : VerifiedNonhalting4 := ⟨c1064M,
  GhostNGram.check_neverHalts c1064M c1064S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1064t_closed)⟩
noncomputable def c1065M : Machine 4 := unpackMachine4 101821597
noncomputable def c1065tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc40fc0ff3cf000c3c30fcc3ff0
noncomputable def c1065tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc3e3cf8c320c34ccd3f34f32
noncomputable def c1065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1065tl c1065tr
noncomputable def c1065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1065t⟩
theorem c1065tl_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tl.values = true := by
  decide +kernel
theorem c1065tr_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tr.values = true := by
  decide +kernel
theorem c1065t_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1065tl c1065tr (by decide +kernel) c1065tl_closed c1065tr_closed
noncomputable def c1065 : VerifiedNonhalting4 := ⟨c1065M,
  GhostNGram.check_neverHalts c1065M c1065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1065t_closed)⟩
noncomputable def c1066M : Machine 4 := unpackMachine4 165821597
noncomputable def c1066tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10c343fc00c4331f3c3ff000c3c30fcc00fc
noncomputable def c1066tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cff230f8f3e30c8f3233343cd3f34cf2
noncomputable def c1066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1066tl c1066tr
noncomputable def c1066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1066t⟩
theorem c1066tl_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066tl.values = true := by
  decide +kernel
theorem c1066tr_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066tr.values = true := by
  decide +kernel
theorem c1066t_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1066tl c1066tr (by decide +kernel) c1066tl_closed c1066tr_closed
noncomputable def c1066 : VerifiedNonhalting4 := ⟨c1066M,
  GhostNGram.check_neverHalts c1066M c1066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1066t_closed)⟩
noncomputable def c1067M : Machine 4 := unpackMachine4 421821597
noncomputable def c1067tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc7ff003f3f3000c3c300cc3cf0
noncomputable def c1067tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc3e3cf8c320c34ccd3f34f32
noncomputable def c1067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1067tl c1067tr
noncomputable def c1067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1067t⟩
theorem c1067tl_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067tl.values = true := by
  decide +kernel
theorem c1067tr_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067tr.values = true := by
  decide +kernel
theorem c1067t_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1067tl c1067tr (by decide +kernel) c1067tl_closed c1067tr_closed
noncomputable def c1067 : VerifiedNonhalting4 := ⟨c1067M,
  GhostNGram.check_neverHalts c1067M c1067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1067t_closed)⟩
noncomputable def c1068M : Machine 4 := unpackMachine4 485821597
noncomputable def c1068tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c43fc00c4331f3c3ff000c3c30fcc00fc
noncomputable def c1068tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33fc8c3e3cf8f323334fcd30c8cf2
noncomputable def c1068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1068tl c1068tr
noncomputable def c1068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1068t⟩
theorem c1068tl_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068tl.values = true := by
  decide +kernel
theorem c1068tr_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068tr.values = true := by
  decide +kernel
theorem c1068t_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1068tl c1068tr (by decide +kernel) c1068tl_closed c1068tr_closed
noncomputable def c1068 : VerifiedNonhalting4 := ⟨c1068M,
  GhostNGram.check_neverHalts c1068M c1068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1068t_closed)⟩
noncomputable def c1069M : Machine 4 := unpackMachine4 613821597
noncomputable def c1069tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d03f003103c7cf000c3c30fcc3ff0
noncomputable def c1069tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0030c0cc3e3f34c323cc8f3e
noncomputable def c1069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1069tl c1069tr
noncomputable def c1069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1069t⟩
theorem c1069tl_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069tl.values = true := by
  decide +kernel
theorem c1069tr_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069tr.values = true := by
  decide +kernel
theorem c1069t_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1069tl c1069tr (by decide +kernel) c1069tl_closed c1069tr_closed
noncomputable def c1069 : VerifiedNonhalting4 := ⟨c1069M,
  GhostNGram.check_neverHalts c1069M c1069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1069t_closed)⟩
noncomputable def c1070M : Machine 4 := unpackMachine4 805821597
noncomputable def c1070t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccc3e3cf8c323334fcd3cc80f103f0031f3c0030f0c3f30ffc030d
noncomputable def c1070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1070t⟩
theorem c1070t_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070t.values = true := by
  decide +kernel
noncomputable def c1070 : VerifiedNonhalting4 := ⟨c1070M,
  GhostNGram.check_neverHalts c1070M c1070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1070t_closed)⟩
noncomputable def c1071M : Machine 4 := unpackMachine4 1253821597
noncomputable def c1071t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccc3e3cf8c323334fcd3cc80f103f0031f3c0030f0c3f30ffc030d
noncomputable def c1071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1071t⟩
theorem c1071t_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071t.values = true := by
  decide +kernel
noncomputable def c1071 : VerifiedNonhalting4 := ⟨c1071M,
  GhostNGram.check_neverHalts c1071M c1071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1071t_closed)⟩
noncomputable def c1072M : Machine 4 := unpackMachine4 102141297
noncomputable def c1072tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c313cc33f30c030c4330c000c0f030c0033330c
noncomputable def c1072tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3030d003c700f100c34fc31f30c43c31cf0c7fc31
noncomputable def c1072tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c1072tll c1072tlr
noncomputable def c1072trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfe3cccbf3320c0f83332f0c3430cdcc3373332
noncomputable def c1072trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0c3ff3f800033030f3cfe333fbccfe0f3f8fcfe
noncomputable def c1072tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199934) c1072trl c1072trr
noncomputable def c1072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c1072tl c1072tr
noncomputable def c1072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1072t⟩
theorem c1072tll_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072tll.values = true := by
  decide +kernel
theorem c1072tlr_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072tlr.values = true := by
  decide +kernel
theorem c1072tl_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c1072tll c1072tlr (by decide +kernel) c1072tll_closed c1072tlr_closed
theorem c1072trl_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072trl.values = true := by
  decide +kernel
theorem c1072trr_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072trr.values = true := by
  decide +kernel
theorem c1072tr_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199934) c1072trl c1072trr (by decide +kernel) c1072trl_closed c1072trr_closed
theorem c1072t_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c1072tl c1072tr (by decide +kernel) c1072tl_closed c1072tr_closed
noncomputable def c1072 : VerifiedNonhalting4 := ⟨c1072M,
  GhostNGram.check_neverHalts c1072M c1072S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1072t_closed)⟩
noncomputable def c1073M : Machine 4 := unpackMachine4 166141297
noncomputable def c1073tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00c40c31fcc330031300c4330cccc30300c000c0f030cc030f30c
noncomputable def c1073tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c34c30dc03c7000d00c34fc31ff0c43c31330c7cc31cf0c400f1
noncomputable def c1073tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199729) c1073tll c1073tlr
noncomputable def c1073trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03f8c0fefccc8303e003f83332cccc830320c33730cdcc0c8f332
noncomputable def c1073trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0c3f030cfcfeff3f8c003f33f83cfe033fb0cfe333fb3cfe
noncomputable def c1073tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246014) c1073trl c1073trr
noncomputable def c1073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246541) c1073tl c1073tr
noncomputable def c1073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1073t⟩
theorem c1073tll_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073tll.values = true := by
  decide +kernel
theorem c1073tlr_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073tlr.values = true := by
  decide +kernel
theorem c1073tl_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199729) c1073tll c1073tlr (by decide +kernel) c1073tll_closed c1073tlr_closed
theorem c1073trl_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073trl.values = true := by
  decide +kernel
theorem c1073trr_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073trr.values = true := by
  decide +kernel
theorem c1073tr_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246014) c1073trl c1073trr (by decide +kernel) c1073trl_closed c1073trr_closed
theorem c1073t_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246541) c1073tl c1073tr (by decide +kernel) c1073tl_closed c1073tr_closed
noncomputable def c1073 : VerifiedNonhalting4 := ⟨c1073M,
  GhostNGram.check_neverHalts c1073M c1073S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1073t_closed)⟩
noncomputable def c1074M : Machine 4 := unpackMachine4 550141297
noncomputable def c1074tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc34f0c00c40f1f3c3ff000c3c30fcc0c0c
noncomputable def c1074tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0f003cc0f0c330f8f3e3f34c323cc80fe
noncomputable def c1074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1074tl c1074tr
noncomputable def c1074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1074t⟩
theorem c1074tl_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074tl.values = true := by
  decide +kernel
theorem c1074tr_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074tr.values = true := by
  decide +kernel
theorem c1074t_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1074tl c1074tr (by decide +kernel) c1074tl_closed c1074tr_closed
noncomputable def c1074 : VerifiedNonhalting4 := ⟨c1074M,
  GhostNGram.check_neverHalts c1074M c1074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1074t_closed)⟩
noncomputable def c1075M : Machine 4 := unpackMachine4 806141297
noncomputable def c1075tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0c7f30c0c0c73031fc030330c000c0f0303c030f30c
noncomputable def c1075tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc34c00df0037300d3f0c7fc31030c43c31cf0c400f1
noncomputable def c1075tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258097) c1075tll c1075tlr
noncomputable def c1075trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f8f332fccc8303e3c0cbf032f0c3430cdcc3343332
noncomputable def c1075trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03cffcfef00ccc0f30f3fb3cfe3c3fbf0fe033f8fcfe
noncomputable def c1075tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209150) c1075trl c1075trr
noncomputable def c1075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c1075tl c1075tr
noncomputable def c1075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1075t⟩
theorem c1075tll_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075tll.values = true := by
  decide +kernel
theorem c1075tlr_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075tlr.values = true := by
  decide +kernel
theorem c1075tl_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258097) c1075tll c1075tlr (by decide +kernel) c1075tll_closed c1075tlr_closed
theorem c1075trl_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075trl.values = true := by
  decide +kernel
theorem c1075trr_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075trr.values = true := by
  decide +kernel
theorem c1075tr_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209150) c1075trl c1075trr (by decide +kernel) c1075trl_closed c1075trr_closed
theorem c1075t_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c1075tl c1075tr (by decide +kernel) c1075tl_closed c1075tr_closed
noncomputable def c1075 : VerifiedNonhalting4 := ⟨c1075M,
  GhostNGram.check_neverHalts c1075M c1075S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1075t_closed)⟩
noncomputable def c1076M : Machine 4 := unpackMachine4 870141297
noncomputable def c1076tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30c37c30d003c4fc31ff0c4030d0f0c7f30c030c4330c000c0f0303cc333c31
noncomputable def c1076tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0f3f03ccfcfe0f3fb3cfeff3f8303ecc0f8f332cc3343332fccc80cfe
noncomputable def c1076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1076tl c1076tr
noncomputable def c1076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1076t⟩
theorem c1076tl_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tl.values = true := by
  decide +kernel
theorem c1076tr_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tr.values = true := by
  decide +kernel
theorem c1076t_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1076tl c1076tr (by decide +kernel) c1076tl_closed c1076tr_closed
noncomputable def c1076 : VerifiedNonhalting4 := ⟨c1076M,
  GhostNGram.check_neverHalts c1076M c1076S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1076t_closed)⟩
noncomputable def c1077M : Machine 4 := unpackMachine4 1126141297
noncomputable def c1077tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x22de8e739e88b7a01ce7a22dee9d39e88b7aed3a7a22de80039e88b7a3d3a7a22decf4e9e800233d3b1500088f4ec540022ed3b153ade80001800000000060005580001808b7a0001030008807ac54
noncomputable def c1077tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x880776e10000ed3b5140004f4ed450022e9e9cd4008e9da735002239e9cd4008ce7a735000a000f4b4000007a7158b7a001da840000f4e2818b7b39ce7a000000032810001a768a062de807a735
noncomputable def c1077tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2396250388968) c1077tll c1077tlr
noncomputable def c1077trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1168003ede6f5a0003a78002807aaba0001a756258116ce73d75000a00016380000f55896045a39cf5d41168073d75045ba74f5d5bd68003d750022ed5db84008cf576e1045a3d3b5d4116ba73d75
noncomputable def c1077trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x47139eaeec11c0003beb047039eaeec11c007abbb0471a76aeec11c3a7abbb000b3d3aba80028f4eaea000aed3aba8116ba7aede045ba76bb781168e7aede045b39ebb79bd40000383
noncomputable def c1077tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 74759778014) c1077trl c1077trr
noncomputable def c1077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2297788129) c1077tl c1077tr
noncomputable def c1077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x139e9d3d0e7ad3b401ea739ba731ce7a74c039cf4e769c3d380018000), (unpackWindows 6 3 5 0x22de80116f5a08b40028000), c1077t⟩
theorem c1077tll_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077tll.values = true := by
  decide +kernel
theorem c1077tlr_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077tlr.values = true := by
  decide +kernel
theorem c1077tl_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2396250388968) c1077tll c1077tlr (by decide +kernel) c1077tll_closed c1077tlr_closed
theorem c1077trl_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077trl.values = true := by
  decide +kernel
theorem c1077trr_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077trr.values = true := by
  decide +kernel
theorem c1077tr_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 74759778014) c1077trl c1077trr (by decide +kernel) c1077trl_closed c1077trr_closed
theorem c1077t_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2297788129) c1077tl c1077tr (by decide +kernel) c1077tl_closed c1077tr_closed
noncomputable def c1077 : VerifiedNonhalting4 := ⟨c1077M,
  GhostNGram.check_neverHalts c1077M c1077S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1077t_closed)⟩
noncomputable def c1078M : Machine 4 := unpackMachine4 7718141397
noncomputable def c1078tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13030f0c00c7cf000c3c30fcc3ff0
noncomputable def c1078tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf3e03f8f323334fcd30c8c3e
noncomputable def c1078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1078tl c1078tr
noncomputable def c1078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1078t⟩
theorem c1078tl_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tl.values = true := by
  decide +kernel
theorem c1078tr_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tr.values = true := by
  decide +kernel
theorem c1078t_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1078tl c1078tr (by decide +kernel) c1078tl_closed c1078tr_closed
noncomputable def c1078 : VerifiedNonhalting4 := ⟨c1078M,
  GhostNGram.check_neverHalts c1078M c1078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1078t_closed)⟩
noncomputable def c1079M : Machine 4 := unpackMachine4 102141497
noncomputable def c1079tllll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x8e7ab7334e9b08e7ab0000048c047360000048c8e7ab00f4e9b0000ab000001805a7ab000001800000000000180ead2600000180cd92600000180b27ab00000180
noncomputable def c1079tlllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x47361ce7a9b80473600e7a9b8047367327a9b804736d3a7a9b8047360007a9b88e7ab64f4e9b08e7ab74f4e9b08e7ab9cf4e9b004736d399a9b8
noncomputable def c1079tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2506521924921776) c1079tllll c1079tlllr
noncomputable def c1079tllrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xcc736000039e80473100f4ecd4000110007acd48e7ab000039e800011669cccd4000119e9cccd40473674e7a9b8047369ce7a9b8000111e9cccd4000117334ccd4
noncomputable def c1079tllrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x8e7ab669d39e88e7ab000739e88e7abd39939e88e7ab1e9d39e88e7ab9e9cc9e8047361e9cc9e88e7ab669cc9e804736669cc9e8047369e9cc9e8
noncomputable def c1079tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2506521952700904) c1079tllrl c1079tllrr
noncomputable def c1079tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 78298946709944) c1079tlll c1079tllr
noncomputable def c1079tlrll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xd399a2818e7ab9ce739e800000000032810000000f4e2818e7ab1ce739e88e7ab64e739e88e7ab00e739e88e7ab732739e88e7abd3a739e88e7ab74e739e8
noncomputable def c1079tlrlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x473d1e9ccd2d0000500003d2dead3d00003d2dcd93d00003d2d8e7ab00f4e625000000007a715cf56900003e998e6c900003e990473600f4e625
noncomputable def c1079tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1721344641) c1079tlrll c1079tlrlr
noncomputable def c1079tlrrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xcc73d9e9d3d2d0473d669d3d2dcc73d669d3d2d0473d9e9d3d2dcc73dd3993d2d0473d1e9d3d2d0473d00073d2dcc73d00073d2d0473dd3993d2dcc73d1e9d3d2d
noncomputable def c1079tlrrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xcc73d64e73d2d0473d1ce73d2dcc73d1ce73d2d0473d64e73d2d0473dd3a73d2dcc73d00e73d2d0473d73273d2dcc73d73273d2dcc73dd3a73d2d
noncomputable def c1079tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 78327333731629) c1079tlrrl c1079tlrrr
noncomputable def c1079tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3596765041052973) c1079tlrl c1079tlrr
noncomputable def c1079tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2506524100213224) c1079tll c1079tlr
noncomputable def c1079trlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x8e63900073ed9002399e9ccd45000007334cd45002391e9cced900000669ccd4500239669ccd45cc73d74e73d2d0473d9ce73d2dcc73d9ce73d2d000009e9ccd45
noncomputable def c1079trllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x111cf4e665002399cf53ed9000117334e665047317334e6650023964f53ed90023900f53ed90023973353ed9002391cf53ed90023974f53ed9
noncomputable def c1079trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2447386427097) c1079trlll c1079trllr
noncomputable def c1079trlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x239d399a77500011d399a665cf5690007a7758e6c90007a7750473174f4e665000119cf4e6650001164f4e6650473164f4e6650001174f4e665047319cf4e665
noncomputable def c1079trlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x23964e7a7758e639d3a7a775002391ce7a7758e6391ce7a7758e6397327a7750023900e7a7758e63900e7a775002397327a77500239d3a7a775
noncomputable def c1079trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2504935851272053) c1079trlrl c1079trlrr
noncomputable def c1079trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 78276264781413) c1079trll c1079trlr
noncomputable def c1079trrll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xf55896cd93d0000058e00000d399589600000669958968e6399ce7a775000050000058e0023974e7a7758e63974e7a775002399ce7a775ead3d0000058e
noncomputable def c1079trrlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x473d7327a5ce0473d0007a5ce0473dd399a5ce0473d00e7a5ce0473d669cc5ce000050007aabacc73d000035ce0473d1e9cc5ce0473d9e9cc5ce
noncomputable def c1079trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 78327334628018) c1079trrll c1079trrlr
noncomputable def c1079trrrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xcf56900000303000059e9ccaea000057334caea002391e9d58f60473d9ce7a5ce000051e9ccaea0473d1ce7a5ce0473d64e7a5ce0473d74e7a5ce00005669ccaea
noncomputable def c1079trrrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x23900003b6b002399cf4eb3300239d399ab338e6390007ab3b0023964f4eb330023900f4eb33002397334eb33002391cf4eb330023974f4eb33
noncomputable def c1079trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2505550776500995) c1079trrrl c1079trrrr
noncomputable def c1079trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 78330869556686) c1079trrl c1079trrr
noncomputable def c1079tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2504933994112885) c1079trl c1079trr
noncomputable def c1079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 78329279888685) c1079tl c1079tr
noncomputable def c1079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 33 4 5 0x9ce7a74e7a64e7a1ce7ad3a7a7327a00e7ad399a0007a9ce7374e7364e731ce73d3a737327300e739e9d3669d31e9d3d3993000739cf4e74f4e64f4e1cf4e7334e00f4e7334c9e9cc669cc1e9cc0000300000), (unpackWindows 14 4 5 0xcc73d0473dcd93dead3d8e639002390473604731000118e7ab8e6c9cf5690000500000), c1079t⟩
theorem c1079tllll_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079tllll.values = true := by
  decide +kernel
theorem c1079tlllr_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079tlllr.values = true := by
  decide +kernel
theorem c1079tlll_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2506521924921776) c1079tllll c1079tlllr (by decide +kernel) c1079tllll_closed c1079tlllr_closed
theorem c1079tllrl_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079tllrl.values = true := by
  decide +kernel
theorem c1079tllrr_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079tllrr.values = true := by
  decide +kernel
theorem c1079tllr_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2506521952700904) c1079tllrl c1079tllrr (by decide +kernel) c1079tllrl_closed c1079tllrr_closed
theorem c1079tll_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 78298946709944) c1079tlll c1079tllr (by decide +kernel) c1079tlll_closed c1079tllr_closed
theorem c1079tlrll_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079tlrll.values = true := by
  decide +kernel
theorem c1079tlrlr_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079tlrlr.values = true := by
  decide +kernel
theorem c1079tlrl_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1721344641) c1079tlrll c1079tlrlr (by decide +kernel) c1079tlrll_closed c1079tlrlr_closed
theorem c1079tlrrl_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079tlrrl.values = true := by
  decide +kernel
theorem c1079tlrrr_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079tlrrr.values = true := by
  decide +kernel
theorem c1079tlrr_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 78327333731629) c1079tlrrl c1079tlrrr (by decide +kernel) c1079tlrrl_closed c1079tlrrr_closed
theorem c1079tlr_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3596765041052973) c1079tlrl c1079tlrr (by decide +kernel) c1079tlrl_closed c1079tlrr_closed
theorem c1079tl_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2506524100213224) c1079tll c1079tlr (by decide +kernel) c1079tll_closed c1079tlr_closed
theorem c1079trlll_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079trlll.values = true := by
  decide +kernel
theorem c1079trllr_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079trllr.values = true := by
  decide +kernel
theorem c1079trll_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2447386427097) c1079trlll c1079trllr (by decide +kernel) c1079trlll_closed c1079trllr_closed
theorem c1079trlrl_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079trlrl.values = true := by
  decide +kernel
theorem c1079trlrr_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079trlrr.values = true := by
  decide +kernel
theorem c1079trlr_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2504935851272053) c1079trlrl c1079trlrr (by decide +kernel) c1079trlrl_closed c1079trlrr_closed
theorem c1079trl_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 78276264781413) c1079trll c1079trlr (by decide +kernel) c1079trll_closed c1079trlr_closed
theorem c1079trrll_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079trrll.values = true := by
  decide +kernel
theorem c1079trrlr_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079trrlr.values = true := by
  decide +kernel
theorem c1079trrl_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 78327334628018) c1079trrll c1079trrlr (by decide +kernel) c1079trrll_closed c1079trrlr_closed
theorem c1079trrrl_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079trrrl.values = true := by
  decide +kernel
theorem c1079trrrr_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079trrrr.values = true := by
  decide +kernel
theorem c1079trrr_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2505550776500995) c1079trrrl c1079trrrr (by decide +kernel) c1079trrrl_closed c1079trrrr_closed
theorem c1079trr_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 78330869556686) c1079trrl c1079trrr (by decide +kernel) c1079trrl_closed c1079trrr_closed
theorem c1079tr_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2504933994112885) c1079trl c1079trr (by decide +kernel) c1079trl_closed c1079trr_closed
theorem c1079t_closed : every (GhostNGram.checkLocal c1079M c1079S 3) c1079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 78329279888685) c1079tl c1079tr (by decide +kernel) c1079tl_closed c1079tr_closed
noncomputable def c1079 : VerifiedNonhalting4 := ⟨c1079M,
  GhostNGram.check_neverHalts c1079M c1079S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1079t_closed)⟩
noncomputable def c1080M : Machine 4 := unpackMachine4 166141497
noncomputable def c1080tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0c37c00d00c37fc31030c4fc31003c4f031fccf3c031fc0f000303c0c3303c0ccf3f031
noncomputable def c1080tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc30ff0033c30ffcfe033f8fcfe3c00cf0fe0c0fbc0fe0cccb30cdcc0cbf032fcccbf0fe
noncomputable def c1080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1080tl c1080tr
noncomputable def c1080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c1080t⟩
theorem c1080tl_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080tl.values = true := by
  decide +kernel
theorem c1080tr_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080tr.values = true := by
  decide +kernel
theorem c1080t_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1080tl c1080tr (by decide +kernel) c1080tl_closed c1080tr_closed
noncomputable def c1080 : VerifiedNonhalting4 := ⟨c1080M,
  GhostNGram.check_neverHalts c1080M c1080S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1080t_closed)⟩
noncomputable def c1081M : Machine 4 := unpackMachine4 422141497
noncomputable def c1081tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc34f3c00c40f1f3c3ff000c3c30fcc0c3c
noncomputable def c1081tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0fc03fc0fcc330f8f3e3f34c323cc80fe
noncomputable def c1081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1081tl c1081tr
noncomputable def c1081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1081t⟩
theorem c1081tl_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081tl.values = true := by
  decide +kernel
theorem c1081tr_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081tr.values = true := by
  decide +kernel
theorem c1081t_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1081tl c1081tr (by decide +kernel) c1081tl_closed c1081tr_closed
noncomputable def c1081 : VerifiedNonhalting4 := ⟨c1081M,
  GhostNGram.check_neverHalts c1081M c1081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1081t_closed)⟩
noncomputable def c1082M : Machine 4 := unpackMachine4 486141497
noncomputable def c1082tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303430d00c40f10037ff030f3f3000c3c30f3c0f3c
noncomputable def c1082tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3ff0c0fef00ff033cc8c3e3334fcd30c8f3e
noncomputable def c1082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1082tl c1082tr
noncomputable def c1082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1082t⟩
theorem c1082tl_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082tl.values = true := by
  decide +kernel
theorem c1082tr_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082tr.values = true := by
  decide +kernel
theorem c1082t_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1082tl c1082tr (by decide +kernel) c1082tl_closed c1082tr_closed
noncomputable def c1082 : VerifiedNonhalting4 := ⟨c1082M,
  GhostNGram.check_neverHalts c1082M c1082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1082t_closed)⟩
noncomputable def c1083M : Machine 4 := unpackMachine4 550141497
noncomputable def c1083tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc34f3c00c40f1f3c3ff000c3c30fcc0c3c
noncomputable def c1083tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0fc03fc0fcc330f8f3e3f34c323cc80fe
noncomputable def c1083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1083tl c1083tr
noncomputable def c1083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1083t⟩
theorem c1083tl_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tl.values = true := by
  decide +kernel
theorem c1083tr_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tr.values = true := by
  decide +kernel
theorem c1083t_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1083tl c1083tr (by decide +kernel) c1083tl_closed c1083tr_closed
noncomputable def c1083 : VerifiedNonhalting4 := ⟨c1083M,
  GhostNGram.check_neverHalts c1083M c1083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1083t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175
