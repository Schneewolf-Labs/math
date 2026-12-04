import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
noncomputable def c1166M : Machine 4 := unpackMachine4 14338371357
noncomputable def c1166tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfc00ff00f3c33cf00cfc33f300c3c33c30000c33030cccc330f0
noncomputable def c1166tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc103f073cccccf333fccccc333f0ccffc3300ccf03330cc
noncomputable def c1166tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c1166tll c1166tlr
noncomputable def c1166trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33203cc8c3fd03ff4cffd303f4ccfd330f4c33d33cf403fd
noncomputable def c1166trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3ff33ffccf3f303fcccff300fccc3f0f30c33c30ff0cc33f
noncomputable def c1166tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12483) c1166trl c1166trr
noncomputable def c1166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c1166tl c1166tr
noncomputable def c1166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1166t⟩
theorem c1166tll_closed : every (GhostNGram.checkLocal c1166M c1166S 2) c1166tll.values = true := by
  decide +kernel
theorem c1166tlr_closed : every (GhostNGram.checkLocal c1166M c1166S 2) c1166tlr.values = true := by
  decide +kernel
theorem c1166tl_closed : every (GhostNGram.checkLocal c1166M c1166S 2) c1166tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c1166tll c1166tlr (by decide +kernel) c1166tll_closed c1166tlr_closed
theorem c1166trl_closed : every (GhostNGram.checkLocal c1166M c1166S 2) c1166trl.values = true := by
  decide +kernel
theorem c1166trr_closed : every (GhostNGram.checkLocal c1166M c1166S 2) c1166trr.values = true := by
  decide +kernel
theorem c1166tr_closed : every (GhostNGram.checkLocal c1166M c1166S 2) c1166tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12483) c1166trl c1166trr (by decide +kernel) c1166trl_closed c1166trr_closed
theorem c1166t_closed : every (GhostNGram.checkLocal c1166M c1166S 2) c1166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c1166tl c1166tr (by decide +kernel) c1166tl_closed c1166tr_closed
noncomputable def c1166 : VerifiedNonhalting4 := ⟨c1166M,
  GhostNGram.check_neverHalts c1166M c1166S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1166t_closed)⟩
noncomputable def c1167M : Machine 4 := unpackMachine4 14338371397
noncomputable def c1167tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3040fc1ccf33300ccc3333fcc0ffc333f003fc330f0000c330300cfc33ff0
noncomputable def c1167tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ffccfff33cfcc03f30cfcc0ff0cf0c0f320c30ccffd30ff40ffd00cc83fc3
noncomputable def c1167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1167tl c1167tr
noncomputable def c1167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1167t⟩
theorem c1167tl_closed : every (GhostNGram.checkLocal c1167M c1167S 2) c1167tl.values = true := by
  decide +kernel
theorem c1167tr_closed : every (GhostNGram.checkLocal c1167M c1167S 2) c1167tr.values = true := by
  decide +kernel
theorem c1167t_closed : every (GhostNGram.checkLocal c1167M c1167S 2) c1167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1167tl c1167tr (by decide +kernel) c1167tl_closed c1167tr_closed
noncomputable def c1167 : VerifiedNonhalting4 := ⟨c1167M,
  GhostNGram.check_neverHalts c1167M c1167S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1167t_closed)⟩
noncomputable def c1168M : Machine 4 := unpackMachine4 14338371437
noncomputable def c1168tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0f00ff00ffc33ff0fc0c033f0000c330303c0c333f0
noncomputable def c1168tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cff0c3fc0cff333fc3c3f3f0fcfc0f030fccc3f003fc
noncomputable def c1168tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61500) c1168tll c1168tlr
noncomputable def c1168trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3f430fdcc3f4f0fd003040fc1cfff0fffcffff0c0fd
noncomputable def c1168trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffcc03f303fcc3ff0c30c33c333ff4033203cc83fc3
noncomputable def c1168tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c1168trl c1168trr
noncomputable def c1168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259068) c1168tl c1168tr
noncomputable def c1168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c1168t⟩
theorem c1168tll_closed : every (GhostNGram.checkLocal c1168M c1168S 2) c1168tll.values = true := by
  decide +kernel
theorem c1168tlr_closed : every (GhostNGram.checkLocal c1168M c1168S 2) c1168tlr.values = true := by
  decide +kernel
theorem c1168tl_closed : every (GhostNGram.checkLocal c1168M c1168S 2) c1168tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61500) c1168tll c1168tlr (by decide +kernel) c1168tll_closed c1168tlr_closed
theorem c1168trl_closed : every (GhostNGram.checkLocal c1168M c1168S 2) c1168trl.values = true := by
  decide +kernel
theorem c1168trr_closed : every (GhostNGram.checkLocal c1168M c1168S 2) c1168trr.values = true := by
  decide +kernel
theorem c1168tr_closed : every (GhostNGram.checkLocal c1168M c1168S 2) c1168tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c1168trl c1168trr (by decide +kernel) c1168trl_closed c1168trr_closed
theorem c1168t_closed : every (GhostNGram.checkLocal c1168M c1168S 2) c1168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259068) c1168tl c1168tr (by decide +kernel) c1168tl_closed c1168tr_closed
noncomputable def c1168 : VerifiedNonhalting4 := ⟨c1168M,
  GhostNGram.check_neverHalts c1168M c1168S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1168t_closed)⟩
noncomputable def c1169M : Machine 4 := unpackMachine4 14338371457
noncomputable def c1169tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3cdea74ee58f378d40000000c8040005ea32013b963ccdad00038079bb800000000600ee5800018000019bd4600ee58f296c4
noncomputable def c1169tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3dea371301dc000163c07766f558f000e000dc4c000006438201dc000f2b5cb680799cd72e201e53740005464382
noncomputable def c1169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1973135317413) c1169tl c1169tr
noncomputable def c1169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x3c8f37cdeb7a8c0018000), (unpackWindows 4 3 5 0x1dc772c0038000), c1169t⟩
theorem c1169tl_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169tl.values = true := by
  decide +kernel
theorem c1169tr_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169tr.values = true := by
  decide +kernel
theorem c1169t_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1973135317413) c1169tl c1169tr (by decide +kernel) c1169tl_closed c1169tr_closed
noncomputable def c1169 : VerifiedNonhalting4 := ⟨c1169M,
  GhostNGram.check_neverHalts c1169M c1169S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1169t_closed)⟩
noncomputable def c1170M : Machine 4 := unpackMachine4 14338371497
noncomputable def c1170tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x20d98003db500003de6e740780003db50000000c804f068f799dc6cda000e7b000066e32013c1a01edf31afa800058c000e01ef301b36800018000000000600f0680001800001bcdc601b36807b7cc
noncomputable def c1170tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x835e000ebbe6d78003aef000f9b8e04c0786f3768f000e000e04e0d9807b6e701e00001a3eab400004037d56000100d084000040300000190e080005c643825a10000100e6d9800068f
noncomputable def c1170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2669724843445) c1170tl c1170tr
noncomputable def c1170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x3d8f79de6f9b8c0018000), (unpackWindows 14 3 5 0x1afacdb3836603c26d7c1af6cda7835f55d5685a1084200038000), c1170t⟩
theorem c1170tl_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170tl.values = true := by
  decide +kernel
theorem c1170tr_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170tr.values = true := by
  decide +kernel
theorem c1170t_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2669724843445) c1170tl c1170tr (by decide +kernel) c1170tl_closed c1170tr_closed
noncomputable def c1170 : VerifiedNonhalting4 := ⟨c1170M,
  GhostNGram.check_neverHalts c1170M c1170S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1170t_closed)⟩
noncomputable def c1171M : Machine 4 := unpackMachine4 14338371537
noncomputable def c1171tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33ff33ffccc3f0c3fcccff03ff0cc0f033f0000c3303003fc0c0fc
noncomputable def c1171tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ffccfff0ff0cc03f303fc0f320c30c0ffd03f04c0fd00cc833c3
noncomputable def c1171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1171tl c1171tr
noncomputable def c1171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1171t⟩
theorem c1171tl_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171tl.values = true := by
  decide +kernel
theorem c1171tr_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171tr.values = true := by
  decide +kernel
theorem c1171t_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1171tl c1171tr (by decide +kernel) c1171tl_closed c1171tr_closed
noncomputable def c1171 : VerifiedNonhalting4 := ⟨c1171M,
  GhostNGram.check_neverHalts c1171M c1171S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1171t_closed)⟩
noncomputable def c1172M : Machine 4 := unpackMachine4 14338371557
noncomputable def c1172tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f04c0fdccff33ffc003043ff0cc0f033f0000c3303003fc330fc
noncomputable def c1172tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3ff33ffc3fc3300fcc0ff03cc830c303ff4cffd00cc833c3
noncomputable def c1172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c1172tl c1172tr
noncomputable def c1172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1172t⟩
theorem c1172tl_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172tl.values = true := by
  decide +kernel
theorem c1172tr_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172tr.values = true := by
  decide +kernel
theorem c1172t_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c1172tl c1172tr (by decide +kernel) c1172tl_closed c1172tr_closed
noncomputable def c1172 : VerifiedNonhalting4 := ⟨c1172M,
  GhostNGram.check_neverHalts c1172M c1172S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1172t_closed)⟩
noncomputable def c1173M : Machine 4 := unpackMachine4 14338371597
noncomputable def c1173tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0733fccfff000c103fc3303c000c330300cfc330fc
noncomputable def c1173tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffcc03f303fcc3ff0c30c33c303ff4033203cc83fc3
noncomputable def c1173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1173tl c1173tr
noncomputable def c1173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1173t⟩
theorem c1173tl_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173tl.values = true := by
  decide +kernel
theorem c1173tr_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173tr.values = true := by
  decide +kernel
theorem c1173t_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1173tl c1173tr (by decide +kernel) c1173tl_closed c1173tr_closed
noncomputable def c1173 : VerifiedNonhalting4 := ⟨c1173M,
  GhostNGram.check_neverHalts c1173M c1173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1173t_closed)⟩
noncomputable def c1174M : Machine 4 := unpackMachine4 14357579217
noncomputable def c1174tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff073ff00030433c1cf0c33f30000c33030030c333f0
noncomputable def c1174tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3f0f30cc03f330fc0f0e333f4cffd00cc830c3
noncomputable def c1174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1174tl c1174tr
noncomputable def c1174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1174t⟩
theorem c1174tl_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174tl.values = true := by
  decide +kernel
theorem c1174tr_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174tr.values = true := by
  decide +kernel
theorem c1174t_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1174tl c1174tr (by decide +kernel) c1174tl_closed c1174tr_closed
noncomputable def c1174 : VerifiedNonhalting4 := ⟨c1174M,
  GhostNGram.check_neverHalts c1174M c1174S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1174t_closed)⟩
noncomputable def c1175M : Machine 4 := unpackMachine4 14376779217
noncomputable def c1175t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03f00cc80f3e0c30c33c1000c3303000304c0fd
noncomputable def c1175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1175t⟩
theorem c1175t_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175t.values = true := by
  decide +kernel
noncomputable def c1175 : VerifiedNonhalting4 := ⟨c1175M,
  GhostNGram.check_neverHalts c1175M c1175S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1175t_closed)⟩
noncomputable def c1176M : Machine 4 := unpackMachine4 14392779217
noncomputable def c1176t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33cfc3cc3300fc0f3e33ff403320c30c3fc10330433c1cffc00030cc0c333f000304c0fd
noncomputable def c1176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1176t⟩
theorem c1176t_closed : every (GhostNGram.checkLocal c1176M c1176S 2) c1176t.values = true := by
  decide +kernel
noncomputable def c1176 : VerifiedNonhalting4 := ⟨c1176M,
  GhostNGram.check_neverHalts c1176M c1176S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1176t_closed)⟩
noncomputable def c1177M : Machine 4 := unpackMachine4 14338387257
noncomputable def c1177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33323ccbc32c3f4c320cc80c1c307c0c00c0c30c0040fd
noncomputable def c1177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff330fcc3c0fc003c00cff20fcb3f2ffcbc03
noncomputable def c1177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1177tl c1177tr
noncomputable def c1177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1177t⟩
theorem c1177tl_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177tl.values = true := by
  decide +kernel
theorem c1177tr_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177tr.values = true := by
  decide +kernel
theorem c1177t_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1177tl c1177tr (by decide +kernel) c1177tl_closed c1177tr_closed
noncomputable def c1177 : VerifiedNonhalting4 := ⟨c1177M,
  GhostNGram.check_neverHalts c1177M c1177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1177t_closed)⟩
noncomputable def c1178M : Machine 4 := unpackMachine4 14338387277
noncomputable def c1178tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccbf32c0c8332cccb0c103f7c0c00c0c3003070fd
noncomputable def c1178tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fccc3f30f03f000f003cfc8ff2ffc8c03
noncomputable def c1178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1178tl c1178tr
noncomputable def c1178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1178t⟩
theorem c1178tl_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178tl.values = true := by
  decide +kernel
theorem c1178tr_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178tr.values = true := by
  decide +kernel
theorem c1178t_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1178tl c1178tr (by decide +kernel) c1178tl_closed c1178tr_closed
noncomputable def c1178 : VerifiedNonhalting4 := ⟨c1178M,
  GhostNGram.check_neverHalts c1178M c1178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1178t_closed)⟩
noncomputable def c1179M : Machine 4 := unpackMachine4 14338387297
noncomputable def c1179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fccb0fd0ccb33203070c100c0c30f0300fd
noncomputable def c1179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffcc3c0fccff000f003cfc8ff2ffc8cc3
noncomputable def c1179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1179tl c1179tr
noncomputable def c1179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1179t⟩
theorem c1179tl_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179tl.values = true := by
  decide +kernel
theorem c1179tr_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179tr.values = true := by
  decide +kernel
theorem c1179t_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1179tl c1179tr (by decide +kernel) c1179tl_closed c1179tr_closed
noncomputable def c1179 : VerifiedNonhalting4 := ⟨c1179M,
  GhostNGram.check_neverHalts c1179M c1179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1179t_closed)⟩
noncomputable def c1180M : Machine 4 := unpackMachine4 14338387337
noncomputable def c1180t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc03f3c3fc33f2303f403320c30cf00cfc030000c000c330300c03000c1
noncomputable def c1180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3300), c1180t⟩
theorem c1180t_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180t.values = true := by
  decide +kernel
noncomputable def c1180 : VerifiedNonhalting4 := ⟨c1180M,
  GhostNGram.check_neverHalts c1180M c1180S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1180t_closed)⟩
noncomputable def c1181M : Machine 4 := unpackMachine4 14338387477
noncomputable def c1181tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccbf32f0c8332cccb0c103f7c3c00c0c3003070fd
noncomputable def c1181tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fccc3f30f03f000f003cfc8ff2ffcbc03
noncomputable def c1181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1181tl c1181tr
noncomputable def c1181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1181t⟩
theorem c1181tl_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181tl.values = true := by
  decide +kernel
theorem c1181tr_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181tr.values = true := by
  decide +kernel
theorem c1181t_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1181tl c1181tr (by decide +kernel) c1181tl_closed c1181tr_closed
noncomputable def c1181 : VerifiedNonhalting4 := ⟨c1181M,
  GhostNGram.check_neverHalts c1181M c1181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1181t_closed)⟩
noncomputable def c1182M : Machine 4 := unpackMachine4 14338387497
noncomputable def c1182tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fccb0fd0ccb33203070c100c0c30f0f00fd
noncomputable def c1182tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fccc3f30f03f000f003cfc8ff2ffcbc03
noncomputable def c1182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1182tl c1182tr
noncomputable def c1182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1182t⟩
theorem c1182tl_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182tl.values = true := by
  decide +kernel
theorem c1182tr_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182tr.values = true := by
  decide +kernel
theorem c1182t_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1182tl c1182tr (by decide +kernel) c1182tl_closed c1182tr_closed
noncomputable def c1182 : VerifiedNonhalting4 := ⟨c1182M,
  GhostNGram.check_neverHalts c1182M c1182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1182t_closed)⟩
noncomputable def c1183M : Machine 4 := unpackMachine4 14338387537
noncomputable def c1183tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330fccc0f3f03c303f00ff0000c330300cfc03ff0
noncomputable def c1183tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfff0cffc0fff0f3fc30ff033fcccff00ffc
noncomputable def c1183tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61692) c1183tll c1183tlr
noncomputable def c1183trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c303cc833f203fc80ffd003040fc1303f40332
noncomputable def c1183trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffc33ff33ffcf0ff0ff0cc03f303fcc3ff
noncomputable def c1183tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13251) c1183trl c1183trr
noncomputable def c1183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65532) c1183tl c1183tr
noncomputable def c1183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c1183t⟩
theorem c1183tll_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183tll.values = true := by
  decide +kernel
theorem c1183tlr_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183tlr.values = true := by
  decide +kernel
theorem c1183tl_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61692) c1183tll c1183tlr (by decide +kernel) c1183tll_closed c1183tlr_closed
theorem c1183trl_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183trl.values = true := by
  decide +kernel
theorem c1183trr_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183trr.values = true := by
  decide +kernel
theorem c1183tr_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13251) c1183trl c1183trr (by decide +kernel) c1183trl_closed c1183trr_closed
theorem c1183t_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65532) c1183tl c1183tr (by decide +kernel) c1183tl_closed c1183tr_closed
noncomputable def c1183 : VerifiedNonhalting4 := ⟨c1183M,
  GhostNGram.check_neverHalts c1183M c1183S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1183t_closed)⟩
noncomputable def c1184M : Machine 4 := unpackMachine4 14338387597
noncomputable def c1184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccb0fd0ccb33203070c100c0c30f0f00fd
noncomputable def c1184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff30f03f33ffff20fcb3f23fc8cc3
noncomputable def c1184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1184tl c1184tr
noncomputable def c1184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1184t⟩
theorem c1184tl_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tl.values = true := by
  decide +kernel
theorem c1184tr_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tr.values = true := by
  decide +kernel
theorem c1184t_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1184tl c1184tr (by decide +kernel) c1184tl_closed c1184tr_closed
noncomputable def c1184 : VerifiedNonhalting4 := ⟨c1184M,
  GhostNGram.check_neverHalts c1184M c1184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1184t_closed)⟩
noncomputable def c1185M : Machine 4 := unpackMachine4 14338395277
noncomputable def c1185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccbf32c0c8332cccb0c103f4c0c00c0c3003070fd
noncomputable def c1185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fcfc3ff0f03ff30c3c3c00cc03330f3c3
noncomputable def c1185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c1185tl c1185tr
noncomputable def c1185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1185t⟩
theorem c1185tl_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185tl.values = true := by
  decide +kernel
theorem c1185tr_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185tr.values = true := by
  decide +kernel
theorem c1185t_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c1185tl c1185tr (by decide +kernel) c1185tl_closed c1185tr_closed
noncomputable def c1185 : VerifiedNonhalting4 := ⟨c1185M,
  GhostNGram.check_neverHalts c1185M c1185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1185t_closed)⟩
noncomputable def c1186M : Machine 4 := unpackMachine4 14338395337
noncomputable def c1186tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x304300ccc030000c000c03030cc0c0c00c
noncomputable def c1186tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303fcc03f003fc03c3303f403320c30c33c3
noncomputable def c1186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c1186tl c1186tr
noncomputable def c1186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1186t⟩
theorem c1186tl_closed : every (GhostNGram.checkLocal c1186M c1186S 2) c1186tl.values = true := by
  decide +kernel
theorem c1186tr_closed : every (GhostNGram.checkLocal c1186M c1186S 2) c1186tr.values = true := by
  decide +kernel
theorem c1186t_closed : every (GhostNGram.checkLocal c1186M c1186S 2) c1186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c1186tl c1186tr (by decide +kernel) c1186tl_closed c1186tr_closed
noncomputable def c1186 : VerifiedNonhalting4 := ⟨c1186M,
  GhostNGram.check_neverHalts c1186M c1186S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1186t_closed)⟩
noncomputable def c1187M : Machine 4 := unpackMachine4 14338395477
noncomputable def c1187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccbf32f0c8332cccb0c103f4c3c00c0c3003070fd
noncomputable def c1187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fcfc3ff0f03ff30c3c3c00fc03330f3c3
noncomputable def c1187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c1187tl c1187tr
noncomputable def c1187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1187t⟩
theorem c1187tl_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187tl.values = true := by
  decide +kernel
theorem c1187tr_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187tr.values = true := by
  decide +kernel
theorem c1187t_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c1187tl c1187tr (by decide +kernel) c1187tl_closed c1187tr_closed
noncomputable def c1187 : VerifiedNonhalting4 := ⟨c1187M,
  GhostNGram.check_neverHalts c1187M c1187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1187t_closed)⟩
noncomputable def c1188M : Machine 4 := unpackMachine4 14338395537
noncomputable def c1188tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfff00ffc33ff033fc00ff0c3fcccff030fccc0f0c0fc03fc00030cc0c033f00ffc330fc
noncomputable def c1188tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33ffcc3ff03ffcc0ff0ff0cc03f00ffc33c303cc830c303ff400c103f04c0fd00cc80fc3
noncomputable def c1188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212988) c1188tl c1188tr
noncomputable def c1188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1188t⟩
theorem c1188tl_closed : every (GhostNGram.checkLocal c1188M c1188S 2) c1188tl.values = true := by
  decide +kernel
theorem c1188tr_closed : every (GhostNGram.checkLocal c1188M c1188S 2) c1188tr.values = true := by
  decide +kernel
theorem c1188t_closed : every (GhostNGram.checkLocal c1188M c1188S 2) c1188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212988) c1188tl c1188tr (by decide +kernel) c1188tl_closed c1188tr_closed
noncomputable def c1188 : VerifiedNonhalting4 := ⟨c1188M,
  GhostNGram.check_neverHalts c1188M c1188S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1188t_closed)⟩
noncomputable def c1189M : Machine 4 := unpackMachine4 15621443217
noncomputable def c1189t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc3c0ff00efcc800e330c332ccc80c100c0c01c304f32
noncomputable def c1189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1189t⟩
theorem c1189t_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189t.values = true := by
  decide +kernel
noncomputable def c1189 : VerifiedNonhalting4 := ⟨c1189M,
  GhostNGram.check_neverHalts c1189M c1189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1189t_closed)⟩
noncomputable def c1190M : Machine 4 := unpackMachine4 15624643217
noncomputable def c1190tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333200cb0320cc80c100c000130070c1
noncomputable def c1190tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f300ccc3f30c003fcc800ec03b003
noncomputable def c1190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1190tl c1190tr
noncomputable def c1190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1190t⟩
theorem c1190tl_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190tl.values = true := by
  decide +kernel
theorem c1190tr_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190tr.values = true := by
  decide +kernel
theorem c1190t_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1190tl c1190tr (by decide +kernel) c1190tl_closed c1190tr_closed
noncomputable def c1190 : VerifiedNonhalting4 := ⟨c1190M,
  GhostNGram.check_neverHalts c1190M c1190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1190t_closed)⟩
noncomputable def c1191M : Machine 4 := unpackMachine4 15627843217
noncomputable def c1191tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc8332cccb0c100c0c010304032
noncomputable def c1191tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccc3f30f003003b00e000cc03
noncomputable def c1191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1191tl c1191tr
noncomputable def c1191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1191t⟩
theorem c1191tl_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191tl.values = true := by
  decide +kernel
theorem c1191tr_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191tr.values = true := by
  decide +kernel
theorem c1191t_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1191tl c1191tr (by decide +kernel) c1191tl_closed c1191tr_closed
noncomputable def c1191 : VerifiedNonhalting4 := ⟨c1191M,
  GhostNGram.check_neverHalts c1191M c1191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1191t_closed)⟩
noncomputable def c1192M : Machine 4 := unpackMachine4 15631043217
noncomputable def c1192t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30f03f000c00ec038cc33cc8332ccc80c100c0c01c307f32
noncomputable def c1192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1192t⟩
theorem c1192t_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192t.values = true := by
  decide +kernel
noncomputable def c1192 : VerifiedNonhalting4 := ⟨c1192M,
  GhostNGram.check_neverHalts c1192M c1192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1192t_closed)⟩
noncomputable def c1193M : Machine 4 := unpackMachine4 15637459217
noncomputable def c1193tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0334c0cd00037000d003373001003073030000c030300000700c1
noncomputable def c1193tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc30cc03f3000c30030c30cc00e0000f0332c00c8033230ccb0003
noncomputable def c1193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1193tl c1193tr
noncomputable def c1193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c1193t⟩
theorem c1193tl_closed : every (GhostNGram.checkLocal c1193M c1193S 2) c1193tl.values = true := by
  decide +kernel
theorem c1193tr_closed : every (GhostNGram.checkLocal c1193M c1193S 2) c1193tr.values = true := by
  decide +kernel
theorem c1193t_closed : every (GhostNGram.checkLocal c1193M c1193S 2) c1193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1193tl c1193tr (by decide +kernel) c1193tl_closed c1193tr_closed
noncomputable def c1193 : VerifiedNonhalting4 := ⟨c1193M,
  GhostNGram.check_neverHalts c1193M c1193S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1193t_closed)⟩
noncomputable def c1194M : Machine 4 := unpackMachine4 15637467217
noncomputable def c1194t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300fc000e3003830c30030400cd000c03030cc0040332
noncomputable def c1194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1194t⟩
theorem c1194t_closed : every (GhostNGram.checkLocal c1194M c1194S 2) c1194t.values = true := by
  decide +kernel
noncomputable def c1194 : VerifiedNonhalting4 := ⟨c1194M,
  GhostNGram.check_neverHalts c1194M c1194S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1194t_closed)⟩
noncomputable def c1195M : Machine 4 := unpackMachine4 15637475217
noncomputable def c1195t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc03f00038c00e0c30c00c1003343001000c03030cc0040332
noncomputable def c1195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1195t⟩
theorem c1195t_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195t.values = true := by
  decide +kernel
noncomputable def c1195 : VerifiedNonhalting4 := ⟨c1195M,
  GhostNGram.check_neverHalts c1195M c1195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1195t_closed)⟩
noncomputable def c1196M : Machine 4 := unpackMachine4 15637491217
noncomputable def c1196tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330733010030730c100cc33001000c030300f0c33c01
noncomputable def c1196tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cfc3cc3300fccc3f33038c30e0033403323003830c3
noncomputable def c1196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212161) c1196tl c1196tr
noncomputable def c1196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c1196t⟩
theorem c1196tl_closed : every (GhostNGram.checkLocal c1196M c1196S 2) c1196tl.values = true := by
  decide +kernel
theorem c1196tr_closed : every (GhostNGram.checkLocal c1196M c1196S 2) c1196tr.values = true := by
  decide +kernel
theorem c1196t_closed : every (GhostNGram.checkLocal c1196M c1196S 2) c1196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212161) c1196tl c1196tr (by decide +kernel) c1196tl_closed c1196tr_closed
noncomputable def c1196 : VerifiedNonhalting4 := ⟨c1196M,
  GhostNGram.check_neverHalts c1196M c1196S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1196t_closed)⟩
noncomputable def c1197M : Machine 4 := unpackMachine4 15637499217
noncomputable def c1197tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x18ab8804ea480002010000000c8040005a03201000f6962aa00751258ab00000000060000056d0180000e0262aa00754a58ab0
noncomputable def c1197tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x14c4d6d29615312494a5854c4ca529615313694a5854c4800496100012c55c74003cb15b293a938ada5054c48092961
noncomputable def c1197tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 20010781) c1197tll c1197tlr
noncomputable def c1197trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d4000123cea64a52c263a99694b09807556d2c2601d40013098ea60092c2600010190e0800055c438200018ada078ea61252c26
noncomputable def c1197trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xea65a584d73a98026135cea612584d73a99296135c075131563b000e000d44c003da03513000f8ab944c0754b1563b
noncomputable def c1197tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31497979023) c1197trl c1197trr
noncomputable def c1197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c1197tl c1197tr
noncomputable def c1197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 5 0x2d2c4a5824b0026315b4b15262b5b4ad294a5224a4024ab6862ae0009680c0018000), (unpackWindows 4 3 5 0x3a9803a80038000), c1197t⟩
theorem c1197tll_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197tll.values = true := by
  decide +kernel
theorem c1197tlr_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197tlr.values = true := by
  decide +kernel
theorem c1197tl_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 20010781) c1197tll c1197tlr (by decide +kernel) c1197tll_closed c1197tlr_closed
theorem c1197trl_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197trl.values = true := by
  decide +kernel
theorem c1197trr_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197trr.values = true := by
  decide +kernel
theorem c1197tr_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31497979023) c1197trl c1197trr (by decide +kernel) c1197trl_closed c1197trr_closed
theorem c1197t_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c1197tl c1197tr (by decide +kernel) c1197tl_closed c1197tr_closed
noncomputable def c1197 : VerifiedNonhalting4 := ⟨c1197M,
  GhostNGram.check_neverHalts c1197M c1197S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1197t_closed)⟩
noncomputable def c1198M : Machine 4 := unpackMachine4 15637507217
noncomputable def c1198t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03f00cc8c00e0c30c00c1000c03030cc00400cd
noncomputable def c1198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1198t⟩
theorem c1198t_closed : every (GhostNGram.checkLocal c1198M c1198S 2) c1198t.values = true := by
  decide +kernel
noncomputable def c1198 : VerifiedNonhalting4 := ⟨c1198M,
  GhostNGram.check_neverHalts c1198M c1198S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1198t_closed)⟩
noncomputable def c1199M : Machine 4 := unpackMachine4 15637515217
noncomputable def c1199t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcc03f0030cc00e00c0c30c300cc800c1003343001000c03030cc004000e
noncomputable def c1199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1199t⟩
theorem c1199t_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199t.values = true := by
  decide +kernel
noncomputable def c1199 : VerifiedNonhalting4 := ⟨c1199M,
  GhostNGram.check_neverHalts c1199M c1199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1199t_closed)⟩
noncomputable def c1200M : Machine 4 := unpackMachine4 15637579217
noncomputable def c1200tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3303dcf0f400c100f0433c1cc0073c01000c03030030c33f01
noncomputable def c1200tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc3f303fc30c30cf0cc03f30038cc0e303f4033203cc80f0e
noncomputable def c1200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c1200tl c1200tr
noncomputable def c1200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c1200t⟩
theorem c1200tl_closed : every (GhostNGram.checkLocal c1200M c1200S 2) c1200tl.values = true := by
  decide +kernel
theorem c1200tr_closed : every (GhostNGram.checkLocal c1200M c1200S 2) c1200tr.values = true := by
  decide +kernel
theorem c1200t_closed : every (GhostNGram.checkLocal c1200M c1200S 2) c1200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c1200tl c1200tr (by decide +kernel) c1200tl_closed c1200tr_closed
noncomputable def c1200 : VerifiedNonhalting4 := ⟨c1200M,
  GhostNGram.check_neverHalts c1200M c1200S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1200t_closed)⟩
noncomputable def c1201M : Machine 4 := unpackMachine4 15637595217
noncomputable def c1201t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300fc00ff3003830c300f0c303d003f73001000c03030003040332
noncomputable def c1201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1201t⟩
theorem c1201t_closed : every (GhostNGram.checkLocal c1201M c1201S 2) c1201t.values = true := by
  decide +kernel
noncomputable def c1201 : VerifiedNonhalting4 := ⟨c1201M,
  GhostNGram.check_neverHalts c1201M c1201S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1201t_closed)⟩
noncomputable def c1202M : Machine 4 := unpackMachine4 15640643217
noncomputable def c1202tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4210000100c00049c438200004a49c780760004a2e00014938804003809493100000000600ec580002010000000c8040000064382
noncomputable def c1202tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x19060004853000f493984c076129283b3b20025192e0c800006138310000100d906000040301d8000163c0038003613
noncomputable def c1202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1684700922883) c1202tl c1202tr
noncomputable def c1202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x4a1292a49c00100018000), (unpackWindows 9 3 5 0x41903b20c8300764188621084200038000), c1202t⟩
theorem c1202tl_closed : every (GhostNGram.checkLocal c1202M c1202S 2) c1202tl.values = true := by
  decide +kernel
theorem c1202tr_closed : every (GhostNGram.checkLocal c1202M c1202S 2) c1202tr.values = true := by
  decide +kernel
theorem c1202t_closed : every (GhostNGram.checkLocal c1202M c1202S 2) c1202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1684700922883) c1202tl c1202tr (by decide +kernel) c1202tl_closed c1202tr_closed
noncomputable def c1202 : VerifiedNonhalting4 := ⟨c1202M,
  GhostNGram.check_neverHalts c1202M c1202S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1202t_closed)⟩
noncomputable def c1203M : Machine 4 := unpackMachine4 15643843217
noncomputable def c1203tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc8c32f0c8332c30403200c0c010307032
noncomputable def c1203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ffc03330fcc3000f003fcc800ec038c03
noncomputable def c1203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1203tl c1203tr
noncomputable def c1203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1203t⟩
theorem c1203tl_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203tl.values = true := by
  decide +kernel
theorem c1203tr_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203tr.values = true := by
  decide +kernel
theorem c1203t_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1203tl c1203tr (by decide +kernel) c1203tl_closed c1203tr_closed
noncomputable def c1203 : VerifiedNonhalting4 := ⟨c1203M,
  GhostNGram.check_neverHalts c1203M c1203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1203t_closed)⟩
noncomputable def c1204M : Machine 4 := unpackMachine4 15647043217
noncomputable def c1204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccb3323ccb0c100c0c010304332
noncomputable def c1204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccc3f30cc03c038003c00fc03
noncomputable def c1204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1204tl c1204tr
noncomputable def c1204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1204t⟩
theorem c1204tl_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204tl.values = true := by
  decide +kernel
theorem c1204tr_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204tr.values = true := by
  decide +kernel
theorem c1204t_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1204tl c1204tr (by decide +kernel) c1204tl_closed c1204tr_closed
noncomputable def c1204 : VerifiedNonhalting4 := ⟨c1204M,
  GhostNGram.check_neverHalts c1204M c1204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1204t_closed)⟩
noncomputable def c1205M : Machine 4 := unpackMachine4 15653467217
noncomputable def c1205t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fccc3f30c03e3ccbf32c0f833203370cd030403030c0c01c307332
noncomputable def c1205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1205t⟩
theorem c1205t_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205t.values = true := by
  decide +kernel
noncomputable def c1205 : VerifiedNonhalting4 := ⟨c1205M,
  GhostNGram.check_neverHalts c1205M c1205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1205t_closed)⟩
noncomputable def c1206M : Machine 4 := unpackMachine4 15653491217
noncomputable def c1206tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33073cc1003073ff0cc00730c1cf3c03f30cc3c00330000c330300ccc333f0
noncomputable def c1206tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30cfccf3f0f30ccf3e0c30cc03f300f8cfcd00cc80ccdcff04c0cd30f34c33e
noncomputable def c1206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209857) c1206tl c1206tr
noncomputable def c1206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1206t⟩
theorem c1206tl_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206tl.values = true := by
  decide +kernel
theorem c1206tr_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206tr.values = true := by
  decide +kernel
theorem c1206t_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209857) c1206tl c1206tr (by decide +kernel) c1206tl_closed c1206tr_closed
noncomputable def c1206 : VerifiedNonhalting4 := ⟨c1206M,
  GhostNGram.check_neverHalts c1206M c1206S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1206t_closed)⟩
noncomputable def c1207M : Machine 4 := unpackMachine4 15653547217
noncomputable def c1207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfd30040c100c0c30f0c30c1
noncomputable def c1207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ffc3e330fcc300fb03eccc8f32fcc8c3e
noncomputable def c1207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1207tl c1207tr
noncomputable def c1207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1207t⟩
theorem c1207tl_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207tl.values = true := by
  decide +kernel
theorem c1207tr_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207tr.values = true := by
  decide +kernel
theorem c1207t_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1207tl c1207tr (by decide +kernel) c1207tl_closed c1207tr_closed
noncomputable def c1207 : VerifiedNonhalting4 := ⟨c1207M,
  GhostNGram.check_neverHalts c1207M c1207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1207t_closed)⟩
noncomputable def c1208M : Machine 4 := unpackMachine4 15656643217
noncomputable def c1208t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc3c0ff03efcc803e330c332ccc80c100c0c01c304f32
noncomputable def c1208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1208t⟩
theorem c1208t_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208t.values = true := by
  decide +kernel
noncomputable def c1208 : VerifiedNonhalting4 := ⟨c1208M,
  GhostNGram.check_neverHalts c1208M c1208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1208t_closed)⟩
noncomputable def c1209M : Machine 4 := unpackMachine4 15659843217
noncomputable def c1209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc8332cccb0c100c0c010304c32
noncomputable def c1209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccc3f30f00300fb03e000fc03
noncomputable def c1209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1209tl c1209tr
noncomputable def c1209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1209t⟩
theorem c1209tl_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209tl.values = true := by
  decide +kernel
theorem c1209tr_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209tr.values = true := by
  decide +kernel
theorem c1209t_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1209tl c1209tr (by decide +kernel) c1209tl_closed c1209tr_closed
noncomputable def c1209 : VerifiedNonhalting4 := ⟨c1209M,
  GhostNGram.check_neverHalts c1209M c1209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1209t_closed)⟩
noncomputable def c1210M : Machine 4 := unpackMachine4 15663043217
noncomputable def c1210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fccc3f30f003c0f8003300ff32ccc8f32c30403030040c10cc803e
noncomputable def c1210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1210t⟩
theorem c1210t_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210t.values = true := by
  decide +kernel
noncomputable def c1210 : VerifiedNonhalting4 := ⟨c1210M,
  GhostNGram.check_neverHalts c1210M c1210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1210t_closed)⟩
noncomputable def c1211M : Machine 4 := unpackMachine4 15669459217
noncomputable def c1211tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303cd30f3700cd0003400cd00f3730010030730f0000c030f00000700c1
noncomputable def c1211tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc30cc03f3000c30030c30cc03e0000f0332c00c8033230ccb0003
noncomputable def c1211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1211tl c1211tr
noncomputable def c1211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c1211t⟩
theorem c1211tl_closed : every (GhostNGram.checkLocal c1211M c1211S 2) c1211tl.values = true := by
  decide +kernel
theorem c1211tr_closed : every (GhostNGram.checkLocal c1211M c1211S 2) c1211tr.values = true := by
  decide +kernel
theorem c1211t_closed : every (GhostNGram.checkLocal c1211M c1211S 2) c1211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1211tl c1211tr (by decide +kernel) c1211tl_closed c1211tr_closed
noncomputable def c1211 : VerifiedNonhalting4 := ⟨c1211M,
  GhostNGram.check_neverHalts c1211M c1211S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1211t_closed)⟩
noncomputable def c1212M : Machine 4 := unpackMachine4 15669467217
noncomputable def c1212tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x60d2db6db4581834b49b6d1601ce2d26db4581834b11b6d16060d2d149b4580738b4526d1601ce2c46db4581834b0046d1600000048c9454000004a3251500001d14a374e00000000003000000117970c0000070048dd3838b61b2494540738b0046d160
noncomputable def c1212tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1834b49b2582560d2c46c96094738b11b258250000048dd507400007970c401000023251100400004a37541d1ce2c00001004b60d6db2518000739b6c94600b60d49b251802d83446c9460001ce11b251800073926c9460000000000c401
noncomputable def c1212tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 127042678346080) c1212tlll c1212tllr
noncomputable def c1212tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x1ce2d14a36094738b0048d82560d2d14a36094738b6db6d8251ce2d26db6095834b6db6d82560d2c01236094738b11b6d8251ce2d149b6095834b11b6d8251ce2c011b6095834b6db258251ce2db6c96095834b0046d82560d2d149b6095834b49b6d825
noncomputable def c1212tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0xe2d80046db2600000945e5c78d2d80046db260000170c41c08738b249452610000000c41c080000251107020001db25178e401ce6db4602d38b61b25150d401ce49b4602d0073846d180b4b60d49b4602d2d835b6d180b4738b2517985d
noncomputable def c1212tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 200167247863853) c1212tlrl c1212tlrr
noncomputable def c1212tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 127042074073125) c1212tll c1212tlr
noncomputable def c1212trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x1ce81149b251873a00046c94660d81149b2518b6146db249462d85046c92518b61449b2494660d80011b251801ce0001232e34b61b6db6c98e2d86db6db2634b6126db6c98e2d84526db2634b6046db6c98e2d811b6db2638b6126db6c9801ce2514a32e
noncomputable def c1212trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0xe2d811b6db6e38b61149b6db8d2d811b6db6e38b60011b6db8e2d825149b6e34b60011b6db8d2d84526db6e38b6000046db873a06db6c94634b6000046db873a049b6c9461ce8046db2519836049b6c94660d81b6db2518d2d825149b6e
noncomputable def c1212trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 425923614001478) c1212trll c1212trlr
noncomputable def c1212trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x70000ce130073800002c3c01ce45e5cb0f34b6094526e38d2d800011b8e38b6000046e38e2d825149b8e38b61b25135e800144528c97638b60925135e8e2d86db6db6e38b6126db6db8d2d86db6db6e00050012325d8e2d88c944d7a
noncomputable def c1212trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1ce4a324b470073848c92d1cb60d4a324b4700739b6c92d1c01ce49b24b472d835b6c92d1cb60d12324b470073846c92d1c01ce6c924b472d83446c92d1c00078c944e130001c9251384c00076c944e132d835b2492d1cb60d49b24b47
noncomputable def c1212trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 32102206995) c1212trrl c1212trrr
noncomputable def c1212tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 231826391489390) c1212trl c1212trr
noncomputable def c1212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 231826314943270) c1212tl c1212tr
noncomputable def c1212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 23 3 6 0x114a30048c945e6db6d26db11b6d149b0046d17972514a32516c94492514a32448c96db2526c911b25b24900011e5c30000c0000), (unpackWindows 7 3 6 0xe2d800738b60d1ce2d834b0001c0000), c1212t⟩
theorem c1212tlll_closed : every (GhostNGram.checkLocal c1212M c1212S 2) c1212tlll.values = true := by
  decide +kernel
theorem c1212tllr_closed : every (GhostNGram.checkLocal c1212M c1212S 2) c1212tllr.values = true := by
  decide +kernel
theorem c1212tll_closed : every (GhostNGram.checkLocal c1212M c1212S 2) c1212tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 127042678346080) c1212tlll c1212tllr (by decide +kernel) c1212tlll_closed c1212tllr_closed
theorem c1212tlrl_closed : every (GhostNGram.checkLocal c1212M c1212S 2) c1212tlrl.values = true := by
  decide +kernel
theorem c1212tlrr_closed : every (GhostNGram.checkLocal c1212M c1212S 2) c1212tlrr.values = true := by
  decide +kernel
theorem c1212tlr_closed : every (GhostNGram.checkLocal c1212M c1212S 2) c1212tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 200167247863853) c1212tlrl c1212tlrr (by decide +kernel) c1212tlrl_closed c1212tlrr_closed
theorem c1212tl_closed : every (GhostNGram.checkLocal c1212M c1212S 2) c1212tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 127042074073125) c1212tll c1212tlr (by decide +kernel) c1212tll_closed c1212tlr_closed
theorem c1212trll_closed : every (GhostNGram.checkLocal c1212M c1212S 2) c1212trll.values = true := by
  decide +kernel
theorem c1212trlr_closed : every (GhostNGram.checkLocal c1212M c1212S 2) c1212trlr.values = true := by
  decide +kernel
theorem c1212trl_closed : every (GhostNGram.checkLocal c1212M c1212S 2) c1212trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 425923614001478) c1212trll c1212trlr (by decide +kernel) c1212trll_closed c1212trlr_closed
theorem c1212trrl_closed : every (GhostNGram.checkLocal c1212M c1212S 2) c1212trrl.values = true := by
  decide +kernel
theorem c1212trrr_closed : every (GhostNGram.checkLocal c1212M c1212S 2) c1212trrr.values = true := by
  decide +kernel
theorem c1212trr_closed : every (GhostNGram.checkLocal c1212M c1212S 2) c1212trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 32102206995) c1212trrl c1212trrr (by decide +kernel) c1212trrl_closed c1212trrr_closed
theorem c1212tr_closed : every (GhostNGram.checkLocal c1212M c1212S 2) c1212tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 231826391489390) c1212trl c1212trr (by decide +kernel) c1212trl_closed c1212trr_closed
theorem c1212t_closed : every (GhostNGram.checkLocal c1212M c1212S 2) c1212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 231826314943270) c1212tl c1212tr (by decide +kernel) c1212tl_closed c1212tr_closed
noncomputable def c1212 : VerifiedNonhalting4 := ⟨c1212M,
  GhostNGram.check_neverHalts c1212M c1212S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1212t_closed)⟩
noncomputable def c1213M : Machine 4 := unpackMachine4 15669475217
noncomputable def c1213tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3cd00cc8300d00f3703cdcc00400c1000c030f0cc3c300c1
noncomputable def c1213tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03ff30c3300fc00ffc000cc00330cc8c03e0000c30c3
noncomputable def c1213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c1213tl c1213tr
noncomputable def c1213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c1213t⟩
theorem c1213tl_closed : every (GhostNGram.checkLocal c1213M c1213S 2) c1213tl.values = true := by
  decide +kernel
theorem c1213tr_closed : every (GhostNGram.checkLocal c1213M c1213S 2) c1213tr.values = true := by
  decide +kernel
theorem c1213t_closed : every (GhostNGram.checkLocal c1213M c1213S 2) c1213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c1213tl c1213tr (by decide +kernel) c1213tl_closed c1213tr_closed
noncomputable def c1213 : VerifiedNonhalting4 := ⟨c1213M,
  GhostNGram.check_neverHalts c1213M c1213S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1213t_closed)⟩
noncomputable def c1214M : Machine 4 := unpackMachine4 15669491217
noncomputable def c1214t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33cfc3cc3300fccf3e00cc8c03e0c30f33c1003040cc10f3c0003003cc030f0cc00403cd
noncomputable def c1214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c1214t⟩
theorem c1214t_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214t.values = true := by
  decide +kernel
noncomputable def c1214 : VerifiedNonhalting4 := ⟨c1214M,
  GhostNGram.check_neverHalts c1214M c1214S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1214t_closed)⟩
noncomputable def c1215M : Machine 4 := unpackMachine4 15669499217
noncomputable def c1215tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xcb1c024b4b400013b581d3b1c024b4b4000000320100000000600003809dab03b16000080400076b0201
noncomputable def c1215tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1f32d5b2c80760004eae000f2d5b2c800000643823e58496ace7396125ab39639600125d40005604382
noncomputable def c1215tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31694629689) c1215tll c1215tlr
noncomputable def c1215trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe000d84c076000058f639c000184dcc40000403ce732d5b2c908400004036210000100dce60000403
noncomputable def c1215trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xce580249daf39c925a65b3e580249dac07c925a65b01d84ed5d0f2c7000474b3b1c027575cf9c925a65b
noncomputable def c1215tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1063978515) c1215trl c1215trr
noncomputable def c1215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1072881298610) c1215tl c1215tr
noncomputable def c1215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x13a49689da8092ed6000100018000), (unpackWindows 15 3 5 0x19ce4f9c80f9639d9638ec7672c3e58e7300763988621084200038000), c1215t⟩
theorem c1215tll_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tll.values = true := by
  decide +kernel
theorem c1215tlr_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tlr.values = true := by
  decide +kernel
theorem c1215tl_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31694629689) c1215tll c1215tlr (by decide +kernel) c1215tll_closed c1215tlr_closed
theorem c1215trl_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215trl.values = true := by
  decide +kernel
theorem c1215trr_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215trr.values = true := by
  decide +kernel
theorem c1215tr_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1063978515) c1215trl c1215trr (by decide +kernel) c1215trl_closed c1215trr_closed
theorem c1215t_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1072881298610) c1215tl c1215tr (by decide +kernel) c1215tl_closed c1215tr_closed
noncomputable def c1215 : VerifiedNonhalting4 := ⟨c1215M,
  GhostNGram.check_neverHalts c1215M c1215S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1215t_closed)⟩
noncomputable def c1216M : Machine 4 := unpackMachine4 15669507217
noncomputable def c1216t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc03f303fc30c303cc8c03e0cf0f300d00f373001000c030f0003040332
noncomputable def c1216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1216t⟩
theorem c1216t_closed : every (GhostNGram.checkLocal c1216M c1216S 2) c1216t.values = true := by
  decide +kernel
noncomputable def c1216 : VerifiedNonhalting4 := ⟨c1216M,
  GhostNGram.check_neverHalts c1216M c1216S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1216t_closed)⟩
noncomputable def c1217M : Machine 4 := unpackMachine4 15669515217
noncomputable def c1217tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cd00cc803c10c037300d0c0073001000c000f00c3c000c1
noncomputable def c1217tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303fc003f300fc00ff0c30c03c3000f8c03e03c0c33c3
noncomputable def c1217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c1217tl c1217tr
noncomputable def c1217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1217t⟩
theorem c1217tl_closed : every (GhostNGram.checkLocal c1217M c1217S 2) c1217tl.values = true := by
  decide +kernel
theorem c1217tr_closed : every (GhostNGram.checkLocal c1217M c1217S 2) c1217tr.values = true := by
  decide +kernel
theorem c1217t_closed : every (GhostNGram.checkLocal c1217M c1217S 2) c1217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c1217tl c1217tr (by decide +kernel) c1217tl_closed c1217tr_closed
noncomputable def c1217 : VerifiedNonhalting4 := ⟨c1217M,
  GhostNGram.check_neverHalts c1217M c1217S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1217t_closed)⟩
noncomputable def c1218M : Machine 4 := unpackMachine4 15669555217
noncomputable def c1218tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0307300100304f0f0000c030f0cc3c3f0f0
noncomputable def c1218tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cff433fdccff4c3fdfc0f403fdc0ff7c3fd
noncomputable def c1218tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c1218tll c1218tlr
noncomputable def c1218trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc000fc03e0000fc33200ccb033230cc8c03e
noncomputable def c1218trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3ff30ff3c3fcc03ffc00c30c3cc30c30ff
noncomputable def c1218tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245763) c1218trl c1218trr
noncomputable def c1218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c1218tl c1218tr
noncomputable def c1218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1218t⟩
theorem c1218tll_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218tll.values = true := by
  decide +kernel
theorem c1218tlr_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218tlr.values = true := by
  decide +kernel
theorem c1218tl_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c1218tll c1218tlr (by decide +kernel) c1218tll_closed c1218tlr_closed
theorem c1218trl_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218trl.values = true := by
  decide +kernel
theorem c1218trr_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218trr.values = true := by
  decide +kernel
theorem c1218tr_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245763) c1218trl c1218trr (by decide +kernel) c1218trl_closed c1218trr_closed
theorem c1218t_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c1218tl c1218tr (by decide +kernel) c1218tl_closed c1218tr_closed
noncomputable def c1218 : VerifiedNonhalting4 := ⟨c1218M,
  GhostNGram.check_neverHalts c1218M c1218S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1218t_closed)⟩
noncomputable def c1219M : Machine 4 := unpackMachine4 15669579217
noncomputable def c1219tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333c10030403c10cf043cf0000c030f0033c33001
noncomputable def c1219tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fdcc3f4ccfdcf3f73f3d0ff073fc1cc0f4c0fd
noncomputable def c1219tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c1219tll c1219tlr
noncomputable def c1219trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c3300f80f3e33cf80332ccff4cffdcfff40f32
noncomputable def c1219trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffcccff30ffccf3f0cf0c3fc3300fcc0ff
noncomputable def c1219tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15555) c1219trl c1219trr
noncomputable def c1219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c1219tl c1219tr
noncomputable def c1219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1219t⟩
theorem c1219tll_closed : every (GhostNGram.checkLocal c1219M c1219S 2) c1219tll.values = true := by
  decide +kernel
theorem c1219tlr_closed : every (GhostNGram.checkLocal c1219M c1219S 2) c1219tlr.values = true := by
  decide +kernel
theorem c1219tl_closed : every (GhostNGram.checkLocal c1219M c1219S 2) c1219tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c1219tll c1219tlr (by decide +kernel) c1219tll_closed c1219tlr_closed
theorem c1219trl_closed : every (GhostNGram.checkLocal c1219M c1219S 2) c1219trl.values = true := by
  decide +kernel
theorem c1219trr_closed : every (GhostNGram.checkLocal c1219M c1219S 2) c1219trr.values = true := by
  decide +kernel
theorem c1219tr_closed : every (GhostNGram.checkLocal c1219M c1219S 2) c1219tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15555) c1219trl c1219trr (by decide +kernel) c1219trl_closed c1219trr_closed
theorem c1219t_closed : every (GhostNGram.checkLocal c1219M c1219S 2) c1219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c1219tl c1219tr (by decide +kernel) c1219tl_closed c1219tr_closed
noncomputable def c1219 : VerifiedNonhalting4 := ⟨c1219M,
  GhostNGram.check_neverHalts c1219M c1219S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1219t_closed)⟩
noncomputable def c1220M : Machine 4 := unpackMachine4 15669595217
noncomputable def c1220t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300fc03ff300f830c303f0c30fd00ff73001000c030f0003040332
noncomputable def c1220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1220t⟩
theorem c1220t_closed : every (GhostNGram.checkLocal c1220M c1220S 2) c1220t.values = true := by
  decide +kernel
noncomputable def c1220 : VerifiedNonhalting4 := ⟨c1220M,
  GhostNGram.check_neverHalts c1220M c1220S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1220t_closed)⟩
noncomputable def c1221M : Machine 4 := unpackMachine4 15672643217
noncomputable def c1221t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30cfc3cc3300fcc33e300f8033e0c30f3cc1033043cc10c3040030cc00400c1cc3040332
noncomputable def c1221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1221t⟩
theorem c1221t_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221t.values = true := by
  decide +kernel
noncomputable def c1221 : VerifiedNonhalting4 := ⟨c1221M,
  GhostNGram.check_neverHalts c1221M c1221S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1221t_closed)⟩
noncomputable def c1222M : Machine 4 := unpackMachine4 15679043217
noncomputable def c1222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ffcc300ff0c3c0f80c3330ff32ccc8f32c30403030040c10cc803e
noncomputable def c1222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1222t⟩
theorem c1222t_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222t.values = true := by
  decide +kernel
noncomputable def c1222 : VerifiedNonhalting4 := ⟨c1222M,
  GhostNGram.check_neverHalts c1222M c1222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1222t_closed)⟩
noncomputable def c1223M : Machine 4 := unpackMachine4 16898243217
noncomputable def c1223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30f03ff00c003c00ccc33cc8332cccb0c100c00c130cbf32
noncomputable def c1223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1223t⟩
theorem c1223t_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223t.values = true := by
  decide +kernel
noncomputable def c1223 : VerifiedNonhalting4 := ⟨c1223M,
  GhostNGram.check_neverHalts c1223M c1223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1223t_closed)⟩
noncomputable def c1224M : Machine 4 := unpackMachine4 20738251237
noncomputable def c1224t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f0f34332330c0cc00c0cf000300c1
noncomputable def c1224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1224t⟩
theorem c1224t_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224t.values = true := by
  decide +kernel
noncomputable def c1224 : VerifiedNonhalting4 := ⟨c1224M,
  GhostNGram.check_neverHalts c1224M c1224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1224t_closed)⟩
noncomputable def c1225M : Machine 4 := unpackMachine4 20738251257
noncomputable def c1225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f0f34332330c0c100c0cf0033000d
noncomputable def c1225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1225t⟩
theorem c1225t_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225t.values = true := by
  decide +kernel
noncomputable def c1225 : VerifiedNonhalting4 := ⟨c1225M,
  GhostNGram.check_neverHalts c1225M c1225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1225t_closed)⟩
noncomputable def c1226M : Machine 4 := unpackMachine4 20738251297
noncomputable def c1226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c103303cc03043f000c00f033c0ff0
noncomputable def c1226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03f0cc8cc33f0f03f
noncomputable def c1226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1226tl c1226tr
noncomputable def c1226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1226t⟩
theorem c1226tl_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226tl.values = true := by
  decide +kernel
theorem c1226tr_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226tr.values = true := by
  decide +kernel
theorem c1226t_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1226tl c1226tr (by decide +kernel) c1226tl_closed c1226tr_closed
noncomputable def c1226 : VerifiedNonhalting4 := ⟨c1226M,
  GhostNGram.check_neverHalts c1226M c1226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1226t_closed)⟩
noncomputable def c1227M : Machine 4 := unpackMachine4 20738251337
noncomputable def c1227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfc332330f03f03300c100c033033c03cd
noncomputable def c1227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1227t⟩
theorem c1227t_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227t.values = true := by
  decide +kernel
noncomputable def c1227 : VerifiedNonhalting4 := ⟨c1227M,
  GhostNGram.check_neverHalts c1227M c1227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1227t_closed)⟩
noncomputable def c1228M : Machine 4 := unpackMachine4 20738251377
noncomputable def c1228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fc332330c0c100c0cf003303cd
noncomputable def c1228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1228t⟩
theorem c1228t_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228t.values = true := by
  decide +kernel
noncomputable def c1228 : VerifiedNonhalting4 := ⟨c1228M,
  GhostNGram.check_neverHalts c1228M c1228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1228t_closed)⟩
noncomputable def c1229M : Machine 4 := unpackMachine4 20738251397
noncomputable def c1229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cd0cc83cc03043c10fc0ff000c00f033c00cc
noncomputable def c1229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff3f0c03f030ccc30f0f03f
noncomputable def c1229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c1229tl c1229tr
noncomputable def c1229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1229t⟩
theorem c1229tl_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229tl.values = true := by
  decide +kernel
theorem c1229tr_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229tr.values = true := by
  decide +kernel
theorem c1229t_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c1229tl c1229tr (by decide +kernel) c1229tl_closed c1229tr_closed
noncomputable def c1229 : VerifiedNonhalting4 := ⟨c1229M,
  GhostNGram.check_neverHalts c1229M c1229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1229t_closed)⟩
noncomputable def c1230M : Machine 4 := unpackMachine4 20738251437
noncomputable def c1230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c103370fc30f00fc0307cf000f3c3000c0c3033c303c
noncomputable def c1230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc3c0fff32ccc8f32330cfcdff343cd3337ccdcf34332
noncomputable def c1230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1230tl c1230tr
noncomputable def c1230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1230t⟩
theorem c1230tl_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230tl.values = true := by
  decide +kernel
theorem c1230tr_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230tr.values = true := by
  decide +kernel
theorem c1230t_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1230tl c1230tr (by decide +kernel) c1230tl_closed c1230tr_closed
noncomputable def c1230 : VerifiedNonhalting4 := ⟨c1230M,
  GhostNGram.check_neverHalts c1230M c1230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1230t_closed)⟩
noncomputable def c1231M : Machine 4 := unpackMachine4 20738251497
noncomputable def c1231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0cc8cc3c0fc0c100c0cf003f03cd
noncomputable def c1231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1231t⟩
theorem c1231t_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231t.values = true := by
  decide +kernel
noncomputable def c1231 : VerifiedNonhalting4 := ⟨c1231M,
  GhostNGram.check_neverHalts c1231M c1231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1231t_closed)⟩
noncomputable def c1232M : Machine 4 := unpackMachine4 20738251537
noncomputable def c1232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0ff0ff330c3cd0cc8fc303040fc0ff03f000c0cf03fc03c1
noncomputable def c1232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1232t⟩
theorem c1232t_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232t.values = true := by
  decide +kernel
noncomputable def c1232 : VerifiedNonhalting4 := ⟨c1232M,
  GhostNGram.check_neverHalts c1232M c1232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1232t_closed)⟩
noncomputable def c1233M : Machine 4 := unpackMachine4 20738251557
noncomputable def c1233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ff3f0c332330f03f0f043fc0304ff000c0cf003f03cd
noncomputable def c1233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1233t⟩
theorem c1233t_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233t.values = true := by
  decide +kernel
noncomputable def c1233 : VerifiedNonhalting4 := ⟨c1233M,
  GhostNGram.check_neverHalts c1233M c1233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1233t_closed)⟩
noncomputable def c1234M : Machine 4 := unpackMachine4 20738251577
noncomputable def c1234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccffcfff03f330cfc3c3fc33203043cd03f003033c0ff00ff03f2
noncomputable def c1234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1234t⟩
theorem c1234t_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234t.values = true := by
  decide +kernel
noncomputable def c1234 : VerifiedNonhalting4 := ⟨c1234M,
  GhostNGram.check_neverHalts c1234M c1234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1234t_closed)⟩
noncomputable def c1235M : Machine 4 := unpackMachine4 20738251597
noncomputable def c1235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd0ff00c10f04ff000c0cf00fc00fc
noncomputable def c1235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f330c3c33f0c0ff
noncomputable def c1235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1235tl c1235tr
noncomputable def c1235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1235t⟩
theorem c1235tl_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235tl.values = true := by
  decide +kernel
theorem c1235tr_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235tr.values = true := by
  decide +kernel
theorem c1235t_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1235tl c1235tr (by decide +kernel) c1235tl_closed c1235tr_closed
noncomputable def c1235 : VerifiedNonhalting4 := ⟨c1235M,
  GhostNGram.check_neverHalts c1235M c1235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1235t_closed)⟩
noncomputable def c1236M : Machine 4 := unpackMachine4 20738259217
noncomputable def c1236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf34fcd03370cd0f340c1c307cf000c0cf0000400d
noncomputable def c1236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30f03fc00cc03330cf32fcc833200cb032ccc8003
noncomputable def c1236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1236tl c1236tr
noncomputable def c1236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1236t⟩
theorem c1236tl_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236tl.values = true := by
  decide +kernel
theorem c1236tr_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236tr.values = true := by
  decide +kernel
theorem c1236t_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1236tl c1236tr (by decide +kernel) c1236tl_closed c1236tr_closed
noncomputable def c1236 : VerifiedNonhalting4 := ⟨c1236M,
  GhostNGram.check_neverHalts c1236M c1236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1236t_closed)⟩
noncomputable def c1237M : Machine 4 := unpackMachine4 20744667217
noncomputable def c1237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcd00c83cdcf34fcd03070c100c0cf0f3c000d
noncomputable def c1237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3c0ff003300ccc3033b0ceccc8f32fcc8003
noncomputable def c1237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1237tl c1237tr
noncomputable def c1237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1237t⟩
theorem c1237tl_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tl.values = true := by
  decide +kernel
theorem c1237tr_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tr.values = true := by
  decide +kernel
theorem c1237t_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1237tl c1237tr (by decide +kernel) c1237tl_closed c1237tr_closed
noncomputable def c1237 : VerifiedNonhalting4 := ⟨c1237M,
  GhostNGram.check_neverHalts c1237M c1237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1237t_closed)⟩
noncomputable def c1238M : Machine 4 := unpackMachine4 20747867217
noncomputable def c1238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x320ccb3cd3f37fcd03070c100c0cf0f3c03cd
noncomputable def c1238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3c0ff003300ccc3033b0ce3ccbf320038003
noncomputable def c1238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1238tl c1238tr
noncomputable def c1238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1238t⟩
theorem c1238tl_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tl.values = true := by
  decide +kernel
theorem c1238tr_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tr.values = true := by
  decide +kernel
theorem c1238t_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1238tl c1238tr (by decide +kernel) c1238tl_closed c1238tr_closed
noncomputable def c1238 : VerifiedNonhalting4 := ⟨c1238M,
  GhostNGram.check_neverHalts c1238M c1238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1238t_closed)⟩
noncomputable def c1239M : Machine 4 := unpackMachine4 20757467217
noncomputable def c1239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfc0ce330f03f03043cd00c033033c0332
noncomputable def c1239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1239t⟩
theorem c1239t_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239t.values = true := by
  decide +kernel
noncomputable def c1239 : VerifiedNonhalting4 := ⟨c1239M,
  GhostNGram.check_neverHalts c1239M c1239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1239t_closed)⟩
noncomputable def c1240M : Machine 4 := unpackMachine4 20760667217
noncomputable def c1240tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03fc0cf000c00f0c3c3cf0
noncomputable def c1240tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304f01fc04301c004c01f007301
noncomputable def c1240tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c1240tlll c1240tllr
noncomputable def c1240tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdc034c0df037fc10f073c13f0400d
noncomputable def c1240tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccbc320ccb0323f37fcd00c8c32
noncomputable def c1240tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1240tlrl c1240tlrr
noncomputable def c1240tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1240tll c1240tlr
noncomputable def c1240trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0e0c3b30e3c38c0efcc800ec03bc0e
noncomputable def c1240trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc03f00c003c3383cecf3b003
noncomputable def c1240trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1240trll c1240trlr
noncomputable def c1240trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3f30c3c3cf0f0c33c0ff03030ccc3
noncomputable def c1240trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff33f00ff03f0cfc0ff
noncomputable def c1240trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16323) c1240trrl c1240trrr
noncomputable def c1240tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13059) c1240trl c1240trr
noncomputable def c1240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1240tl c1240tr
noncomputable def c1240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1240t⟩
theorem c1240tlll_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240tlll.values = true := by
  decide +kernel
theorem c1240tllr_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240tllr.values = true := by
  decide +kernel
theorem c1240tll_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c1240tlll c1240tllr (by decide +kernel) c1240tlll_closed c1240tllr_closed
theorem c1240tlrl_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240tlrl.values = true := by
  decide +kernel
theorem c1240tlrr_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240tlrr.values = true := by
  decide +kernel
theorem c1240tlr_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1240tlrl c1240tlrr (by decide +kernel) c1240tlrl_closed c1240tlrr_closed
theorem c1240tl_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1240tll c1240tlr (by decide +kernel) c1240tll_closed c1240tlr_closed
theorem c1240trll_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240trll.values = true := by
  decide +kernel
theorem c1240trlr_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240trlr.values = true := by
  decide +kernel
theorem c1240trl_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1240trll c1240trlr (by decide +kernel) c1240trll_closed c1240trlr_closed
theorem c1240trrl_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240trrl.values = true := by
  decide +kernel
theorem c1240trrr_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240trrr.values = true := by
  decide +kernel
theorem c1240trr_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16323) c1240trrl c1240trrr (by decide +kernel) c1240trrl_closed c1240trrr_closed
theorem c1240tr_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13059) c1240trl c1240trr (by decide +kernel) c1240trl_closed c1240trr_closed
theorem c1240t_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1240tl c1240tr (by decide +kernel) c1240tl_closed c1240tr_closed
noncomputable def c1240 : VerifiedNonhalting4 := ⟨c1240M,
  GhostNGram.check_neverHalts c1240M c1240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1240t_closed)⟩
noncomputable def c1241M : Machine 4 := unpackMachine4 20767067217
noncomputable def c1241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce0f383c10f343320fc0ff000c00f033c00c1
noncomputable def c1241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff3f0c03f030ccc30f0f03f
noncomputable def c1241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c1241tl c1241tr
noncomputable def c1241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1241t⟩
theorem c1241tl_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241tl.values = true := by
  decide +kernel
theorem c1241tr_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241tr.values = true := by
  decide +kernel
theorem c1241t_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c1241tl c1241tr (by decide +kernel) c1241tl_closed c1241tr_closed
noncomputable def c1241 : VerifiedNonhalting4 := ⟨c1241M,
  GhostNGram.check_neverHalts c1241M c1241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1241t_closed)⟩
noncomputable def c1242M : Machine 4 := unpackMachine4 20776667217
noncomputable def c1242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcdc0c83cdcf34fcd03070c100c0cf0f3c0c0d
noncomputable def c1242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3c0ff003300ccc303fb0feccc8f32fcc8003
noncomputable def c1242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1242tl c1242tr
noncomputable def c1242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1242t⟩
theorem c1242tl_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242tl.values = true := by
  decide +kernel
theorem c1242tr_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242tr.values = true := by
  decide +kernel
theorem c1242t_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1242tl c1242tr (by decide +kernel) c1242tl_closed c1242tr_closed
noncomputable def c1242 : VerifiedNonhalting4 := ⟨c1242M,
  GhostNGram.check_neverHalts c1242M c1242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1242t_closed)⟩
noncomputable def c1243M : Machine 4 := unpackMachine4 20779867217
noncomputable def c1243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320ccb3cd3f37fcd03070c100c0cf0f3c03cd
noncomputable def c1243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3c0ff003f00ccc303fb0fe3ccbf3230f8003
noncomputable def c1243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1243tl c1243tr
noncomputable def c1243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1243t⟩
theorem c1243tl_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tl.values = true := by
  decide +kernel
theorem c1243tr_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tr.values = true := by
  decide +kernel
theorem c1243t_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1243tl c1243tr (by decide +kernel) c1243tl_closed c1243tr_closed
noncomputable def c1243 : VerifiedNonhalting4 := ⟨c1243M,
  GhostNGram.check_neverHalts c1243M c1243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1243t_closed)⟩
noncomputable def c1244M : Machine 4 := unpackMachine4 20789467217
noncomputable def c1244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0ff0ff330c0fe0ff8fc30f340c10f043f000c0cf03fc0332
noncomputable def c1244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1244t⟩
theorem c1244t_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244t.values = true := by
  decide +kernel
noncomputable def c1244 : VerifiedNonhalting4 := ⟨c1244M,
  GhostNGram.check_neverHalts c1244M c1244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1244t_closed)⟩
noncomputable def c1245M : Machine 4 := unpackMachine4 20799067217
noncomputable def c1245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfe0f043cd0cc8ff000c0cf00fc00c1
noncomputable def c1245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f330c3c33f0c0ff
noncomputable def c1245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1245tl c1245tr
noncomputable def c1245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1245t⟩
theorem c1245tl_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245tl.values = true := by
  decide +kernel
theorem c1245tr_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245tr.values = true := by
  decide +kernel
theorem c1245t_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1245tl c1245tr (by decide +kernel) c1245tl_closed c1245tr_closed
noncomputable def c1245 : VerifiedNonhalting4 := ⟨c1245M,
  GhostNGram.check_neverHalts c1245M c1245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1245t_closed)⟩
noncomputable def c1246M : Machine 4 := unpackMachine4 20738275217
noncomputable def c1246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffc0fccc33f0c0ff0f340c10f043f000c0cf03fc0332
noncomputable def c1246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1246t⟩
theorem c1246t_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246t.values = true := by
  decide +kernel
noncomputable def c1246 : VerifiedNonhalting4 := ⟨c1246M,
  GhostNGram.check_neverHalts c1246M c1246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1246t_closed)⟩
noncomputable def c1247M : Machine 4 := unpackMachine4 20738291217
noncomputable def c1247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcfff03f330cfc3ccfc0c10f34cf000c03303fc0332
noncomputable def c1247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1247t⟩
theorem c1247t_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247t.values = true := by
  decide +kernel
noncomputable def c1247 : VerifiedNonhalting4 := ⟨c1247M,
  GhostNGram.check_neverHalts c1247M c1247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1247t_closed)⟩
noncomputable def c1248M : Machine 4 := unpackMachine4 20757499217
noncomputable def c1248tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c800c10ff0403cd30fc0cff0000c00c300c3c00f01
noncomputable def c1248tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3ffccc3fc03ff03ff30f0ccfc303c383f030c30cc03f
noncomputable def c1248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1248tl c1248tr
noncomputable def c1248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fcc00), (unpackWindows 3 3 2 0x3300), c1248t⟩
theorem c1248tl_closed : every (GhostNGram.checkLocal c1248M c1248S 2) c1248tl.values = true := by
  decide +kernel
theorem c1248tr_closed : every (GhostNGram.checkLocal c1248M c1248S 2) c1248tr.values = true := by
  decide +kernel
theorem c1248t_closed : every (GhostNGram.checkLocal c1248M c1248S 2) c1248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1248tl c1248tr (by decide +kernel) c1248tl_closed c1248tr_closed
noncomputable def c1248 : VerifiedNonhalting4 := ⟨c1248M,
  GhostNGram.check_neverHalts c1248M c1248S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1248t_closed)⟩
noncomputable def c1249M : Machine 4 := unpackMachine4 20767099217
noncomputable def c1249tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0103fc0cff00ffc0c3f0000c030f000fc033f0
noncomputable def c1249tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0300cc80f3203c380fcd03f043fc100f340c32
noncomputable def c1249tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1249tll c1249tlr
noncomputable def c1249trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03f03f0ccfc30ff0cc3c30fc0c30c300f0c33c3
noncomputable def c1249trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffc0fffc3fff03ffc03fcc0ff00ffcc3ff
noncomputable def c1249tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 255) c1249trl c1249trr
noncomputable def c1249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3843) c1249tl c1249tr
noncomputable def c1249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c1249t⟩
theorem c1249tll_closed : every (GhostNGram.checkLocal c1249M c1249S 2) c1249tll.values = true := by
  decide +kernel
theorem c1249tlr_closed : every (GhostNGram.checkLocal c1249M c1249S 2) c1249tlr.values = true := by
  decide +kernel
theorem c1249tl_closed : every (GhostNGram.checkLocal c1249M c1249S 2) c1249tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1249tll c1249tlr (by decide +kernel) c1249tll_closed c1249tlr_closed
theorem c1249trl_closed : every (GhostNGram.checkLocal c1249M c1249S 2) c1249trl.values = true := by
  decide +kernel
theorem c1249trr_closed : every (GhostNGram.checkLocal c1249M c1249S 2) c1249trr.values = true := by
  decide +kernel
theorem c1249tr_closed : every (GhostNGram.checkLocal c1249M c1249S 2) c1249tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 255) c1249trl c1249trr (by decide +kernel) c1249trl_closed c1249trr_closed
theorem c1249t_closed : every (GhostNGram.checkLocal c1249M c1249S 2) c1249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3843) c1249tl c1249tr (by decide +kernel) c1249tl_closed c1249tr_closed
noncomputable def c1249 : VerifiedNonhalting4 := ⟨c1249M,
  GhostNGram.check_neverHalts c1249M c1249S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1249t_closed)⟩
noncomputable def c1250M : Machine 4 := unpackMachine4 20789499217
noncomputable def c1250tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc033f033fc03cf0000c030f0033c0c3f0
noncomputable def c1250tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc80c3200cc803cd0030403c10ff040fcd
noncomputable def c1250tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3841) c1250tll c1250tlr
noncomputable def c1250trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300fccfc30ff0cc3c30fc0c30c30f30c33c3
noncomputable def c1250trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffcc3ffc3ffcccffc03fcc0ffc33ff03ff
noncomputable def c1250tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53055) c1250trl c1250trr
noncomputable def c1250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3902) c1250tl c1250tr
noncomputable def c1250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1250t⟩
theorem c1250tll_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250tll.values = true := by
  decide +kernel
theorem c1250tlr_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250tlr.values = true := by
  decide +kernel
theorem c1250tl_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3841) c1250tll c1250tlr (by decide +kernel) c1250tll_closed c1250tlr_closed
theorem c1250trl_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250trl.values = true := by
  decide +kernel
theorem c1250trr_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250trr.values = true := by
  decide +kernel
theorem c1250tr_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53055) c1250trl c1250trr (by decide +kernel) c1250trl_closed c1250trr_closed
theorem c1250t_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3902) c1250tl c1250tr (by decide +kernel) c1250tl_closed c1250tr_closed
noncomputable def c1250 : VerifiedNonhalting4 := ⟨c1250M,
  GhostNGram.check_neverHalts c1250M c1250S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1250t_closed)⟩
noncomputable def c1251M : Machine 4 := unpackMachine4 20799099217
noncomputable def c1251tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf010cfc0cff00ffc03cf0000c030f0033c0c3f0
noncomputable def c1251tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf8033203cc80fcd00f043fc100f340c32
noncomputable def c1251tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1251tll c1251tlr
noncomputable def c1251trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f33f0c3fc3300fcc3c30c30c0cc30f30c33c3
noncomputable def c1251trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffcc3ffc3ffcccffc03fcc0ffc33ff03ff
noncomputable def c1251tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53055) c1251trl c1251trr
noncomputable def c1251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16131) c1251tl c1251tr
noncomputable def c1251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1251t⟩
theorem c1251tll_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251tll.values = true := by
  decide +kernel
theorem c1251tlr_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251tlr.values = true := by
  decide +kernel
theorem c1251tl_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1251tll c1251tlr (by decide +kernel) c1251tll_closed c1251tlr_closed
theorem c1251trl_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251trl.values = true := by
  decide +kernel
theorem c1251trr_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251trr.values = true := by
  decide +kernel
theorem c1251tr_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53055) c1251trl c1251trr (by decide +kernel) c1251trl_closed c1251trr_closed
theorem c1251t_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16131) c1251tl c1251tr (by decide +kernel) c1251tl_closed c1251tr_closed
noncomputable def c1251 : VerifiedNonhalting4 := ⟨c1251M,
  GhostNGram.check_neverHalts c1251M c1251S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1251t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part138
