import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part179
noncomputable def c1225M : Machine 4 := unpackMachine4 1205181397
noncomputable def c1225tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb76ac7400042d02810000ed58a040005a16815a94e0000a06b3a800028100000000600000000b714394e0000a040000003281
noncomputable def c1225tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9d670b42d56b3a831684d000b0b42d54b59c2d0b55016b685a136b3ada1684dacda00030b4b598018b359d660062cd405a831684d
noncomputable def c1225tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 941026597) c1225tll c1225tlr
noncomputable def c1225trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9d4a0000e0ab3a80189d9016a05ba7a4a728000382aceb0b4276405ae2d09d92d678b42d56759e2d0b55016b0b42766b3ae2d09d9
noncomputable def c1225trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5b920e7598316ac2000ab76ab6a7598000ae22d67685ab0a759da16ac2000a0001638b59800b6ba000b685ab08b598316ac2
noncomputable def c1225tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 48010114) c1225trl c1225trr
noncomputable def c1225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 774703957) c1225tl c1225tr
noncomputable def c1225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x2dda00300c5ad0b62d085a005b80058000), (unpackWindows 10 3 5 0x2b3a80b59d665acea539ca79d4a53940028000), c1225t⟩
theorem c1225tll_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225tll.values = true := by
  decide +kernel
theorem c1225tlr_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225tlr.values = true := by
  decide +kernel
theorem c1225tl_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 941026597) c1225tll c1225tlr (by decide +kernel) c1225tll_closed c1225tlr_closed
theorem c1225trl_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225trl.values = true := by
  decide +kernel
theorem c1225trr_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225trr.values = true := by
  decide +kernel
theorem c1225tr_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 48010114) c1225trl c1225trr (by decide +kernel) c1225trl_closed c1225trr_closed
theorem c1225t_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 774703957) c1225tl c1225tr (by decide +kernel) c1225tl_closed c1225tr_closed
noncomputable def c1225 : VerifiedNonhalting4 := ⟨c1225M,
  GhostNGram.check_neverHalts c1225M c1225S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1225t_closed)⟩
noncomputable def c1226M : Machine 4 := unpackMachine4 1205229397
noncomputable def c1226t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303e00ccff0323c3c80cf2003c7f03d000c000ccfc0c4333d
noncomputable def c1226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1226t⟩
theorem c1226t_closed : every (GhostNGram.checkLocal c1226M c1226S 2) c1226t.values = true := by
  decide +kernel
noncomputable def c1226 : VerifiedNonhalting4 := ⟨c1226M,
  GhostNGram.check_neverHalts c1226M c1226S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1226t_closed)⟩
noncomputable def c1227M : Machine 4 := unpackMachine4 1205237397
noncomputable def c1227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3cfc3333f8ffe0cccc3e3cf40f203c403003303cc30f4f3e
noncomputable def c1227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1227t⟩
theorem c1227t_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227t.values = true := by
  decide +kernel
noncomputable def c1227 : VerifiedNonhalting4 := ⟨c1227M,
  GhostNGram.check_neverHalts c1227M c1227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1227t_closed)⟩
noncomputable def c1228M : Machine 4 := unpackMachine4 2485445397
noncomputable def c1228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c43f13f30ccc0f300f1cfc30f00fc333000c303003c00cc
noncomputable def c1228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f3c3c3333ffbffe303ff3e33fbc3e03c8c3e3cfbcfe
noncomputable def c1228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1228tl c1228tr
noncomputable def c1228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1228t⟩
theorem c1228tl_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228tl.values = true := by
  decide +kernel
theorem c1228tr_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228tr.values = true := by
  decide +kernel
theorem c1228t_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1228tl c1228tr (by decide +kernel) c1228tl_closed c1228tr_closed
noncomputable def c1228 : VerifiedNonhalting4 := ⟨c1228M,
  GhostNGram.check_neverHalts c1228M c1228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1228t_closed)⟩
noncomputable def c1229M : Machine 4 := unpackMachine4 3765445397
noncomputable def c1229tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0f8cff1033c8c3f1303c4ccf103fc4cfcc30f300fcc30330003000fc000cc3333000f1
noncomputable def c1229tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0f0fccc330f0cccf3ffe00ccc0f33ccffb3cfe0cffb30fecccfb3f3e033f83ffe
noncomputable def c1229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208958) c1229tl c1229tr
noncomputable def c1229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1229t⟩
theorem c1229tl_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229tl.values = true := by
  decide +kernel
theorem c1229tr_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229tr.values = true := by
  decide +kernel
theorem c1229t_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208958) c1229tl c1229tr (by decide +kernel) c1229tl_closed c1229tr_closed
noncomputable def c1229 : VerifiedNonhalting4 := ⟨c1229M,
  GhostNGram.check_neverHalts c1229M c1229S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1229t_closed)⟩
noncomputable def c1230M : Machine 4 := unpackMachine4 16565445397
noncomputable def c1230t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfc303efc0f80333003c4f0f1000c000cc3c3300cf2
noncomputable def c1230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c1230t⟩
theorem c1230t_closed : every (GhostNGram.checkLocal c1230M c1230S 2) c1230t.values = true := by
  decide +kernel
noncomputable def c1230 : VerifiedNonhalting4 := ⟨c1230M,
  GhostNGram.check_neverHalts c1230M c1230S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1230t_closed)⟩
noncomputable def c1231M : Machine 4 := unpackMachine4 17845445397
noncomputable def c1231tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4fccff33ccc00c00cc33303cc
noncomputable def c1231tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbff230fbcf2fcc80f233c8ff2
noncomputable def c1231tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1231tll c1231tlr
noncomputable def c1231trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccfc330cccffefcf8cfef3fbffe
noncomputable def c1231trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fc33fffccc3ff0fcf3f
noncomputable def c1231tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1231trl c1231trr
noncomputable def c1231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1231tl c1231tr
noncomputable def c1231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1231t⟩
theorem c1231tll_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231tll.values = true := by
  decide +kernel
theorem c1231tlr_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231tlr.values = true := by
  decide +kernel
theorem c1231tl_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1231tll c1231tlr (by decide +kernel) c1231tll_closed c1231tlr_closed
theorem c1231trl_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231trl.values = true := by
  decide +kernel
theorem c1231trr_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231trr.values = true := by
  decide +kernel
theorem c1231tr_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1231trl c1231trr (by decide +kernel) c1231trl_closed c1231trr_closed
theorem c1231t_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1231tl c1231tr (by decide +kernel) c1231tl_closed c1231tr_closed
noncomputable def c1231 : VerifiedNonhalting4 := ⟨c1231M,
  GhostNGram.check_neverHalts c1231M c1231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1231t_closed)⟩
noncomputable def c1232M : Machine 4 := unpackMachine4 19125445397
noncomputable def c1232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cffff330fff33f0cc333f3cccfe30f8f3e03c403003303cc03c8ffe
noncomputable def c1232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1232t⟩
theorem c1232t_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232t.values = true := by
  decide +kernel
noncomputable def c1232 : VerifiedNonhalting4 := ⟨c1232M,
  GhostNGram.check_neverHalts c1232M c1232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1232t_closed)⟩
noncomputable def c1233M : Machine 4 := unpackMachine4 1075861437
noncomputable def c1233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1c3f003103c4c3c00c3c3033c00fc
noncomputable def c1233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc0230f83cdc0340cd33373cd
noncomputable def c1233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1233tl c1233tr
noncomputable def c1233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1233t⟩
theorem c1233tl_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233tl.values = true := by
  decide +kernel
theorem c1233tr_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233tr.values = true := by
  decide +kernel
theorem c1233t_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1233tl c1233tr (by decide +kernel) c1233tl_closed c1233tr_closed
noncomputable def c1233 : VerifiedNonhalting4 := ⟨c1233M,
  GhostNGram.check_neverHalts c1233M c1233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1233t_closed)⟩
noncomputable def c1234M : Machine 4 := unpackMachine4 565461437
noncomputable def c1234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef00cccdc3c700d30cb0fc00c4c3c00c3c3003f00f1
noncomputable def c1234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1234t⟩
theorem c1234t_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234t.values = true := by
  decide +kernel
noncomputable def c1234 : VerifiedNonhalting4 := ⟨c1234M,
  GhostNGram.check_neverHalts c1234M c1234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1234t_closed)⟩
noncomputable def c1235M : Machine 4 := unpackMachine4 1205461437
noncomputable def c1235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fc3ff0cfcf3f03fcf0f00fc00c3c3030f30fc
noncomputable def c1235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef0ccc3230f8cfec034ccd00c40f1c3c7ccd
noncomputable def c1235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1235tl c1235tr
noncomputable def c1235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1235t⟩
theorem c1235tl_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235tl.values = true := by
  decide +kernel
theorem c1235tr_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235tr.values = true := by
  decide +kernel
theorem c1235t_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1235tl c1235tr (by decide +kernel) c1235tl_closed c1235tr_closed
noncomputable def c1235 : VerifiedNonhalting4 := ⟨c1235M,
  GhostNGram.check_neverHalts c1235M c1235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1235t_closed)⟩
noncomputable def c1236M : Machine 4 := unpackMachine4 2612517437
noncomputable def c1236tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f300fc0c0f0f03cfc0f300f0303c3f030000c0f030003c3c0f0
noncomputable def c1236tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fcfcff3c3fc0cff333fc00ff303fccc3f0f0fcfc3f0c3fc
noncomputable def c1236tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c1236tll c1236tlr
noncomputable def c1236trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33730cdccfc4f3f1fcfc4c3f1f0fc403f1003c700f1c0fc433f1
noncomputable def c1236trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00ff003f30fe3c3fbf0fec00f8303efc3343002000f830fe
noncomputable def c1236tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1236trl c1236trr
noncomputable def c1236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c1236tl c1236tr
noncomputable def c1236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1236t⟩
theorem c1236tll_closed : every (GhostNGram.checkLocal c1236M c1236S 2) c1236tll.values = true := by
  decide +kernel
theorem c1236tlr_closed : every (GhostNGram.checkLocal c1236M c1236S 2) c1236tlr.values = true := by
  decide +kernel
theorem c1236tl_closed : every (GhostNGram.checkLocal c1236M c1236S 2) c1236tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c1236tll c1236tlr (by decide +kernel) c1236tll_closed c1236tlr_closed
theorem c1236trl_closed : every (GhostNGram.checkLocal c1236M c1236S 2) c1236trl.values = true := by
  decide +kernel
theorem c1236trr_closed : every (GhostNGram.checkLocal c1236M c1236S 2) c1236trr.values = true := by
  decide +kernel
theorem c1236tr_closed : every (GhostNGram.checkLocal c1236M c1236S 2) c1236tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1236trl c1236trr (by decide +kernel) c1236trl_closed c1236trr_closed
theorem c1236t_closed : every (GhostNGram.checkLocal c1236M c1236S 2) c1236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c1236tl c1236tr (by decide +kernel) c1236tl_closed c1236tr_closed
noncomputable def c1236 : VerifiedNonhalting4 := ⟨c1236M,
  GhostNGram.check_neverHalts c1236M c1236S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1236t_closed)⟩
noncomputable def c1237M : Machine 4 := unpackMachine4 2614117437
noncomputable def c1237tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03f0f0fc0c0f3f03c003f303f030fc3f030000c0f03000fc3c3f0
noncomputable def c1237tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fff3fffcf3ff03ffccfff00ffcc3ff0f3fc0cff333fcfcff0cffc
noncomputable def c1237tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258300) c1237tll c1237tlr
noncomputable def c1237trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33730cdcffc4fff1fffc4cff1f3fc40ff1003c700f1c3fc43ff1
noncomputable def c1237trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00ff003f33fe3cffbf3fe003fb00fefc33430320c0f833fe
noncomputable def c1237tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1237trl c1237trr
noncomputable def c1237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c1237tl c1237tr
noncomputable def c1237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1237t⟩
theorem c1237tll_closed : every (GhostNGram.checkLocal c1237M c1237S 2) c1237tll.values = true := by
  decide +kernel
theorem c1237tlr_closed : every (GhostNGram.checkLocal c1237M c1237S 2) c1237tlr.values = true := by
  decide +kernel
theorem c1237tl_closed : every (GhostNGram.checkLocal c1237M c1237S 2) c1237tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258300) c1237tll c1237tlr (by decide +kernel) c1237tll_closed c1237tlr_closed
theorem c1237trl_closed : every (GhostNGram.checkLocal c1237M c1237S 2) c1237trl.values = true := by
  decide +kernel
theorem c1237trr_closed : every (GhostNGram.checkLocal c1237M c1237S 2) c1237trr.values = true := by
  decide +kernel
theorem c1237tr_closed : every (GhostNGram.checkLocal c1237M c1237S 2) c1237tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1237trl c1237trr (by decide +kernel) c1237trl_closed c1237trr_closed
theorem c1237t_closed : every (GhostNGram.checkLocal c1237M c1237S 2) c1237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c1237tl c1237tr (by decide +kernel) c1237tl_closed c1237tr_closed
noncomputable def c1237 : VerifiedNonhalting4 := ⟨c1237M,
  GhostNGram.check_neverHalts c1237M c1237S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1237t_closed)⟩
noncomputable def c1238M : Machine 4 := unpackMachine4 12083237437
noncomputable def c1238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4cfcf3f03fc30f3c3c00c3c3003c00fc
noncomputable def c1238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f33f8c03f00cc3e3337ccd00fbc3e
noncomputable def c1238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1238tl c1238tr
noncomputable def c1238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1238t⟩
theorem c1238tl_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tl.values = true := by
  decide +kernel
theorem c1238tr_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tr.values = true := by
  decide +kernel
theorem c1238t_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1238tl c1238tr (by decide +kernel) c1238tl_closed c1238tr_closed
noncomputable def c1238 : VerifiedNonhalting4 := ⟨c1238M,
  GhostNGram.check_neverHalts c1238M c1238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1238t_closed)⟩
noncomputable def c1239M : Machine 4 := unpackMachine4 12723237437
noncomputable def c1239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff0cfcf3f03fc30f3c3c00c3c300fc00fc
noncomputable def c1239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33c03fcfe3ff8c3330f80fe0fc4ccdf334cfe
noncomputable def c1239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1239tl c1239tr
noncomputable def c1239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1239t⟩
theorem c1239tl_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239tl.values = true := by
  decide +kernel
theorem c1239tr_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239tr.values = true := by
  decide +kernel
theorem c1239t_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1239tl c1239tr (by decide +kernel) c1239tl_closed c1239tr_closed
noncomputable def c1239 : VerifiedNonhalting4 := ⟨c1239M,
  GhostNGram.check_neverHalts c1239M c1239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1239t_closed)⟩
noncomputable def c1240M : Machine 4 := unpackMachine4 15412517437
noncomputable def c1240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fb03fc3c4ccdf00b0fc30c4c3c00c3c3003f00f1
noncomputable def c1240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1240t⟩
theorem c1240t_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240t.values = true := by
  decide +kernel
noncomputable def c1240 : VerifiedNonhalting4 := ⟨c1240M,
  GhostNGram.check_neverHalts c1240M c1240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1240t_closed)⟩
noncomputable def c1241M : Machine 4 := unpackMachine4 15414117437
noncomputable def c1241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fc3ff0cfcf3f03fcf0f00fc00c3c3030f30fc
noncomputable def c1241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcc3e33fbcfe3337ccd30c40f1c3c7c32
noncomputable def c1241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1241tl c1241tr
noncomputable def c1241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1241t⟩
theorem c1241tl_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241tl.values = true := by
  decide +kernel
theorem c1241tr_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241tr.values = true := by
  decide +kernel
theorem c1241t_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1241tl c1241tr (by decide +kernel) c1241tl_closed c1241tr_closed
noncomputable def c1241 : VerifiedNonhalting4 := ⟨c1241M,
  GhostNGram.check_neverHalts c1241M c1241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1241t_closed)⟩
noncomputable def c1242M : Machine 4 := unpackMachine4 24883237437
noncomputable def c1242tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cffc0c3cf0f00f000c3c30fcc3cf0
noncomputable def c1242tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc7ffc03c43fc03f0cfcf3f0ffc
noncomputable def c1242tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1242tll c1242tlr
noncomputable def c1242trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f8f3efcf8c3ef334fcdff3433e
noncomputable def c1242trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff33fc3fffc3330fcc33f0f03f
noncomputable def c1242tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1242trl c1242trr
noncomputable def c1242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1242tl c1242tr
noncomputable def c1242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1242t⟩
theorem c1242tll_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242tll.values = true := by
  decide +kernel
theorem c1242tlr_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242tlr.values = true := by
  decide +kernel
theorem c1242tl_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1242tll c1242tlr (by decide +kernel) c1242tll_closed c1242tlr_closed
theorem c1242trl_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242trl.values = true := by
  decide +kernel
theorem c1242trr_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242trr.values = true := by
  decide +kernel
theorem c1242tr_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1242trl c1242trr (by decide +kernel) c1242trl_closed c1242trr_closed
theorem c1242t_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1242tl c1242tr (by decide +kernel) c1242tl_closed c1242tr_closed
noncomputable def c1242 : VerifiedNonhalting4 := ⟨c1242M,
  GhostNGram.check_neverHalts c1242M c1242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1242t_closed)⟩
noncomputable def c1243M : Machine 4 := unpackMachine4 25523237437
noncomputable def c1243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff0cfcf3f03fc30f3c3c00c3c300fc00fc
noncomputable def c1243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3c0fcffefff8cf330f8cfe0fc4ccdf3343fe
noncomputable def c1243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1243tl c1243tr
noncomputable def c1243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1243t⟩
theorem c1243tl_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tl.values = true := by
  decide +kernel
theorem c1243tr_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tr.values = true := by
  decide +kernel
theorem c1243t_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1243tl c1243tr (by decide +kernel) c1243tl_closed c1243tr_closed
noncomputable def c1243 : VerifiedNonhalting4 := ⟨c1243M,
  GhostNGram.check_neverHalts c1243M c1243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1243t_closed)⟩
noncomputable def c1244M : Machine 4 := unpackMachine4 179901437
noncomputable def c1244tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00c70031300c400fc000c0f0300c0f300fc
noncomputable def c1244tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c4fc31ff0c43c31c30c4cc31f30c73c31
noncomputable def c1244tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c1244tll c1244tlr
noncomputable def c1244trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00830cdcc334c30dc0034030dc0c37c30d
noncomputable def c1244trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf030cc0033030ff3020cc0b33023cc08303e
noncomputable def c1244tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c1244trl c1244trr
noncomputable def c1244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c1244tl c1244tr
noncomputable def c1244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1244t⟩
theorem c1244tll_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244tll.values = true := by
  decide +kernel
theorem c1244tlr_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244tlr.values = true := by
  decide +kernel
theorem c1244tl_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c1244tll c1244tlr (by decide +kernel) c1244tll_closed c1244tlr_closed
theorem c1244trl_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244trl.values = true := by
  decide +kernel
theorem c1244trr_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244trr.values = true := by
  decide +kernel
theorem c1244tr_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c1244trl c1244trr (by decide +kernel) c1244trl_closed c1244trr_closed
theorem c1244t_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c1244tl c1244tr (by decide +kernel) c1244tl_closed c1244tr_closed
noncomputable def c1244 : VerifiedNonhalting4 := ⟨c1244M,
  GhostNGram.check_neverHalts c1244M c1244S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1244t_closed)⟩
noncomputable def c1245M : Machine 4 := unpackMachine4 563901437
noncomputable def c1245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f3c03f0031f3c3ff000c3c30fcc0c3c
noncomputable def c1245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0f003cc0f0c33c08c3e3334fcd3008f3e
noncomputable def c1245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1245tl c1245tr
noncomputable def c1245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1245t⟩
theorem c1245tl_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245tl.values = true := by
  decide +kernel
theorem c1245tr_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245tr.values = true := by
  decide +kernel
theorem c1245t_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1245tl c1245tr (by decide +kernel) c1245tl_closed c1245tr_closed
noncomputable def c1245 : VerifiedNonhalting4 := ⟨c1245M,
  GhostNGram.check_neverHalts c1245M c1245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1245t_closed)⟩
noncomputable def c1246M : Machine 4 := unpackMachine4 755901437
noncomputable def c1246tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fc31003c43c31cf0c4fc31cc0f000fc000c0f0300c0f00c31
noncomputable def c1246tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03cff3020c0f8c0f3cc334330230c37c30d0c334f302
noncomputable def c1246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c1246tl c1246tr
noncomputable def c1246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1246t⟩
theorem c1246tl_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246tl.values = true := by
  decide +kernel
theorem c1246tr_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246tr.values = true := by
  decide +kernel
theorem c1246t_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c1246tl c1246tr (by decide +kernel) c1246tl_closed c1246tr_closed
noncomputable def c1246 : VerifiedNonhalting4 := ⟨c1246M,
  GhostNGram.check_neverHalts c1246M c1246S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1246t_closed)⟩
noncomputable def c1247M : Machine 4 := unpackMachine4 819901437
noncomputable def c1247tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc00dff0c400f1cf0c40c310f0c4fc313c0c43031cc0c4303c000c0f030003f3f031
noncomputable def c1247tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0f3f00ccc0f3fcc0833023cc08303e3c00830cdcc334c30dcc034030df0c37f002
noncomputable def c1247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245773) c1247tl c1247tr
noncomputable def c1247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1247t⟩
theorem c1247tl_closed : every (GhostNGram.checkLocal c1247M c1247S 2) c1247tl.values = true := by
  decide +kernel
theorem c1247tr_closed : every (GhostNGram.checkLocal c1247M c1247S 2) c1247tr.values = true := by
  decide +kernel
theorem c1247t_closed : every (GhostNGram.checkLocal c1247M c1247S 2) c1247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245773) c1247tl c1247tr (by decide +kernel) c1247tl_closed c1247tr_closed
noncomputable def c1247 : VerifiedNonhalting4 := ⟨c1247M,
  GhostNGram.check_neverHalts c1247M c1247S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1247t_closed)⟩
noncomputable def c1248M : Machine 4 := unpackMachine4 883901437
noncomputable def c1248tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f0c7fc31030c43c31cf0c400fc303f0303c000c0f030cc0f3c0fc
noncomputable def c1248tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303cfc0f3fcc08303ecc0fb30cd0cc0bc30d00c34c30d0c334f302
noncomputable def c1248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1248tl c1248tr
noncomputable def c1248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1248t⟩
theorem c1248tl_closed : every (GhostNGram.checkLocal c1248M c1248S 2) c1248tl.values = true := by
  decide +kernel
theorem c1248tr_closed : every (GhostNGram.checkLocal c1248M c1248S 2) c1248tr.values = true := by
  decide +kernel
theorem c1248t_closed : every (GhostNGram.checkLocal c1248M c1248S 2) c1248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1248tl c1248tr (by decide +kernel) c1248tl_closed c1248tr_closed
noncomputable def c1248 : VerifiedNonhalting4 := ⟨c1248M,
  GhostNGram.check_neverHalts c1248M c1248S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1248t_closed)⟩
noncomputable def c1249M : Machine 4 := unpackMachine4 1139901437
noncomputable def c1249tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c1249tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x37cf13fc7ff100c40f1f3f0ffcfff0cf1
noncomputable def c1249tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1249tll c1249tlr
noncomputable def c1249trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c08fcdff34c02fc34ccdf03430d3c37ccd
noncomputable def c1249trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3c0cf333c3cfcfef0f8f3efcfbffe
noncomputable def c1249tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1249trl c1249trr
noncomputable def c1249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1249tl c1249tr
noncomputable def c1249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1249t⟩
theorem c1249tll_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249tll.values = true := by
  decide +kernel
theorem c1249tlr_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249tlr.values = true := by
  decide +kernel
theorem c1249tl_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1249tll c1249tlr (by decide +kernel) c1249tll_closed c1249tlr_closed
theorem c1249trl_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249trl.values = true := by
  decide +kernel
theorem c1249trr_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249trr.values = true := by
  decide +kernel
theorem c1249tr_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1249trl c1249trr (by decide +kernel) c1249trl_closed c1249trr_closed
theorem c1249t_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1249tl c1249tr (by decide +kernel) c1249tl_closed c1249tr_closed
noncomputable def c1249 : VerifiedNonhalting4 := ⟨c1249M,
  GhostNGram.check_neverHalts c1249M c1249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1249t_closed)⟩
noncomputable def c1250M : Machine 4 := unpackMachine4 181501437
noncomputable def c1250tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c7c00d030c4fc31ff0c7c0313c0c4303c000c0f030003f3f031
noncomputable def c1250tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c30ff0c30c0f8f003fc00ff0320cccb30cdf0c3430cdcc0cbf332
noncomputable def c1250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c1250tl c1250tr
noncomputable def c1250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c1250t⟩
theorem c1250tl_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250tl.values = true := by
  decide +kernel
theorem c1250tr_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250tr.values = true := by
  decide +kernel
theorem c1250t_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c1250tl c1250tr (by decide +kernel) c1250tl_closed c1250tr_closed
noncomputable def c1250 : VerifiedNonhalting4 := ⟨c1250M,
  GhostNGram.check_neverHalts c1250M c1250S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1250t_closed)⟩
noncomputable def c1251M : Machine 4 := unpackMachine4 245501437
noncomputable def c1251tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3430cd030c400f100c34fff00c0f0f0f0000c0f0303cfc000fc
noncomputable def c1251tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3c33ff0fc3fef3ff8f0c3f00f8303e0ff3433320fccbc0fe
noncomputable def c1251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1251tl c1251tr
noncomputable def c1251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c1251t⟩
theorem c1251tl_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251tl.values = true := by
  decide +kernel
theorem c1251tr_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251tr.values = true := by
  decide +kernel
theorem c1251t_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1251tl c1251tr (by decide +kernel) c1251tl_closed c1251tr_closed
noncomputable def c1251 : VerifiedNonhalting4 := ⟨c1251M,
  GhostNGram.check_neverHalts c1251M c1251S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1251t_closed)⟩
noncomputable def c1252M : Machine 4 := unpackMachine4 437501437
noncomputable def c1252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f3c03f0031f3c3ff000c3c30fcc0c3c
noncomputable def c1252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0fc03fc0fcc33cc8c3e3334fcd30c8f3e
noncomputable def c1252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1252tl c1252tr
noncomputable def c1252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1252t⟩
theorem c1252tl_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252tl.values = true := by
  decide +kernel
theorem c1252tr_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252tr.values = true := by
  decide +kernel
theorem c1252t_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1252tl c1252tr (by decide +kernel) c1252tl_closed c1252tr_closed
noncomputable def c1252 : VerifiedNonhalting4 := ⟨c1252M,
  GhostNGram.check_neverHalts c1252M c1252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1252t_closed)⟩
noncomputable def c1253M : Machine 4 := unpackMachine4 501501437
noncomputable def c1253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x34c0d03f003103c7ff030f3f3000c3c30f3c0f3c
noncomputable def c1253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3ff0cf3ef00ff0330c8f323c34ccd3f34c3e
noncomputable def c1253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1253tl c1253tr
noncomputable def c1253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1253t⟩
theorem c1253tl_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tl.values = true := by
  decide +kernel
theorem c1253tr_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tr.values = true := by
  decide +kernel
theorem c1253t_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1253tl c1253tr (by decide +kernel) c1253tl_closed c1253tr_closed
noncomputable def c1253 : VerifiedNonhalting4 := ⟨c1253M,
  GhostNGram.check_neverHalts c1253M c1253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1253t_closed)⟩
noncomputable def c1254M : Machine 4 := unpackMachine4 565501437
noncomputable def c1254tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f3c03f0031f3c3ff000c3c30fcc0c3c
noncomputable def c1254tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0fc03fc0fcc33cc8c3e3334fcd30c8f3e
noncomputable def c1254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1254tl c1254tr
noncomputable def c1254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1254t⟩
theorem c1254tl_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254tl.values = true := by
  decide +kernel
theorem c1254tr_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254tr.values = true := by
  decide +kernel
theorem c1254t_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1254tl c1254tr (by decide +kernel) c1254tl_closed c1254tr_closed
noncomputable def c1254 : VerifiedNonhalting4 := ⟨c1254M,
  GhostNGram.check_neverHalts c1254M c1254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1254t_closed)⟩
noncomputable def c1255M : Machine 4 := unpackMachine4 757501437
noncomputable def c1255tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30340f10037ffc03f3cfc00c4f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c1255tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf33cf8f3230fbc33ff37ccd3f37f0d0c34f0d3334c32
noncomputable def c1255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1255tl c1255tr
noncomputable def c1255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1255t⟩
theorem c1255tl_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255tl.values = true := by
  decide +kernel
theorem c1255tr_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255tr.values = true := by
  decide +kernel
theorem c1255t_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1255tl c1255tr (by decide +kernel) c1255tl_closed c1255tr_closed
noncomputable def c1255 : VerifiedNonhalting4 := ⟨c1255M,
  GhostNGram.check_neverHalts c1255M c1255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1255t_closed)⟩
noncomputable def c1256M : Machine 4 := unpackMachine4 821501437
noncomputable def c1256tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0340c31003c4000d003f00031000c0f0300c0f3f031
noncomputable def c1256tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3cc303e3c0cff0330c0cbf032fc034030d0c3343332
noncomputable def c1256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c1256tl c1256tr
noncomputable def c1256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1256t⟩
theorem c1256tl_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256tl.values = true := by
  decide +kernel
theorem c1256tr_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256tr.values = true := by
  decide +kernel
theorem c1256t_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c1256tl c1256tr (by decide +kernel) c1256tl_closed c1256tr_closed
noncomputable def c1256 : VerifiedNonhalting4 := ⟨c1256M,
  GhostNGram.check_neverHalts c1256M c1256S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1256t_closed)⟩
noncomputable def c1257M : Machine 4 := unpackMachine4 885501437
noncomputable def c1257tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x224c28100018930a040000003281015e001ef11f178007bc400003420a040058000a9c2bee0002a71f7a8000180000000006000ba80001800000001d6522fb8000a9c
noncomputable def c1257tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x57a112c457c5e844b114af8e25893d8be289624f4002e25893d8be389624f62f88d0893d000a89624f40028d0893d00012c49854000006842d2be234224f4af8a25893d
noncomputable def c1257tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 34678293) c1257tll c1257tlr
noncomputable def c1257trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22f880687a2000a8449ec800280687a22be20000e3a2f8800038e2be201a1e88057806845d7c5e01a1174afb80034557c5f2c4b11400580034558bee000d154002800038e
noncomputable def c1257trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15f896232df17e2588cb7c5e342232c057a2588cb7c5e896232c05780038a37c5e000e28caf8cb127e22be28449f8a2f8a1127e28be32c49f880578d088cb
noncomputable def c1257tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 749807538) c1257trl c1257trr
noncomputable def c1257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23566822469) c1257tl c1257tr
noncomputable def c1257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xc4b0896258921121a1001a00018000), (unpackWindows 9 3 5 0x45f72bef17c4af8be2f015e002c0028000), c1257t⟩
theorem c1257tll_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257tll.values = true := by
  decide +kernel
theorem c1257tlr_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257tlr.values = true := by
  decide +kernel
theorem c1257tl_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 34678293) c1257tll c1257tlr (by decide +kernel) c1257tll_closed c1257tlr_closed
theorem c1257trl_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257trl.values = true := by
  decide +kernel
theorem c1257trr_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257trr.values = true := by
  decide +kernel
theorem c1257tr_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 749807538) c1257trl c1257trr (by decide +kernel) c1257trl_closed c1257trr_closed
theorem c1257t_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23566822469) c1257tl c1257tr (by decide +kernel) c1257tl_closed c1257tr_closed
noncomputable def c1257 : VerifiedNonhalting4 := ⟨c1257M,
  GhostNGram.check_neverHalts c1257M c1257S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1257t_closed)⟩
noncomputable def c1258M : Machine 4 := unpackMachine4 1077501437
noncomputable def c1258tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c1258tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3403103c4ffc03f0cfcf3f3ffc
noncomputable def c1258tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1258tll c1258tlr
noncomputable def c1258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3ccf3e3cc8c3ef0cffcdf334fcdfc37c0d0c34f0d3334c32
noncomputable def c1258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1258tl c1258tr
noncomputable def c1258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1258t⟩
theorem c1258tll_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258tll.values = true := by
  decide +kernel
theorem c1258tlr_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258tlr.values = true := by
  decide +kernel
theorem c1258tl_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1258tll c1258tlr (by decide +kernel) c1258tll_closed c1258tlr_closed
theorem c1258tr_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258tr.values = true := by
  decide +kernel
theorem c1258t_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1258tl c1258tr (by decide +kernel) c1258tl_closed c1258tr_closed
noncomputable def c1258 : VerifiedNonhalting4 := ⟨c1258M,
  GhostNGram.check_neverHalts c1258M c1258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1258t_closed)⟩
noncomputable def c1259M : Machine 4 := unpackMachine4 1141501437
noncomputable def c1259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f3c03f0031f3c3ff000c3c30fcc0c3c
noncomputable def c1259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfc33fccfcf33cc8c3e3334fcd30c8f3e
noncomputable def c1259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1259tl c1259tr
noncomputable def c1259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1259t⟩
theorem c1259tl_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259tl.values = true := by
  decide +kernel
theorem c1259tr_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259tr.values = true := by
  decide +kernel
theorem c1259t_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1259tl c1259tr (by decide +kernel) c1259tl_closed c1259tr_closed
noncomputable def c1259 : VerifiedNonhalting4 := ⟨c1259M,
  GhostNGram.check_neverHalts c1259M c1259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1259t_closed)⟩
noncomputable def c1260M : Machine 4 := unpackMachine4 1205501437
noncomputable def c1260tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1260tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d00c40f10034ffc33f3cfc0ff3ffc
noncomputable def c1260tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1260tll c1260tlr
noncomputable def c1260trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf323f37fcd30c8ccd0c34f0dfc37ccd
noncomputable def c1260trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f0cff33f3ccffe3cf8cfef3fbffe
noncomputable def c1260tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1260trl c1260trr
noncomputable def c1260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1260tl c1260tr
noncomputable def c1260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1260t⟩
theorem c1260tll_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tll.values = true := by
  decide +kernel
theorem c1260tlr_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tlr.values = true := by
  decide +kernel
theorem c1260tl_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1260tll c1260tlr (by decide +kernel) c1260tll_closed c1260tlr_closed
theorem c1260trl_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260trl.values = true := by
  decide +kernel
theorem c1260trr_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260trr.values = true := by
  decide +kernel
theorem c1260tr_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1260trl c1260trr (by decide +kernel) c1260trl_closed c1260trr_closed
theorem c1260t_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1260tl c1260tr (by decide +kernel) c1260tl_closed c1260tr_closed
noncomputable def c1260 : VerifiedNonhalting4 := ⟨c1260M,
  GhostNGram.check_neverHalts c1260M c1260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1260t_closed)⟩
noncomputable def c1261M : Machine 4 := unpackMachine4 51269437
noncomputable def c1261tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f03fc03f0f3cfcf0cfc30f3cf0ffc3f3000c3c3003c3c3c
noncomputable def c1261tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfe3ff8f3e30f833efcfbccd3f343f1fff00f13337fcd
noncomputable def c1261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1261tl c1261tr
noncomputable def c1261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1261t⟩
theorem c1261tl_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261tl.values = true := by
  decide +kernel
theorem c1261tr_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261tr.values = true := by
  decide +kernel
theorem c1261t_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1261tl c1261tr (by decide +kernel) c1261tl_closed c1261tr_closed
noncomputable def c1261 : VerifiedNonhalting4 := ⟨c1261M,
  GhostNGram.check_neverHalts c1261M c1261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1261t_closed)⟩
noncomputable def c1262M : Machine 4 := unpackMachine4 1331277437
noncomputable def c1262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff3ffc33f3cfc0ff0c3cf0f00f000c3c30c3c00fc
noncomputable def c1262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3ccfef3f830f3337ccd0fc4ff1ffc4c3e
noncomputable def c1262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1262tl c1262tr
noncomputable def c1262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1262t⟩
theorem c1262tl_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262tl.values = true := by
  decide +kernel
theorem c1262tr_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262tr.values = true := by
  decide +kernel
theorem c1262t_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1262tl c1262tr (by decide +kernel) c1262tl_closed c1262tr_closed
noncomputable def c1262 : VerifiedNonhalting4 := ⟨c1262M,
  GhostNGram.check_neverHalts c1262M c1262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1262t_closed)⟩
noncomputable def c1263M : Machine 4 := unpackMachine4 2611277437
noncomputable def c1263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cccd30f80fc00c3c3030f00f1
noncomputable def c1263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1263t⟩
theorem c1263t_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263t.values = true := by
  decide +kernel
noncomputable def c1263 : VerifiedNonhalting4 := ⟨c1263M,
  GhostNGram.check_neverHalts c1263M c1263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1263t_closed)⟩
noncomputable def c1264M : Machine 4 := unpackMachine4 3891757437
noncomputable def c1264tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c7ffc03c73fcf3f03fc3ff30fcf0f00fcc3c0030f0c00f030f0cfc
noncomputable def c1264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0fcc3cf0ff3f8c3e33f830fc30bccd030bff1cfc4ff1333403e
noncomputable def c1264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1264tl c1264tr
noncomputable def c1264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1264t⟩
theorem c1264tl_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tl.values = true := by
  decide +kernel
theorem c1264tr_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tr.values = true := by
  decide +kernel
theorem c1264t_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1264tl c1264tr (by decide +kernel) c1264tl_closed c1264tr_closed
noncomputable def c1264 : VerifiedNonhalting4 := ⟨c1264M,
  GhostNGram.check_neverHalts c1264M c1264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1264t_closed)⟩
noncomputable def c1265M : Machine 4 := unpackMachine4 3892237437
noncomputable def c1265tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf3ff030f3f3000c3c300cc3cf0
noncomputable def c1265tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc3e3cf80c203c4ccd3f343c2
noncomputable def c1265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1265tl c1265tr
noncomputable def c1265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1265t⟩
theorem c1265tl_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265tl.values = true := by
  decide +kernel
theorem c1265tr_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265tr.values = true := by
  decide +kernel
theorem c1265t_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1265tl c1265tr (by decide +kernel) c1265tl_closed c1265tr_closed
noncomputable def c1265 : VerifiedNonhalting4 := ⟨c1265M,
  GhostNGram.check_neverHalts c1265M c1265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1265t_closed)⟩
noncomputable def c1266M : Machine 4 := unpackMachine4 3892557437
noncomputable def c1266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf130f0f3c03f3cf000c3c30fcc3ff0
noncomputable def c1266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc3e3cf80c23f340020c083c2
noncomputable def c1266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1266tl c1266tr
noncomputable def c1266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1266t⟩
theorem c1266tl_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266tl.values = true := by
  decide +kernel
theorem c1266tr_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266tr.values = true := by
  decide +kernel
theorem c1266t_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1266tl c1266tr (by decide +kernel) c1266tl_closed c1266tr_closed
noncomputable def c1266 : VerifiedNonhalting4 := ⟨c1266M,
  GhostNGram.check_neverHalts c1266M c1266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1266t_closed)⟩
noncomputable def c1267M : Machine 4 := unpackMachine4 3893037437
noncomputable def c1267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f33340f230f80fc00c3c3030f00f1
noncomputable def c1267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1267t⟩
theorem c1267t_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267t.values = true := by
  decide +kernel
noncomputable def c1267 : VerifiedNonhalting4 := ⟨c1267M,
  GhostNGram.check_neverHalts c1267M c1267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1267t_closed)⟩
noncomputable def c1268M : Machine 4 := unpackMachine4 3893197437
noncomputable def c1268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0d3337c3103c70f103f30fc00c3c3030f0c31
noncomputable def c1268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3f00f0c3f30fc3c8c3e00cbc3203c800f
noncomputable def c1268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1268tl c1268tr
noncomputable def c1268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1268t⟩
theorem c1268tl_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268tl.values = true := by
  decide +kernel
theorem c1268tr_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268tr.values = true := by
  decide +kernel
theorem c1268t_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1268tl c1268tr (by decide +kernel) c1268tl_closed c1268tr_closed
noncomputable def c1268 : VerifiedNonhalting4 := ⟨c1268M,
  GhostNGram.check_neverHalts c1268M c1268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1268t_closed)⟩
noncomputable def c1269M : Machine 4 := unpackMachine4 3893357437
noncomputable def c1269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f33340f230f80fc00c3c3030f00f1
noncomputable def c1269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1269t⟩
theorem c1269t_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269t.values = true := by
  decide +kernel
noncomputable def c1269 : VerifiedNonhalting4 := ⟨c1269M,
  GhostNGram.check_neverHalts c1269M c1269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1269t_closed)⟩
noncomputable def c1270M : Machine 4 := unpackMachine4 3893837437
noncomputable def c1270tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3ea01c6ec0f338071bb0acce01c6ec0007c6f1aa4001e0002a900078071aa4000001c6ec00000e297947d660000e30000000979403ea000060000000001803cce0000602b33800018099e60000e300005e29794
noncomputable def c1270tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2679c6f13dc99e601c4f71f5980713dcaccf78de7100fa8e379c43ccf78de7100fade379c43cce38de712b3380039c403ea000e7100fac6f1bb03ccf1bc6ec2b33c6f1bb03cce000e712b338e379c4
noncomputable def c1270tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 74390448) c1270tll c1270tlr
noncomputable def c1270trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7d58000e2a800600038aa99d8000e2a8007de37555001e000d5540078e37555000a000123a679de3751d99e638dd475f598e3751d99e6000d4740000003281000038dca040005e372817d66000d475f59de3751d
noncomputable def c1270trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xfac6ea64f3ccf1ba993eb33c6ea64facce01a993c00046ea63f3cce01a993c0fa806a64f000b1bc5379f565e378aa000a01c53780065e378aa99d838de2a9f560e378aa99d978de2a8000006a63f
noncomputable def c1270tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1625520298) c1270trl c1270trr
noncomputable def c1270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2154403140572) c1270tl c1270tr
noncomputable def c1270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2f1b8e378de201c40018000), (unpackWindows 7 3 5 0x7d5f59ccf3001f599cf338000), c1270t⟩
theorem c1270tll_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270tll.values = true := by
  decide +kernel
theorem c1270tlr_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270tlr.values = true := by
  decide +kernel
theorem c1270tl_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 74390448) c1270tll c1270tlr (by decide +kernel) c1270tll_closed c1270tlr_closed
theorem c1270trl_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270trl.values = true := by
  decide +kernel
theorem c1270trr_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270trr.values = true := by
  decide +kernel
theorem c1270tr_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1625520298) c1270trl c1270trr (by decide +kernel) c1270trl_closed c1270trr_closed
theorem c1270t_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2154403140572) c1270tl c1270tr (by decide +kernel) c1270tl_closed c1270tr_closed
noncomputable def c1270 : VerifiedNonhalting4 := ⟨c1270M,
  GhostNGram.check_neverHalts c1270M c1270S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1270t_closed)⟩
noncomputable def c1271M : Machine 4 := unpackMachine4 3893997437
noncomputable def c1271tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f10ff0ffcfff00fc33f0c3c00c3c30f0f3cfc
noncomputable def c1271tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3ccfef3f830f03cb0f2ffc4ccdf334c3e
noncomputable def c1271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1271tl c1271tr
noncomputable def c1271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1271t⟩
theorem c1271tl_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271tl.values = true := by
  decide +kernel
theorem c1271tr_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271tr.values = true := by
  decide +kernel
theorem c1271t_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1271tl c1271tr (by decide +kernel) c1271tl_closed c1271tr_closed
noncomputable def c1271 : VerifiedNonhalting4 := ⟨c1271M,
  GhostNGram.check_neverHalts c1271M c1271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1271t_closed)⟩
noncomputable def c1272M : Machine 4 := unpackMachine4 3894157437
noncomputable def c1272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c0f20fc8c3e03f00f100c3c3030f0ccd
noncomputable def c1272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1272t⟩
theorem c1272t_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272t.values = true := by
  decide +kernel
noncomputable def c1272 : VerifiedNonhalting4 := ⟨c1272M,
  GhostNGram.check_neverHalts c1272M c1272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1272t_closed)⟩
noncomputable def c1273M : Machine 4 := unpackMachine4 5363277437
noncomputable def c1273tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c7ffc03c73fcf3f03fc3ff30fcf0f00fcc3c0030f0c00f030f0cfc
noncomputable def c1273tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0fcc3cf0fc30fcfe030c30f30fbccd00fbff1cfc4ff13334cfe
noncomputable def c1273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1273tl c1273tr
noncomputable def c1273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1273t⟩
theorem c1273tl_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273tl.values = true := by
  decide +kernel
theorem c1273tr_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273tr.values = true := by
  decide +kernel
theorem c1273t_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1273tl c1273tr (by decide +kernel) c1273tl_closed c1273tr_closed
noncomputable def c1273 : VerifiedNonhalting4 := ⟨c1273M,
  GhostNGram.check_neverHalts c1273M c1273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1273t_closed)⟩
noncomputable def c1274M : Machine 4 := unpackMachine4 6003277437
noncomputable def c1274t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3334c3e03cc0fc00c3c3030f00f1
noncomputable def c1274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1274t⟩
theorem c1274t_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274t.values = true := by
  decide +kernel
noncomputable def c1274 : VerifiedNonhalting4 := ⟨c1274M,
  GhostNGram.check_neverHalts c1274M c1274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1274t_closed)⟩
noncomputable def c1275M : Machine 4 := unpackMachine4 7731277437
noncomputable def c1275t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf830f3f340f13334c3e3cf3ff030f3f3000c3c30f3c00fc
noncomputable def c1275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1275t⟩
theorem c1275t_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275t.values = true := by
  decide +kernel
noncomputable def c1275 : VerifiedNonhalting4 := ⟨c1275M,
  GhostNGram.check_neverHalts c1275M c1275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1275t_closed)⟩
noncomputable def c1276M : Machine 4 := unpackMachine4 9011597437
noncomputable def c1276tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f0c7fc31030c43c31cf0c400fc303f0303c000c0f030cc0f3c0fc
noncomputable def c1276tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c3fc30f0c0fb303e00c3c33023cc0830cd303c7c0f1cc337f302
noncomputable def c1276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1276tl c1276tr
noncomputable def c1276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1276t⟩
theorem c1276tl_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276tl.values = true := by
  decide +kernel
theorem c1276tr_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276tr.values = true := by
  decide +kernel
theorem c1276t_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1276tl c1276tr (by decide +kernel) c1276tl_closed c1276tr_closed
noncomputable def c1276 : VerifiedNonhalting4 := ⟨c1276M,
  GhostNGram.check_neverHalts c1276M c1276S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1276t_closed)⟩
noncomputable def c1277M : Machine 4 := unpackMachine4 9012717437
noncomputable def c1277tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3130f0f3c03f3cf000c3c30fcc3ff0
noncomputable def c1277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf3e003cf023334fcd3008c3e
noncomputable def c1277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1277tl c1277tr
noncomputable def c1277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1277t⟩
theorem c1277tl_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277tl.values = true := by
  decide +kernel
theorem c1277tr_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277tr.values = true := by
  decide +kernel
theorem c1277t_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1277tl c1277tr (by decide +kernel) c1277tl_closed c1277tr_closed
noncomputable def c1277 : VerifiedNonhalting4 := ⟨c1277M,
  GhostNGram.check_neverHalts c1277M c1277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1277t_closed)⟩
noncomputable def c1278M : Machine 4 := unpackMachine4 9013037437
noncomputable def c1278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc3e3cf8c3203c4ccd3f34f32
noncomputable def c1278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1278tl c1278tr
noncomputable def c1278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1278t⟩
theorem c1278tl_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278tl.values = true := by
  decide +kernel
theorem c1278tr_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278tr.values = true := by
  decide +kernel
theorem c1278t_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1278tl c1278tr (by decide +kernel) c1278tl_closed c1278tr_closed
noncomputable def c1278 : VerifiedNonhalting4 := ⟨c1278M,
  GhostNGram.check_neverHalts c1278M c1278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1278t_closed)⟩
noncomputable def c1279M : Machine 4 := unpackMachine4 9013197437
noncomputable def c1279tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2a4e2810000e938a040000003281016e001db12f1b80076c400003428a040068000a9c2dda0002a72eda8000180000000006000da80001800000001da523768000a9c
noncomputable def c1279tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb788d0a95d8de2342a5763768003455001a000d154b768003455000a342a576f1baa4e8c9016ee93a326f1b8d0a8c9bc6e000e28405b8d0a8c9016ea93a326f1bba4e8c9
noncomputable def c1279tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24561858721) c1279tll c1279tlr
noncomputable def c1279trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2a152bba2de2854aee8b788068baa8de20000e380028068baa8de201a2eaa378ba4e95d000a0000e38002ba4e95d2de2a93a576378aa4e95d2de2e93a574b78800038e
noncomputable def c1279trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16f2749d1ef1bc9d2747bc6e01a14dc05ba152747bc6e8549d1c00049d2717000001a14de378c9d2bba000b274aee8b78c9d2bba00008549c5c05b8068537
noncomputable def c1279tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2437563100090) c1279trl c1279trr
noncomputable def c1279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 715450717) c1279tl c1279tr
noncomputable def c1279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x93a48549d272a4e1a1401a00018000), (unpackWindows 9 3 5 0x5e37016f1bc4b78c6ed2dda00340028000), c1279t⟩
theorem c1279tll_closed : every (GhostNGram.checkLocal c1279M c1279S 2) c1279tll.values = true := by
  decide +kernel
theorem c1279tlr_closed : every (GhostNGram.checkLocal c1279M c1279S 2) c1279tlr.values = true := by
  decide +kernel
theorem c1279tl_closed : every (GhostNGram.checkLocal c1279M c1279S 2) c1279tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24561858721) c1279tll c1279tlr (by decide +kernel) c1279tll_closed c1279tlr_closed
theorem c1279trl_closed : every (GhostNGram.checkLocal c1279M c1279S 2) c1279trl.values = true := by
  decide +kernel
theorem c1279trr_closed : every (GhostNGram.checkLocal c1279M c1279S 2) c1279trr.values = true := by
  decide +kernel
theorem c1279tr_closed : every (GhostNGram.checkLocal c1279M c1279S 2) c1279tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2437563100090) c1279trl c1279trr (by decide +kernel) c1279trl_closed c1279trr_closed
theorem c1279t_closed : every (GhostNGram.checkLocal c1279M c1279S 2) c1279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 715450717) c1279tl c1279tr (by decide +kernel) c1279tl_closed c1279tr_closed
noncomputable def c1279 : VerifiedNonhalting4 := ⟨c1279M,
  GhostNGram.check_neverHalts c1279M c1279S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1279t_closed)⟩
noncomputable def c1280M : Machine 4 := unpackMachine4 9013357437
noncomputable def c1280tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2a8e28100016a38a0400000032810176001e71371d80079c400003428a040068000c9c2ee6000327373c8000180000000006000dc80001800000001da523b98000c9c
noncomputable def c1280tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2800038e2ee20000e38bb8da96a6d8ee2aa5a9b4002da96a6d8ee36a5a9b63b88d0aa6d000aaa5a9b40028d0aa6d2ee6000d1963b980034652ee2342a9b4bb8aa96a6d
noncomputable def c1280tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1744843877) c1280tll c1280tlr
noncomputable def c1280trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5dda968d2dc776a5a34805daa968d20176342a34b71d8d0a8d2dc76aa5a34a3b88068daa000a85536e80028068daa0176000e28b71d80038a22ee201a36a8002d2d4dba
noncomputable def c1280trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x17601a153f71d806854fdc768552d1c05dd2d4b47dc774b52d1c00052d4717000001a14de3b8d2d4dda8ee28553768bb8d2d4dda00008551c5c05da154b47
noncomputable def c1280tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 805475536346) c1280trl c1280trr
noncomputable def c1280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2454708028302) c1280tl c1280tr
noncomputable def c1280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xb52caa5a96a21541a1401a00018000), (unpackWindows 9 3 5 0x6e3b01771dccbb9c7712ee200340028000), c1280t⟩
theorem c1280tll_closed : every (GhostNGram.checkLocal c1280M c1280S 2) c1280tll.values = true := by
  decide +kernel
theorem c1280tlr_closed : every (GhostNGram.checkLocal c1280M c1280S 2) c1280tlr.values = true := by
  decide +kernel
theorem c1280tl_closed : every (GhostNGram.checkLocal c1280M c1280S 2) c1280tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1744843877) c1280tll c1280tlr (by decide +kernel) c1280tll_closed c1280tlr_closed
theorem c1280trl_closed : every (GhostNGram.checkLocal c1280M c1280S 2) c1280trl.values = true := by
  decide +kernel
theorem c1280trr_closed : every (GhostNGram.checkLocal c1280M c1280S 2) c1280trr.values = true := by
  decide +kernel
theorem c1280tr_closed : every (GhostNGram.checkLocal c1280M c1280S 2) c1280tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 805475536346) c1280trl c1280trr (by decide +kernel) c1280trl_closed c1280trr_closed
theorem c1280t_closed : every (GhostNGram.checkLocal c1280M c1280S 2) c1280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2454708028302) c1280tl c1280tr (by decide +kernel) c1280tl_closed c1280tr_closed
noncomputable def c1280 : VerifiedNonhalting4 := ⟨c1280M,
  GhostNGram.check_neverHalts c1280M c1280S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1280t_closed)⟩
noncomputable def c1281M : Machine 4 := unpackMachine4 9013837437
noncomputable def c1281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc3e3cf8c3203c4ccd3f34f32
noncomputable def c1281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1281tl c1281tr
noncomputable def c1281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1281t⟩
theorem c1281tl_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281tl.values = true := by
  decide +kernel
theorem c1281tr_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281tr.values = true := by
  decide +kernel
theorem c1281t_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1281tl c1281tr (by decide +kernel) c1281tl_closed c1281tr_closed
noncomputable def c1281 : VerifiedNonhalting4 := ⟨c1281M,
  GhostNGram.check_neverHalts c1281M c1281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1281t_closed)⟩
noncomputable def c1282M : Machine 4 := unpackMachine4 9014157437
noncomputable def c1282tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5de32816d6a85227700000003281036aa45eaf2b59c50a8a0036a345eaf1b5a80689dc001a8bbea700005de7694001a0002a7000022ef180000000006000da80001800000001da52b5980038a0
noncomputable def c1282tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xdaaa28557000085214dc0da8e28557000a8522ea80002917796000a01a2ea80000068537000a8bbce38006c50a455000a0000e39b5aa15144d0000a428a05b5a807144d001a000d1540000d17796
noncomputable def c1282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 13673089) c1282tl c1282tr
noncomputable def c1282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x522e345d0a8807145df14295140e28429001a00018000), (unpackWindows 4 3 5 0x6d6a06d40068000), c1282t⟩
theorem c1282tl_closed : every (GhostNGram.checkLocal c1282M c1282S 2) c1282tl.values = true := by
  decide +kernel
theorem c1282tr_closed : every (GhostNGram.checkLocal c1282M c1282S 2) c1282tr.values = true := by
  decide +kernel
theorem c1282t_closed : every (GhostNGram.checkLocal c1282M c1282S 2) c1282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 13673089) c1282tl c1282tr (by decide +kernel) c1282tl_closed c1282tr_closed
noncomputable def c1282 : VerifiedNonhalting4 := ⟨c1282M,
  GhostNGram.check_neverHalts c1282M c1282S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1282t_closed)⟩
noncomputable def c1283M : Machine 4 := unpackMachine4 9014317437
noncomputable def c1283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33103c4f3c03f0031f3c3ff000c3c30fcc0c3c
noncomputable def c1283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf3e0c3c0cf33c8ff23f34c323cc8c3e
noncomputable def c1283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1283tl c1283tr
noncomputable def c1283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1283t⟩
theorem c1283tl_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283tl.values = true := by
  decide +kernel
theorem c1283tr_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283tr.values = true := by
  decide +kernel
theorem c1283t_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1283tl c1283tr (by decide +kernel) c1283tl_closed c1283tr_closed
noncomputable def c1283 : VerifiedNonhalting4 := ⟨c1283M,
  GhostNGram.check_neverHalts c1283M c1283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1283t_closed)⟩
noncomputable def c1284M : Machine 4 := unpackMachine4 10291437437
noncomputable def c1284t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cc3e3cf8fcd03c4ccd0008f3cffc0c3cfcc0030f0c0330f3c00fc
noncomputable def c1284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1284t⟩
theorem c1284t_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284t.values = true := by
  decide +kernel
noncomputable def c1284 : VerifiedNonhalting4 := ⟨c1284M,
  GhostNGram.check_neverHalts c1284M c1284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1284t_closed)⟩
noncomputable def c1285M : Machine 4 := unpackMachine4 10291757437
noncomputable def c1285tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c0fc3ff030f00f000c3c30fcc3cf0
noncomputable def c1285tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13ff3ffc03c7cfcfcf00fc33f03fc
noncomputable def c1285tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1285tll c1285tlr
noncomputable def c1285trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e03083c200f8002f334fcdff34302
noncomputable def c1285trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f3ff830f3c3ccfe0cf8f3e03f83fe
noncomputable def c1285tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1285trl c1285trr
noncomputable def c1285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1285tl c1285tr
noncomputable def c1285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1285t⟩
theorem c1285tll_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285tll.values = true := by
  decide +kernel
theorem c1285tlr_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285tlr.values = true := by
  decide +kernel
theorem c1285tl_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1285tll c1285tlr (by decide +kernel) c1285tll_closed c1285tlr_closed
theorem c1285trl_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285trl.values = true := by
  decide +kernel
theorem c1285trr_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285trr.values = true := by
  decide +kernel
theorem c1285tr_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1285trl c1285trr (by decide +kernel) c1285trl_closed c1285trr_closed
theorem c1285t_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1285tl c1285tr (by decide +kernel) c1285tl_closed c1285tr_closed
noncomputable def c1285 : VerifiedNonhalting4 := ⟨c1285M,
  GhostNGram.check_neverHalts c1285M c1285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1285t_closed)⟩
noncomputable def c1286M : Machine 4 := unpackMachine4 10292237437
noncomputable def c1286t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f30f8f3e3f340f133340023cf3ff030f3f3000c3c30f3c00fc
noncomputable def c1286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1286t⟩
theorem c1286t_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286t.values = true := by
  decide +kernel
noncomputable def c1286 : VerifiedNonhalting4 := ⟨c1286M,
  GhostNGram.check_neverHalts c1286M c1286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1286t_closed)⟩
noncomputable def c1287M : Machine 4 := unpackMachine4 10292557437
noncomputable def c1287t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f30f8f3e3f340f133340023cf3ff030f3f3000c3c30f3c00fc
noncomputable def c1287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1287t⟩
theorem c1287t_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287t.values = true := by
  decide +kernel
noncomputable def c1287 : VerifiedNonhalting4 := ⟨c1287M,
  GhostNGram.check_neverHalts c1287M c1287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1287t_closed)⟩
noncomputable def c1288M : Machine 4 := unpackMachine4 10293197437
noncomputable def c1288tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0cfcf0f0f3cfcf3cf0ffc3f3000c3c3003c0c3c
noncomputable def c1288tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1ffc7f3103c7cf130c7c310ff0ffcfff0f31
noncomputable def c1288tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1288tll c1288tlr
noncomputable def c1288trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c3efccbcf2ffcbfcd00cbccdfc34ccd3f37c32
noncomputable def c1288trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cc0ff03c30ff3f8ffe3cfbf3e33fbffe
noncomputable def c1288tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1288trl c1288trr
noncomputable def c1288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1288tl c1288tr
noncomputable def c1288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1288t⟩
theorem c1288tll_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288tll.values = true := by
  decide +kernel
theorem c1288tlr_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288tlr.values = true := by
  decide +kernel
theorem c1288tl_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1288tll c1288tlr (by decide +kernel) c1288tll_closed c1288tlr_closed
theorem c1288trl_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288trl.values = true := by
  decide +kernel
theorem c1288trr_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288trr.values = true := by
  decide +kernel
theorem c1288tr_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1288trl c1288trr (by decide +kernel) c1288trl_closed c1288trr_closed
theorem c1288t_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1288tl c1288tr (by decide +kernel) c1288tl_closed c1288tr_closed
noncomputable def c1288 : VerifiedNonhalting4 := ⟨c1288M,
  GhostNGram.check_neverHalts c1288M c1288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1288t_closed)⟩
noncomputable def c1289M : Machine 4 := unpackMachine4 10293357437
noncomputable def c1289tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3c03c3cf000c3c30fcc3ff0
noncomputable def c1289tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c43f13334ffc33f3cfc0ff3ffc
noncomputable def c1289tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1289tll c1289tlr
noncomputable def c1289trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fbcf2ffc803ef0c8f32ff3403230cbf32
noncomputable def c1289trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ffff830f3c3fcfe3cfbf3e33f8ffe
noncomputable def c1289tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1289trl c1289trr
noncomputable def c1289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1289tl c1289tr
noncomputable def c1289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1289t⟩
theorem c1289tll_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289tll.values = true := by
  decide +kernel
theorem c1289tlr_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289tlr.values = true := by
  decide +kernel
theorem c1289tl_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1289tll c1289tlr (by decide +kernel) c1289tll_closed c1289tlr_closed
theorem c1289trl_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289trl.values = true := by
  decide +kernel
theorem c1289trr_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289trr.values = true := by
  decide +kernel
theorem c1289tr_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1289trl c1289trr (by decide +kernel) c1289trl_closed c1289trr_closed
theorem c1289t_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1289tl c1289tr (by decide +kernel) c1289tl_closed c1289tr_closed
noncomputable def c1289 : VerifiedNonhalting4 := ⟨c1289M,
  GhostNGram.check_neverHalts c1289M c1289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1289t_closed)⟩
noncomputable def c1290M : Machine 4 := unpackMachine4 10293837437
noncomputable def c1290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff03fc3ff0cfcfcf00fcf3f3c3cffc0c3c03c0030f0c3f30f3c0f3c
noncomputable def c1290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0f33fbc3e3cf8ffe00fbfcd00cbccd0fc4ccd3f34c3e
noncomputable def c1290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1290tl c1290tr
noncomputable def c1290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1290t⟩
theorem c1290tl_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290tl.values = true := by
  decide +kernel
theorem c1290tr_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290tr.values = true := by
  decide +kernel
theorem c1290t_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1290tl c1290tr (by decide +kernel) c1290tl_closed c1290tr_closed
noncomputable def c1290 : VerifiedNonhalting4 := ⟨c1290M,
  GhostNGram.check_neverHalts c1290M c1290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1290t_closed)⟩
noncomputable def c1291M : Machine 4 := unpackMachine4 10293997437
noncomputable def c1291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f30f8f3e3f340f133340323cf3ff030f3f3000c3c30f3c00fc
noncomputable def c1291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1291t⟩
theorem c1291t_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291t.values = true := by
  decide +kernel
noncomputable def c1291 : VerifiedNonhalting4 := ⟨c1291M,
  GhostNGram.check_neverHalts c1291M c1291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1291t_closed)⟩
noncomputable def c1292M : Machine 4 := unpackMachine4 10294157437
noncomputable def c1292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc3e3cf80f23334fcd00c83f2
noncomputable def c1292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1292tl c1292tr
noncomputable def c1292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1292t⟩
theorem c1292tl_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292tl.values = true := by
  decide +kernel
theorem c1292tr_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292tr.values = true := by
  decide +kernel
theorem c1292t_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1292tl c1292tr (by decide +kernel) c1292tl_closed c1292tr_closed
noncomputable def c1292 : VerifiedNonhalting4 := ⟨c1292M,
  GhostNGram.check_neverHalts c1292M c1292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1292t_closed)⟩
noncomputable def c1293M : Machine 4 := unpackMachine4 14259277437
noncomputable def c1293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff3ffcf3f00fc33f03fc30f0ff0ffc0cf000c3c30f3c3c3c
noncomputable def c1293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc30333f8ffe0cfcfcdff37ccd0fc4ccd0f34c3e
noncomputable def c1293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1293tl c1293tr
noncomputable def c1293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1293t⟩
theorem c1293tl_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293tl.values = true := by
  decide +kernel
theorem c1293tr_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293tr.values = true := by
  decide +kernel
theorem c1293t_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1293tl c1293tr (by decide +kernel) c1293tl_closed c1293tr_closed
noncomputable def c1293 : VerifiedNonhalting4 := ⟨c1293M,
  GhostNGram.check_neverHalts c1293M c1293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1293t_closed)⟩
noncomputable def c1294M : Machine 4 := unpackMachine4 14899277437
noncomputable def c1294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff00f1f3f00fc33f0ffc30f0ff0ffc0cf000c3c30f3c3c3c
noncomputable def c1294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f0ccfcfefff833f30f8fcdff37ccd3fc4ccd0f37c3e
noncomputable def c1294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1294tl c1294tr
noncomputable def c1294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1294t⟩
theorem c1294tl_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294tl.values = true := by
  decide +kernel
theorem c1294tr_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294tr.values = true := by
  decide +kernel
theorem c1294t_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1294tl c1294tr (by decide +kernel) c1294tl_closed c1294tr_closed
noncomputable def c1294 : VerifiedNonhalting4 := ⟨c1294M,
  GhostNGram.check_neverHalts c1294M c1294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1294t_closed)⟩
noncomputable def c1295M : Machine 4 := unpackMachine4 15411277437
noncomputable def c1295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4cfcf3f3c3c00c3c3030f00fc
noncomputable def c1295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ef3c4ccdf337c3e
noncomputable def c1295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1295tl c1295tr
noncomputable def c1295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1295t⟩
theorem c1295tl_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tl.values = true := by
  decide +kernel
theorem c1295tr_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tr.values = true := by
  decide +kernel
theorem c1295t_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1295tl c1295tr (by decide +kernel) c1295tl_closed c1295tr_closed
noncomputable def c1295 : VerifiedNonhalting4 := ⟨c1295M,
  GhostNGram.check_neverHalts c1295M c1295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1295t_closed)⟩
noncomputable def c1296M : Machine 4 := unpackMachine4 16692557437
noncomputable def c1296tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3ff030f00f000c3c30fcc3cf0
noncomputable def c1296tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ffcfff3cfcfcf00fc33f03fc
noncomputable def c1296tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1296tll c1296tlr
noncomputable def c1296trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0bcc23f0bfcd3337ccd3f34cc2
noncomputable def c1296trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfccfe0cf8f3efcf8ffe
noncomputable def c1296tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1296trl c1296trr
noncomputable def c1296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1296tl c1296tr
noncomputable def c1296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1296t⟩
theorem c1296tll_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296tll.values = true := by
  decide +kernel
theorem c1296tlr_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296tlr.values = true := by
  decide +kernel
theorem c1296tl_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1296tll c1296tlr (by decide +kernel) c1296tll_closed c1296tlr_closed
theorem c1296trl_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296trl.values = true := by
  decide +kernel
theorem c1296trr_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296trr.values = true := by
  decide +kernel
theorem c1296tr_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1296trl c1296trr (by decide +kernel) c1296trl_closed c1296trr_closed
theorem c1296t_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1296tl c1296tr (by decide +kernel) c1296tl_closed c1296tr_closed
noncomputable def c1296 : VerifiedNonhalting4 := ⟨c1296M,
  GhostNGram.check_neverHalts c1296M c1296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1296t_closed)⟩
noncomputable def c1297M : Machine 4 := unpackMachine4 16692717437
noncomputable def c1297t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3334cc230f80fc00c3c3030f00f1
noncomputable def c1297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1297t⟩
theorem c1297t_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297t.values = true := by
  decide +kernel
noncomputable def c1297 : VerifiedNonhalting4 := ⟨c1297M,
  GhostNGram.check_neverHalts c1297M c1297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1297t_closed)⟩
noncomputable def c1298M : Machine 4 := unpackMachine4 16693037437
noncomputable def c1298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f30f8cf2f3c833f33340fc03c4c3c00c3c30f0f3ccd
noncomputable def c1298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1298t⟩
theorem c1298t_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298t.values = true := by
  decide +kernel
noncomputable def c1298 : VerifiedNonhalting4 := ⟨c1298M,
  GhostNGram.check_neverHalts c1298M c1298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1298t_closed)⟩
noncomputable def c1299M : Machine 4 := unpackMachine4 16693197437
noncomputable def c1299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c7c0d33340fc00c3c3030f3c31
noncomputable def c1299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3f33cbcf230fbc3f
noncomputable def c1299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1299tl c1299tr
noncomputable def c1299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1299t⟩
theorem c1299tl_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299tl.values = true := by
  decide +kernel
theorem c1299tr_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299tr.values = true := by
  decide +kernel
theorem c1299t_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1299tl c1299tr (by decide +kernel) c1299tl_closed c1299tr_closed
noncomputable def c1299 : VerifiedNonhalting4 := ⟨c1299M,
  GhostNGram.check_neverHalts c1299M c1299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1299t_closed)⟩
noncomputable def c1300M : Machine 4 := unpackMachine4 16693357437
noncomputable def c1300tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4cfcf3f3c3c00c3c3030f00fc
noncomputable def c1300tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ef334cf2f3cbc3e
noncomputable def c1300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1300tl c1300tr
noncomputable def c1300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1300t⟩
theorem c1300tl_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300tl.values = true := by
  decide +kernel
theorem c1300tr_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300tr.values = true := by
  decide +kernel
theorem c1300t_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1300tl c1300tr (by decide +kernel) c1300tl_closed c1300tr_closed
noncomputable def c1300 : VerifiedNonhalting4 := ⟨c1300M,
  GhostNGram.check_neverHalts c1300M c1300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1300t_closed)⟩
noncomputable def c1301M : Machine 4 := unpackMachine4 16693837437
noncomputable def c1301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3c3c00c3c3030f00fc
noncomputable def c1301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f30f833f3cfccf203c4ccdf337cf2
noncomputable def c1301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1301tl c1301tr
noncomputable def c1301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1301t⟩
theorem c1301tl_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301tl.values = true := by
  decide +kernel
theorem c1301tr_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301tr.values = true := by
  decide +kernel
theorem c1301t_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1301tl c1301tr (by decide +kernel) c1301tl_closed c1301tr_closed
noncomputable def c1301 : VerifiedNonhalting4 := ⟨c1301M,
  GhostNGram.check_neverHalts c1301M c1301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1301t_closed)⟩
noncomputable def c1302M : Machine 4 := unpackMachine4 16694157437
noncomputable def c1302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf10fc4ffcf3f03fcfff3c3c03f03f000c3c3030f0cfc
noncomputable def c1302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffffe0ff8ffe0cffff230fbcf2f334cf23fc8cfe
noncomputable def c1302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1302tl c1302tr
noncomputable def c1302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1302t⟩
theorem c1302tl_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302tl.values = true := by
  decide +kernel
theorem c1302tr_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302tr.values = true := by
  decide +kernel
theorem c1302t_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1302tl c1302tr (by decide +kernel) c1302tl_closed c1302tr_closed
noncomputable def c1302 : VerifiedNonhalting4 := ⟨c1302M,
  GhostNGram.check_neverHalts c1302M c1302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1302t_closed)⟩
noncomputable def c1303M : Machine 4 := unpackMachine4 16694317437
noncomputable def c1303tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c4ccd0ff0ffcfff00fc33f0c3c00c3c30f0f3cfc
noncomputable def c1303tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcf3ffcfc3ff33fbcfe33cbcf230f833f
noncomputable def c1303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1303tl c1303tr
noncomputable def c1303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1303t⟩
theorem c1303tl_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303tl.values = true := by
  decide +kernel
theorem c1303tr_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303tr.values = true := by
  decide +kernel
theorem c1303t_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1303tl c1303tr (by decide +kernel) c1303tl_closed c1303tr_closed
noncomputable def c1303 : VerifiedNonhalting4 := ⟨c1303M,
  GhostNGram.check_neverHalts c1303M c1303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1303t_closed)⟩
noncomputable def c1304M : Machine 4 := unpackMachine4 18483277437
noncomputable def c1304tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3ff030f00f000c3c30fcc3cf0
noncomputable def c1304tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ffcfff3cfcfcf00fc33f03fc
noncomputable def c1304tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1304tll c1304tlr
noncomputable def c1304trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf833e3cfbfcd3337ccd3f34c3e
noncomputable def c1304trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcfc33ff8cc3f30ffc3
noncomputable def c1304tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1304trl c1304trr
noncomputable def c1304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1304tl c1304tr
noncomputable def c1304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1304t⟩
theorem c1304tll_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304tll.values = true := by
  decide +kernel
theorem c1304tlr_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304tlr.values = true := by
  decide +kernel
theorem c1304tl_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1304tll c1304tlr (by decide +kernel) c1304tll_closed c1304tlr_closed
theorem c1304trl_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304trl.values = true := by
  decide +kernel
theorem c1304trr_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304trr.values = true := by
  decide +kernel
theorem c1304tr_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1304trl c1304trr (by decide +kernel) c1304trl_closed c1304trr_closed
theorem c1304t_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1304tl c1304tr (by decide +kernel) c1304tl_closed c1304tr_closed
noncomputable def c1304 : VerifiedNonhalting4 := ⟨c1304M,
  GhostNGram.check_neverHalts c1304M c1304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1304t_closed)⟩
noncomputable def c1305M : Machine 4 := unpackMachine4 18803277437
noncomputable def c1305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4cfcf3f3c3c00c3c3030f00fc
noncomputable def c1305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfccf3f334c3ef0fbcf3
noncomputable def c1305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1305tl c1305tr
noncomputable def c1305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1305t⟩
theorem c1305tl_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305tl.values = true := by
  decide +kernel
theorem c1305tr_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305tr.values = true := by
  decide +kernel
theorem c1305t_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1305tl c1305tr (by decide +kernel) c1305tl_closed c1305tr_closed
noncomputable def c1305 : VerifiedNonhalting4 := ⟨c1305M,
  GhostNGram.check_neverHalts c1305M c1305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1305t_closed)⟩
noncomputable def c1306M : Machine 4 := unpackMachine4 19123277437
noncomputable def c1306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf10fc4ffcf3f03fcfff3c3c03f03f000c3c3030f0cfc
noncomputable def c1306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffff3f3ccff30cfcffefff8cfef334c3e0ff8cf3
noncomputable def c1306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1306tl c1306tr
noncomputable def c1306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1306t⟩
theorem c1306tl_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306tl.values = true := by
  decide +kernel
theorem c1306tr_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306tr.values = true := by
  decide +kernel
theorem c1306t_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1306tl c1306tr (by decide +kernel) c1306tl_closed c1306tr_closed
noncomputable def c1306 : VerifiedNonhalting4 := ⟨c1306M,
  GhostNGram.check_neverHalts c1306M c1306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1306t_closed)⟩
noncomputable def c1307M : Machine 4 := unpackMachine4 20531277437
noncomputable def c1307tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f03fc03f0f3cfcf0cfc30f3cf0ffc3f3000c3c3003c3c3c
noncomputable def c1307tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f3ff8f3e33f833fff37ccd3f343f1fff00f13334c3e
noncomputable def c1307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1307tl c1307tr
noncomputable def c1307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1307t⟩
theorem c1307tl_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307tl.values = true := by
  decide +kernel
theorem c1307tr_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307tr.values = true := by
  decide +kernel
theorem c1307t_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1307tl c1307tr (by decide +kernel) c1307tl_closed c1307tr_closed
noncomputable def c1307 : VerifiedNonhalting4 := ⟨c1307M,
  GhostNGram.check_neverHalts c1307M c1307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1307t_closed)⟩
noncomputable def c1308M : Machine 4 := unpackMachine4 21811277437
noncomputable def c1308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf833f3f340f13334c3e3cf3ff030f3f3000c3c30f3c00fc
noncomputable def c1308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1308t⟩
theorem c1308t_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308t.values = true := by
  decide +kernel
noncomputable def c1308 : VerifiedNonhalting4 := ⟨c1308M,
  GhostNGram.check_neverHalts c1308M c1308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1308t_closed)⟩
noncomputable def c1309M : Machine 4 := unpackMachine4 23091757437
noncomputable def c1309tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f03f0ffc00f000c3c30fcc3cf0
noncomputable def c1309tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc3cf3f3c03f3cfc
noncomputable def c1309tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c1309tll c1309tlr
noncomputable def c1309trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f80c200f8fcd0fc4ccdf337fcd
noncomputable def c1309trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffcfe3cf80fe33f8ffe
noncomputable def c1309tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1309trl c1309trr
noncomputable def c1309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1309tl c1309tr
noncomputable def c1309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1309t⟩
theorem c1309tll_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309tll.values = true := by
  decide +kernel
theorem c1309tlr_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309tlr.values = true := by
  decide +kernel
theorem c1309tl_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c1309tll c1309tlr (by decide +kernel) c1309tll_closed c1309tlr_closed
theorem c1309trl_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309trl.values = true := by
  decide +kernel
theorem c1309trr_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309trr.values = true := by
  decide +kernel
theorem c1309tr_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1309trl c1309trr (by decide +kernel) c1309trl_closed c1309trr_closed
theorem c1309t_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1309tl c1309tr (by decide +kernel) c1309tl_closed c1309tr_closed
noncomputable def c1309 : VerifiedNonhalting4 := ⟨c1309M,
  GhostNGram.check_neverHalts c1309M c1309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1309t_closed)⟩
noncomputable def c1310M : Machine 4 := unpackMachine4 23091917437
noncomputable def c1310t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf3e00fc0c23334fcd30f80fc30f0f3cf3c0030f0c3f30ffc00f1
noncomputable def c1310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1310t⟩
theorem c1310t_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310t.values = true := by
  decide +kernel
noncomputable def c1310 : VerifiedNonhalting4 := ⟨c1310M,
  GhostNGram.check_neverHalts c1310M c1310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1310t_closed)⟩
noncomputable def c1311M : Machine 4 := unpackMachine4 23092237437
noncomputable def c1311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcc3e3cf8fcd03c4ccd0308f3cffc0c3cfcc0030f0c0330f3c00fc
noncomputable def c1311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1311t⟩
theorem c1311t_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311t.values = true := by
  decide +kernel
noncomputable def c1311 : VerifiedNonhalting4 := ⟨c1311M,
  GhostNGram.check_neverHalts c1311M c1311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1311t_closed)⟩
noncomputable def c1312M : Machine 4 := unpackMachine4 23092557437
noncomputable def c1312tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcc3e3cf83023334fcd00080c2
noncomputable def c1312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1312tl c1312tr
noncomputable def c1312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1312t⟩
theorem c1312tl_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312tl.values = true := by
  decide +kernel
theorem c1312tr_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312tr.values = true := by
  decide +kernel
theorem c1312t_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1312tl c1312tr (by decide +kernel) c1312tl_closed c1312tr_closed
noncomputable def c1312 : VerifiedNonhalting4 := ⟨c1312M,
  GhostNGram.check_neverHalts c1312M c1312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1312t_closed)⟩
noncomputable def c1313M : Machine 4 := unpackMachine4 23093037437
noncomputable def c1313t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f30f8f3e3f340f133340f23cf3ff030f3f3000c3c30f3c00fc
noncomputable def c1313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1313t⟩
theorem c1313t_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313t.values = true := by
  decide +kernel
noncomputable def c1313 : VerifiedNonhalting4 := ⟨c1313M,
  GhostNGram.check_neverHalts c1313M c1313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1313t_closed)⟩
noncomputable def c1314M : Machine 4 := unpackMachine4 23093197437
noncomputable def c1314tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf130f0f3c03f3cf000c3c30fcc3ff0
noncomputable def c1314tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf3e00fc0f23c34ccd3f34c3e
noncomputable def c1314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1314tl c1314tr
noncomputable def c1314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1314t⟩
theorem c1314tl_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314tl.values = true := by
  decide +kernel
theorem c1314tr_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314tr.values = true := by
  decide +kernel
theorem c1314t_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1314tl c1314tr (by decide +kernel) c1314tl_closed c1314tr_closed
noncomputable def c1314 : VerifiedNonhalting4 := ⟨c1314M,
  GhostNGram.check_neverHalts c1314M c1314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1314t_closed)⟩
noncomputable def c1315M : Machine 4 := unpackMachine4 23093357437
noncomputable def c1315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f30f8f3e3f340f133340f23cf3ff030f3f3000c3c30f3c00fc
noncomputable def c1315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1315t⟩
theorem c1315t_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315t.values = true := by
  decide +kernel
noncomputable def c1315 : VerifiedNonhalting4 := ⟨c1315M,
  GhostNGram.check_neverHalts c1315M c1315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1315t_closed)⟩
noncomputable def c1316M : Machine 4 := unpackMachine4 23093517437
noncomputable def c1316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff03fc3ff0cfcfcf00fcf3f3c3cffc0c3cf3c0030f0c3f300fc0f3c
noncomputable def c1316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcffe33fbcfe30fcf3e03c8c3e3f343f13337ccdff340fe
noncomputable def c1316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1316tl c1316tr
noncomputable def c1316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1316t⟩
theorem c1316tl_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316tl.values = true := by
  decide +kernel
theorem c1316tr_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316tr.values = true := by
  decide +kernel
theorem c1316t_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1316tl c1316tr (by decide +kernel) c1316tl_closed c1316tr_closed
noncomputable def c1316 : VerifiedNonhalting4 := ⟨c1316M,
  GhostNGram.check_neverHalts c1316M c1316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1316t_closed)⟩
noncomputable def c1317M : Machine 4 := unpackMachine4 23093837437
noncomputable def c1317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff03fc3ff0cfcfcf00fcf3f3c3cffc0c3cf3c0030f0c3f300fc0f3c
noncomputable def c1317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3ff3f80fe33f8ffe30fbfcd03cbccd0fc4ccd3f34f3e
noncomputable def c1317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1317tl c1317tr
noncomputable def c1317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1317t⟩
theorem c1317tl_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317tl.values = true := by
  decide +kernel
theorem c1317tr_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317tr.values = true := by
  decide +kernel
theorem c1317t_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1317tl c1317tr (by decide +kernel) c1317tl_closed c1317tr_closed
noncomputable def c1317 : VerifiedNonhalting4 := ⟨c1317M,
  GhostNGram.check_neverHalts c1317M c1317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1317t_closed)⟩
noncomputable def c1318M : Machine 4 := unpackMachine4 23093997437
noncomputable def c1318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff03fc3ff0cfcfcf00fcf3f3c3cffc0c3cf3c0030f0c3f300fc0f3c
noncomputable def c1318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3ff3f80fe33f8ffe30fbfcd03cbccd0fc4ccd3f34f3e
noncomputable def c1318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1318tl c1318tr
noncomputable def c1318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1318t⟩
theorem c1318tl_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318tl.values = true := by
  decide +kernel
theorem c1318tr_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318tr.values = true := by
  decide +kernel
theorem c1318t_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1318tl c1318tr (by decide +kernel) c1318tl_closed c1318tr_closed
noncomputable def c1318 : VerifiedNonhalting4 := ⟨c1318M,
  GhostNGram.check_neverHalts c1318M c1318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1318t_closed)⟩
noncomputable def c1319M : Machine 4 := unpackMachine4 23094157437
noncomputable def c1319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcc3e3cf80f23334fcd0fc80fc30f0f3cf3c0030f0c3f30ffc00f1
noncomputable def c1319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1319t⟩
theorem c1319t_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319t.values = true := by
  decide +kernel
noncomputable def c1319 : VerifiedNonhalting4 := ⟨c1319M,
  GhostNGram.check_neverHalts c1319M c1319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1319t_closed)⟩
noncomputable def c1320M : Machine 4 := unpackMachine4 24563277437
noncomputable def c1320tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf3ff030f3c3c03c3cf000c3c30fcc03f0
noncomputable def c1320tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340f10fc4ccd0ff0ffc03f0cfcf3f3ffc
noncomputable def c1320tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1320tll c1320tlr
noncomputable def c1320trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ccfe0ff8ffe0cf8f3eff3403e30f80fe
noncomputable def c1320trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0cfcf3ffcfccff
noncomputable def c1320tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c1320trl c1320trr
noncomputable def c1320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1320tl c1320tr
noncomputable def c1320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1320t⟩
theorem c1320tll_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320tll.values = true := by
  decide +kernel
theorem c1320tlr_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320tlr.values = true := by
  decide +kernel
theorem c1320tl_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1320tll c1320tlr (by decide +kernel) c1320tll_closed c1320tlr_closed
theorem c1320trl_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320trl.values = true := by
  decide +kernel
theorem c1320trr_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320trr.values = true := by
  decide +kernel
theorem c1320tr_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c1320trl c1320trr (by decide +kernel) c1320trl_closed c1320trr_closed
theorem c1320t_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1320tl c1320tr (by decide +kernel) c1320tl_closed c1320tr_closed
noncomputable def c1320 : VerifiedNonhalting4 := ⟨c1320M,
  GhostNGram.check_neverHalts c1320M c1320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1320t_closed)⟩
noncomputable def c1321M : Machine 4 := unpackMachine4 25139277437
noncomputable def c1321tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf130f0f3c03f3cf000c3c30fcc3ff0
noncomputable def c1321tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0f300fcc3e3c34ccd3f34f3e
noncomputable def c1321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1321tl c1321tr
noncomputable def c1321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1321t⟩
theorem c1321tl_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321tl.values = true := by
  decide +kernel
theorem c1321tr_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321tr.values = true := by
  decide +kernel
theorem c1321t_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1321tl c1321tr (by decide +kernel) c1321tl_closed c1321tr_closed
noncomputable def c1321 : VerifiedNonhalting4 := ⟨c1321M,
  GhostNGram.check_neverHalts c1321M c1321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1321t_closed)⟩
noncomputable def c1322M : Machine 4 := unpackMachine4 25203277437
noncomputable def c1322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cf80f33f340f13334c3e3cf3ff030f3f3000c3c30f3c00fc
noncomputable def c1322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1322t⟩
theorem c1322t_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322t.values = true := by
  decide +kernel
noncomputable def c1322 : VerifiedNonhalting4 := ⟨c1322M,
  GhostNGram.check_neverHalts c1322M c1322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1322t_closed)⟩
noncomputable def c1323M : Machine 4 := unpackMachine4 1075941437
noncomputable def c1323tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c40fcf0c7cf000c3c3033c0c3c
noncomputable def c1323tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfc0230f8ffd33f7cfd0ff7ffd
noncomputable def c1323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1323tl c1323tr
noncomputable def c1323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1323t⟩
theorem c1323tl_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323tl.values = true := by
  decide +kernel
theorem c1323tr_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323tr.values = true := by
  decide +kernel
theorem c1323t_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1323tl c1323tr (by decide +kernel) c1323tl_closed c1323tr_closed
noncomputable def c1323 : VerifiedNonhalting4 := ⟨c1323M,
  GhostNGram.check_neverHalts c1323M c1323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1323t_closed)⟩
noncomputable def c1324M : Machine 4 := unpackMachine4 10292741437
noncomputable def c1324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3103c4cfcf3f03fc30f3c3c00c3c3003c00fc
noncomputable def c1324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fc3e33f8c0ff00803ef0f4cfdf3f4c3e
noncomputable def c1324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1324tl c1324tr
noncomputable def c1324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1324t⟩
theorem c1324tl_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324tl.values = true := by
  decide +kernel
theorem c1324tr_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324tr.values = true := by
  decide +kernel
theorem c1324t_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1324tl c1324tr (by decide +kernel) c1324tl_closed c1324tr_closed
noncomputable def c1324 : VerifiedNonhalting4 := ⟨c1324M,
  GhostNGram.check_neverHalts c1324M c1324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1324t_closed)⟩
noncomputable def c1325M : Machine 4 := unpackMachine4 23092741437
noncomputable def c1325tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3c31f3f03fc3ff3c3c03f03f000c3c3030f0cfc
noncomputable def c1325tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f33fbcfe3ffbc0230f8cfd0fc7c3df3f40fe
noncomputable def c1325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1325tl c1325tr
noncomputable def c1325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1325t⟩
theorem c1325tl_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325tl.values = true := by
  decide +kernel
theorem c1325tr_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325tr.values = true := by
  decide +kernel
theorem c1325t_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1325tl c1325tr (by decide +kernel) c1325tl_closed c1325tr_closed
noncomputable def c1325 : VerifiedNonhalting4 := ⟨c1325M,
  GhostNGram.check_neverHalts c1325M c1325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1325t_closed)⟩
noncomputable def c1326M : Machine 4 := unpackMachine4 565541437
noncomputable def c1326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00cc3ef0fbcfdf0f4cfdf0cbc3133f3cfcf0f0030f0c0c3c03f00f1
noncomputable def c1326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1326t⟩
theorem c1326t_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326t.values = true := by
  decide +kernel
noncomputable def c1326 : VerifiedNonhalting4 := ⟨c1326M,
  GhostNGram.check_neverHalts c1326M c1326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1326t_closed)⟩
noncomputable def c1327M : Machine 4 := unpackMachine4 1205541437
noncomputable def c1327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c1327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3330f8cfef3fbcfd03c7c3d33f7c32
noncomputable def c1327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1327tl c1327tr
noncomputable def c1327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1327t⟩
theorem c1327tl_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327tl.values = true := by
  decide +kernel
theorem c1327tr_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327tr.values = true := by
  decide +kernel
theorem c1327t_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1327tl c1327tr (by decide +kernel) c1327tl_closed c1327tr_closed
noncomputable def c1327 : VerifiedNonhalting4 := ⟨c1327M,
  GhostNGram.check_neverHalts c1327M c1327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1327t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part179
