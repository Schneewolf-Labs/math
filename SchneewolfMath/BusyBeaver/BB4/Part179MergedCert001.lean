import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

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

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part179
noncomputable def c1328M : Machine 4 := unpackMachine4 10294341437
noncomputable def c1328tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3c03f0c3cf0f0f3c03c3cf000c3c30fcc3ff0
noncomputable def c1328tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc40f1f3c43f1fff3c31f3f03fc3ff3f31
noncomputable def c1328tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1328tll c1328tlr
noncomputable def c1328trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0fbf32f3cbff23ff7ffdfcf4cfdf3f7c32
noncomputable def c1328trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcff3f8ffe3cfbf3e33fbffe
noncomputable def c1328tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1328trl c1328trr
noncomputable def c1328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1328tl c1328tr
noncomputable def c1328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1328t⟩
theorem c1328tll_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328tll.values = true := by
  decide +kernel
theorem c1328tlr_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328tlr.values = true := by
  decide +kernel
theorem c1328tl_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1328tll c1328tlr (by decide +kernel) c1328tll_closed c1328tlr_closed
theorem c1328trl_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328trl.values = true := by
  decide +kernel
theorem c1328trr_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328trr.values = true := by
  decide +kernel
theorem c1328tr_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1328trl c1328trr (by decide +kernel) c1328trl_closed c1328trr_closed
theorem c1328t_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1328tl c1328tr (by decide +kernel) c1328tl_closed c1328tr_closed
noncomputable def c1328 : VerifiedNonhalting4 := ⟨c1328M,
  GhostNGram.check_neverHalts c1328M c1328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1328t_closed)⟩
noncomputable def c1329M : Machine 4 := unpackMachine4 23094341437
noncomputable def c1329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3c31f3f03fc3ff3c3c03f03f000c3c3030f0cfc
noncomputable def c1329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff0ff8ffefffbc3230f8cfd0fc7c3df3f4cfe
noncomputable def c1329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1329tl c1329tr
noncomputable def c1329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1329t⟩
theorem c1329tl_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329tl.values = true := by
  decide +kernel
theorem c1329tr_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329tr.values = true := by
  decide +kernel
theorem c1329t_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1329tl c1329tr (by decide +kernel) c1329tl_closed c1329tr_closed
noncomputable def c1329 : VerifiedNonhalting4 := ⟨c1329M,
  GhostNGram.check_neverHalts c1329M c1329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1329t_closed)⟩
noncomputable def c1330M : Machine 4 := unpackMachine4 2614197437
noncomputable def c1330tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3f730fd303f7c031003c7c0fd003f0f3f00c0f033f0000c0f030ccfc0c031
noncomputable def c1330tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333cf3cf3cf00ff03fb300f0cf3f30320c0f83ffd33ff7cffdcfff4c0fe
noncomputable def c1330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c1330tl c1330tr
noncomputable def c1330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c1330t⟩
theorem c1330tl_closed : every (GhostNGram.checkLocal c1330M c1330S 2) c1330tl.values = true := by
  decide +kernel
theorem c1330tr_closed : every (GhostNGram.checkLocal c1330M c1330S 2) c1330tr.values = true := by
  decide +kernel
theorem c1330t_closed : every (GhostNGram.checkLocal c1330M c1330S 2) c1330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c1330tl c1330tr (by decide +kernel) c1330tl_closed c1330tr_closed
noncomputable def c1330 : VerifiedNonhalting4 := ⟨c1330M,
  GhostNGram.check_neverHalts c1330M c1330S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1330t_closed)⟩
noncomputable def c1331M : Machine 4 := unpackMachine4 15412597437
noncomputable def c1331t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f30fbc3ef3f40f133f7c02f3f00fc33f0c3c00c3c30f0f3c31
noncomputable def c1331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1331t⟩
theorem c1331t_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331t.values = true := by
  decide +kernel
noncomputable def c1331 : VerifiedNonhalting4 := ⟨c1331M,
  GhostNGram.check_neverHalts c1331M c1331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1331t_closed)⟩
noncomputable def c1332M : Machine 4 := unpackMachine4 15414197437
noncomputable def c1332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3c3c00c3c3030f00fc
noncomputable def c1332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f30f8cfef3fbcfdf0c40f133f7c32
noncomputable def c1332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1332tl c1332tr
noncomputable def c1332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1332t⟩
theorem c1332tl_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332tl.values = true := by
  decide +kernel
theorem c1332tr_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332tr.values = true := by
  decide +kernel
theorem c1332t_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1332tl c1332tr (by decide +kernel) c1332tl_closed c1332tr_closed
noncomputable def c1332 : VerifiedNonhalting4 := ⟨c1332M,
  GhostNGram.check_neverHalts c1332M c1332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1332t_closed)⟩
noncomputable def c1333M : Machine 4 := unpackMachine4 24499317437
noncomputable def c1333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0fffc3f0f0cc3f03fc3fd03f4cfd03f0030f0c0c3c03c4c3e
noncomputable def c1333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1333t⟩
theorem c1333t_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333t.values = true := by
  decide +kernel
noncomputable def c1333 : VerifiedNonhalting4 := ⟨c1333M,
  GhostNGram.check_neverHalts c1333M c1333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1333t_closed)⟩
noncomputable def c1334M : Machine 4 := unpackMachine4 25139317437
noncomputable def c1334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc3f3f0ffcff3ff40f133f4c3c00c3c3003f0c3e
noncomputable def c1334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1334t⟩
theorem c1334t_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334t.values = true := by
  decide +kernel
noncomputable def c1334 : VerifiedNonhalting4 := ⟨c1334M,
  GhostNGram.check_neverHalts c1334M c1334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1334t_closed)⟩
noncomputable def c1335M : Machine 4 := unpackMachine4 51349437
noncomputable def c1335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc30f3c3c00c3c300fc00fc
noncomputable def c1335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffe33f83fe3ffbcfd03c43f133f4c3e
noncomputable def c1335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1335tl c1335tr
noncomputable def c1335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1335t⟩
theorem c1335tl_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335tl.values = true := by
  decide +kernel
theorem c1335tr_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335tr.values = true := by
  decide +kernel
theorem c1335t_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1335tl c1335tr (by decide +kernel) c1335tl_closed c1335tr_closed
noncomputable def c1335 : VerifiedNonhalting4 := ⟨c1335M,
  GhostNGram.check_neverHalts c1335M c1335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1335t_closed)⟩
noncomputable def c1336M : Machine 4 := unpackMachine4 1331357437
noncomputable def c1336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccfd30f80fc00c3c3030f00f1
noncomputable def c1336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1336t⟩
theorem c1336t_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336t.values = true := by
  decide +kernel
noncomputable def c1336 : VerifiedNonhalting4 := ⟨c1336M,
  GhostNGram.check_neverHalts c1336M c1336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1336t_closed)⟩
noncomputable def c1337M : Machine 4 := unpackMachine4 3187357437
noncomputable def c1337tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf130f0f3c03f3cf000c3c30fcc3ff0
noncomputable def c1337tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf000c3030f0cc3e33f43fd3ff4f3e
noncomputable def c1337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1337tl c1337tr
noncomputable def c1337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1337t⟩
theorem c1337tl_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337tl.values = true := by
  decide +kernel
theorem c1337tr_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337tr.values = true := by
  decide +kernel
theorem c1337t_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1337tl c1337tr (by decide +kernel) c1337tl_closed c1337tr_closed
noncomputable def c1337 : VerifiedNonhalting4 := ⟨c1337M,
  GhostNGram.check_neverHalts c1337M c1337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1337t_closed)⟩
noncomputable def c1338M : Machine 4 := unpackMachine4 3891357437
noncomputable def c1338tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3e601c6ac0f338071ab09cce01c6ac0007c6b19a4001e000269000780719a4000001c6ac00000e297947ce60000e30000000979403e6000060000000001803cce0000602733800018099e60000e300005629794
noncomputable def c1338tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2679c6b13d499e601c4f51f3980713d49ccf58d67100f98e359c43ccf58d67100f9d6359c43cce38d671273380039c403e6000e7100f9c6b1ab03ccf1ac6ac2733c6b1ab03cce000e7127338e359c4
noncomputable def c1338tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 74128048) c1338tll c1338tlr
noncomputable def c1338trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7cd8000e2b800600038ae99d8000e2b8007d6355cd001e000d7340078e355cd000a000123a679d63559d99e638d5675f398e3559d99e6000d6740000003281000038d4a0400056352817ce6000d675f39d63559d
noncomputable def c1338trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xf9c6ab64f3ccf1aad93e733c6ab64f9cce01ad93c00046ab63f3cce01ad93c0f9806b64f000b1ac5359f3656358ae000a01c535800656358ae99d838d62b9f360e358ae99d958d62b8000006b63f
noncomputable def c1338tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1625512110) c1338trl c1338trr
noncomputable def c1338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2145812943828) c1338tl c1338tr
noncomputable def c1338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2b1a8e358d6201c40018000), (unpackWindows 7 3 5 0xf9cc0f9ccf3001f399cf338000), c1338t⟩
theorem c1338tll_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338tll.values = true := by
  decide +kernel
theorem c1338tlr_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338tlr.values = true := by
  decide +kernel
theorem c1338tl_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 74128048) c1338tll c1338tlr (by decide +kernel) c1338tll_closed c1338tlr_closed
theorem c1338trl_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338trl.values = true := by
  decide +kernel
theorem c1338trr_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338trr.values = true := by
  decide +kernel
theorem c1338tr_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1625512110) c1338trl c1338trr (by decide +kernel) c1338trl_closed c1338trr_closed
theorem c1338t_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2145812943828) c1338tl c1338tr (by decide +kernel) c1338tl_closed c1338tr_closed
noncomputable def c1338 : VerifiedNonhalting4 := ⟨c1338M,
  GhostNGram.check_neverHalts c1338M c1338S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1338t_closed)⟩
noncomputable def c1339M : Machine 4 := unpackMachine4 7731357437
noncomputable def c1339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf30f8f3e33f40fc03c4ffd30f3cf0ffc033000c3c30fcc0f3c
noncomputable def c1339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1339t⟩
theorem c1339t_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339t.values = true := by
  decide +kernel
noncomputable def c1339 : VerifiedNonhalting4 := ⟨c1339M,
  GhostNGram.check_neverHalts c1339M c1339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1339t_closed)⟩
noncomputable def c1340M : Machine 4 := unpackMachine4 9011517437
noncomputable def c1340tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f313fcc7c0fc03cc43f31cc0f000fc000c0f0300c0f0c0fc
noncomputable def c1340tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0f3c303e00f3cc3cf0cf08f3c2003c430fdcc3f7f3c2
noncomputable def c1340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261937) c1340tl c1340tr
noncomputable def c1340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1340t⟩
theorem c1340tl_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tl.values = true := by
  decide +kernel
theorem c1340tr_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tr.values = true := by
  decide +kernel
theorem c1340t_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261937) c1340tl c1340tr (by decide +kernel) c1340tl_closed c1340tr_closed
noncomputable def c1340 : VerifiedNonhalting4 := ⟨c1340M,
  GhostNGram.check_neverHalts c1340M c1340S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1340t_closed)⟩
noncomputable def c1341M : Machine 4 := unpackMachine4 9012797437
noncomputable def c1341tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33103c4f3c03f0031f3c3ff000c3c30fcc0c3c
noncomputable def c1341tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf3e003c30f3308fc23ff4c023c08c3e
noncomputable def c1341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1341tl c1341tr
noncomputable def c1341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1341t⟩
theorem c1341tl_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341tl.values = true := by
  decide +kernel
theorem c1341tr_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341tr.values = true := by
  decide +kernel
theorem c1341t_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1341tl c1341tr (by decide +kernel) c1341tl_closed c1341tr_closed
noncomputable def c1341 : VerifiedNonhalting4 := ⟨c1341M,
  GhostNGram.check_neverHalts c1341M c1341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1341t_closed)⟩
noncomputable def c1342M : Machine 4 := unpackMachine4 9013597437
noncomputable def c1342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f4f3d03f033103c7ff030f3f3000c3c30f3c0f3c
noncomputable def c1342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfff3ff0f033fccf30f8f3e3ff4cf23fcbc0f
noncomputable def c1342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1342tl c1342tr
noncomputable def c1342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1342t⟩
theorem c1342tl_closed : every (GhostNGram.checkLocal c1342M c1342S 1) c1342tl.values = true := by
  decide +kernel
theorem c1342tr_closed : every (GhostNGram.checkLocal c1342M c1342S 1) c1342tr.values = true := by
  decide +kernel
theorem c1342t_closed : every (GhostNGram.checkLocal c1342M c1342S 1) c1342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1342tl c1342tr (by decide +kernel) c1342tl_closed c1342tr_closed
noncomputable def c1342 : VerifiedNonhalting4 := ⟨c1342M,
  GhostNGram.check_neverHalts c1342M c1342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1342t_closed)⟩
noncomputable def c1343M : Machine 4 := unpackMachine4 9014397437
noncomputable def c1343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e0f3ccfd33c8ff203f033100c3c3030f00f1
noncomputable def c1343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1343t⟩
theorem c1343t_closed : every (GhostNGram.checkLocal c1343M c1343S 1) c1343t.values = true := by
  decide +kernel
noncomputable def c1343 : VerifiedNonhalting4 := ⟨c1343M,
  GhostNGram.check_neverHalts c1343M c1343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1343t_closed)⟩
noncomputable def c1344M : Machine 4 := unpackMachine4 10291517437
noncomputable def c1344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff3cfc0ff00fc3cf3f3c33f0c3c0fc3ff003c0030f0c3f30f3c3c3c
noncomputable def c1344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3ccfe3cfbf3e3ff8c3efff4302f3f40f10fc4cfd3ff433e
noncomputable def c1344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1344tl c1344tr
noncomputable def c1344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1344t⟩
theorem c1344tl_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344tl.values = true := by
  decide +kernel
theorem c1344tr_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344tr.values = true := by
  decide +kernel
theorem c1344t_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1344tl c1344tr (by decide +kernel) c1344tl_closed c1344tr_closed
noncomputable def c1344 : VerifiedNonhalting4 := ⟨c1344M,
  GhostNGram.check_neverHalts c1344M c1344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1344t_closed)⟩
noncomputable def c1345M : Machine 4 := unpackMachine4 10291677437
noncomputable def c1345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff03fc3ff0cfcfcf00fcf3f3c3cffc0c3c03c0030f0c3f30f3c0f3c
noncomputable def c1345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf33f8f3efcf8ffe30fbffd0c0bcfd0fc4cfd3ff433e
noncomputable def c1345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1345tl c1345tr
noncomputable def c1345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1345t⟩
theorem c1345tl_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345tl.values = true := by
  decide +kernel
theorem c1345tr_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345tr.values = true := by
  decide +kernel
theorem c1345t_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1345tl c1345tr (by decide +kernel) c1345tl_closed c1345tr_closed
noncomputable def c1345 : VerifiedNonhalting4 := ⟨c1345M,
  GhostNGram.check_neverHalts c1345M c1345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1345t_closed)⟩
noncomputable def c1346M : Machine 4 := unpackMachine4 10291837437
noncomputable def c1346tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c0fc3ff030f00f000c3c30fcc3cf0
noncomputable def c1346tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13ff3ffc03c7cfcfcf00fc33f03fc
noncomputable def c1346tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1346tll c1346tlr
noncomputable def c1346trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33e0f0803e30f8302f3f4ffdfff40c2
noncomputable def c1346trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3c3fefcf80fe33f8ffe
noncomputable def c1346tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1346trl c1346trr
noncomputable def c1346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1346tl c1346tr
noncomputable def c1346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1346t⟩
theorem c1346tll_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346tll.values = true := by
  decide +kernel
theorem c1346tlr_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346tlr.values = true := by
  decide +kernel
theorem c1346tl_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1346tll c1346tlr (by decide +kernel) c1346tll_closed c1346tlr_closed
theorem c1346trl_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346trl.values = true := by
  decide +kernel
theorem c1346trr_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346trr.values = true := by
  decide +kernel
theorem c1346tr_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1346trl c1346trr (by decide +kernel) c1346trl_closed c1346trr_closed
theorem c1346t_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1346tl c1346tr (by decide +kernel) c1346tl_closed c1346tr_closed
noncomputable def c1346 : VerifiedNonhalting4 := ⟨c1346M,
  GhostNGram.check_neverHalts c1346M c1346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1346t_closed)⟩
noncomputable def c1347M : Machine 4 := unpackMachine4 10292317437
noncomputable def c1347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf30f8f3e3ff40f133f43023cf3ff030f3f3000c3c30f3c00fc
noncomputable def c1347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1347t⟩
theorem c1347t_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347t.values = true := by
  decide +kernel
noncomputable def c1347 : VerifiedNonhalting4 := ⟨c1347M,
  GhostNGram.check_neverHalts c1347M c1347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1347t_closed)⟩
noncomputable def c1348M : Machine 4 := unpackMachine4 10292637437
noncomputable def c1348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cc3e3cf800233f4ffd0c080fc30f0f3cf3c0030f0c3f30ffc00f1
noncomputable def c1348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1348t⟩
theorem c1348t_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348t.values = true := by
  decide +kernel
noncomputable def c1348 : VerifiedNonhalting4 := ⟨c1348M,
  GhostNGram.check_neverHalts c1348M c1348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1348t_closed)⟩
noncomputable def c1349M : Machine 4 := unpackMachine4 10293277437
noncomputable def c1349tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cffc0c3cf0f00f000c3c30fcc3cf0
noncomputable def c1349tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c7ffc03c43fc03f0cfcf3f0ffc
noncomputable def c1349tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1349tll c1349tlr
noncomputable def c1349trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33e0cc8c3ef0f8ffd3fc4cfdf3f7ffd
noncomputable def c1349trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cffefcf8cfef3fbffe
noncomputable def c1349tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1349trl c1349trr
noncomputable def c1349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1349tl c1349tr
noncomputable def c1349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1349t⟩
theorem c1349tll_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349tll.values = true := by
  decide +kernel
theorem c1349tlr_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349tlr.values = true := by
  decide +kernel
theorem c1349tl_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1349tll c1349tlr (by decide +kernel) c1349tll_closed c1349tlr_closed
theorem c1349trl_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349trl.values = true := by
  decide +kernel
theorem c1349trr_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349trr.values = true := by
  decide +kernel
theorem c1349tr_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1349trl c1349trr (by decide +kernel) c1349trl_closed c1349trr_closed
theorem c1349t_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1349tl c1349tr (by decide +kernel) c1349tl_closed c1349tr_closed
noncomputable def c1349 : VerifiedNonhalting4 := ⟨c1349M,
  GhostNGram.check_neverHalts c1349M c1349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1349t_closed)⟩
noncomputable def c1350M : Machine 4 := unpackMachine4 10293437437
noncomputable def c1350tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cffc0c3cf0f00f000c3c30fcc3cf0
noncomputable def c1350tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc7ffc03c43fc03f0cfcf3f0ffc
noncomputable def c1350tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1350tll c1350tlr
noncomputable def c1350trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33e3fc8c3ef0f8332f3f4ffdfff4cf2
noncomputable def c1350trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cffefcf8cfef3fbffe
noncomputable def c1350tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1350trl c1350trr
noncomputable def c1350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1350tl c1350tr
noncomputable def c1350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1350t⟩
theorem c1350tll_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350tll.values = true := by
  decide +kernel
theorem c1350tlr_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350tlr.values = true := by
  decide +kernel
theorem c1350tl_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1350tll c1350tlr (by decide +kernel) c1350tll_closed c1350tlr_closed
theorem c1350trl_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350trl.values = true := by
  decide +kernel
theorem c1350trr_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350trr.values = true := by
  decide +kernel
theorem c1350tr_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1350trl c1350trr (by decide +kernel) c1350trl_closed c1350trr_closed
theorem c1350t_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1350tl c1350tr (by decide +kernel) c1350tl_closed c1350tr_closed
noncomputable def c1350 : VerifiedNonhalting4 := ⟨c1350M,
  GhostNGram.check_neverHalts c1350M c1350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1350t_closed)⟩
noncomputable def c1351M : Machine 4 := unpackMachine4 10293917437
noncomputable def c1351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff03fc3ff0cfcfcf00fcf3f3c3cffc0c3c03c0030f0c3f30f3c0f3c
noncomputable def c1351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf33f8f3efcf8ffe30fbffd0ccbcfd0fc4cfd3ff433e
noncomputable def c1351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1351tl c1351tr
noncomputable def c1351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1351t⟩
theorem c1351tl_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351tl.values = true := by
  decide +kernel
theorem c1351tr_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351tr.values = true := by
  decide +kernel
theorem c1351t_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1351tl c1351tr (by decide +kernel) c1351tl_closed c1351tr_closed
noncomputable def c1351 : VerifiedNonhalting4 := ⟨c1351M,
  GhostNGram.check_neverHalts c1351M c1351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1351t_closed)⟩
noncomputable def c1352M : Machine 4 := unpackMachine4 10294077437
noncomputable def c1352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf30f8f3e3ff40f133f43323cf3ff030f3f3000c3c30f3c00fc
noncomputable def c1352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1352t⟩
theorem c1352t_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352t.values = true := by
  decide +kernel
noncomputable def c1352 : VerifiedNonhalting4 := ⟨c1352M,
  GhostNGram.check_neverHalts c1352M c1352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1352t_closed)⟩
noncomputable def c1353M : Machine 4 := unpackMachine4 10294237437
noncomputable def c1353tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1353tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc3e3cf80f233f4ffd0cc83f2
noncomputable def c1353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1353tl c1353tr
noncomputable def c1353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1353t⟩
theorem c1353tl_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353tl.values = true := by
  decide +kernel
theorem c1353tr_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353tr.values = true := by
  decide +kernel
theorem c1353t_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1353tl c1353tr (by decide +kernel) c1353tl_closed c1353tr_closed
noncomputable def c1353 : VerifiedNonhalting4 := ⟨c1353M,
  GhostNGram.check_neverHalts c1353M c1353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1353t_closed)⟩
noncomputable def c1354M : Machine 4 := unpackMachine4 14131357437
noncomputable def c1354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff30f8cfdf3f43fff3f00fc33f0c3c00c3c30f0f00f1
noncomputable def c1354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1354t⟩
theorem c1354t_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354t.values = true := by
  decide +kernel
noncomputable def c1354 : VerifiedNonhalting4 := ⟨c1354M,
  GhostNGram.check_neverHalts c1354M c1354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1354t_closed)⟩
noncomputable def c1355M : Machine 4 := unpackMachine4 15411357437
noncomputable def c1355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccfd30f80fc00c3c3030f00f1
noncomputable def c1355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1355t⟩
theorem c1355t_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355t.values = true := by
  decide +kernel
noncomputable def c1355 : VerifiedNonhalting4 := ⟨c1355M,
  GhostNGram.check_neverHalts c1355M c1355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1355t_closed)⟩
noncomputable def c1356M : Machine 4 := unpackMachine4 16691357437
noncomputable def c1356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3c3c00c3c3030f00fc
noncomputable def c1356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3f83ff3ffcc3e03c4cfdf3f4cfe
noncomputable def c1356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1356tl c1356tr
noncomputable def c1356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1356t⟩
theorem c1356tl_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356tl.values = true := by
  decide +kernel
theorem c1356tr_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356tr.values = true := by
  decide +kernel
theorem c1356t_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1356tl c1356tr (by decide +kernel) c1356tl_closed c1356tr_closed
noncomputable def c1356 : VerifiedNonhalting4 := ⟨c1356M,
  GhostNGram.check_neverHalts c1356M c1356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1356t_closed)⟩
noncomputable def c1357M : Machine 4 := unpackMachine4 18419357437
noncomputable def c1357tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd30f7c3d33f40fc00c3c3030f00f1
noncomputable def c1357tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff00cc3ff0fccff
noncomputable def c1357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1357tl c1357tr
noncomputable def c1357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1357t⟩
theorem c1357tl_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tl.values = true := by
  decide +kernel
theorem c1357tr_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tr.values = true := by
  decide +kernel
theorem c1357t_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1357tl c1357tr (by decide +kernel) c1357tl_closed c1357tr_closed
noncomputable def c1357 : VerifiedNonhalting4 := ⟨c1357M,
  GhostNGram.check_neverHalts c1357M c1357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1357t_closed)⟩
noncomputable def c1358M : Machine 4 := unpackMachine4 18483357437
noncomputable def c1358tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd33f3cfc03c7c3c00c3c3030f00fc
noncomputable def c1358tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f30fbc3ef00ccff
noncomputable def c1358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1358tl c1358tr
noncomputable def c1358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1358t⟩
theorem c1358tl_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358tl.values = true := by
  decide +kernel
theorem c1358tr_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358tr.values = true := by
  decide +kernel
theorem c1358t_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1358tl c1358tr (by decide +kernel) c1358tl_closed c1358tr_closed
noncomputable def c1358 : VerifiedNonhalting4 := ⟨c1358M,
  GhostNGram.check_neverHalts c1358M c1358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1358t_closed)⟩
noncomputable def c1359M : Machine 4 := unpackMachine4 19123357437
noncomputable def c1359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c7cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c1359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff3fbc33f3f4c3e33fbc3f
noncomputable def c1359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1359tl c1359tr
noncomputable def c1359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1359t⟩
theorem c1359tl_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359tl.values = true := by
  decide +kernel
theorem c1359tr_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359tr.values = true := by
  decide +kernel
theorem c1359t_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1359tl c1359tr (by decide +kernel) c1359tl_closed c1359tr_closed
noncomputable def c1359 : VerifiedNonhalting4 := ⟨c1359M,
  GhostNGram.check_neverHalts c1359M c1359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1359t_closed)⟩
noncomputable def c1360M : Machine 4 := unpackMachine4 20531357437
noncomputable def c1360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc30f3c3c00c3c300fc00fc
noncomputable def c1360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffcffe0ffcffff3f4c3e03c43f133f4cfe
noncomputable def c1360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1360tl c1360tr
noncomputable def c1360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1360t⟩
theorem c1360tl_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360tl.values = true := by
  decide +kernel
theorem c1360tr_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360tr.values = true := by
  decide +kernel
theorem c1360t_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1360tl c1360tr (by decide +kernel) c1360tl_closed c1360tr_closed
noncomputable def c1360 : VerifiedNonhalting4 := ⟨c1360M,
  GhostNGram.check_neverHalts c1360M c1360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1360t_closed)⟩
noncomputable def c1361M : Machine 4 := unpackMachine4 21811357437
noncomputable def c1361tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3e6000e2b271a80038ac000035dde500003577794001e0002691f38800038c8d620000e32b13800018000000000602713800018003e600006000000009794
noncomputable def c1361tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2358adabab4001e01ae771f38806bab48d6201aead1f38adabab403e6d5b62b271ab56d8ac03e635b62b271a8d6d8acac6a35b62b2b1ab56d8ac
noncomputable def c1361tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2962051053740) c1361tll c1361tlr
noncomputable def c1361trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x23588d6d5d57ce2d5b57540078d6d5cd001ed5b5735f388d6d5d57ce2000d676358800359d0000000ca040000d6d2810000d5b4a0400780035cd
noncomputable def c1361trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x271aadab6c7ac6ab6adb1e71a806b6c7ac6a01adb1c0f9adab6c7000001adafc0002dab6bf000a0001238002806bbb6000ab6aeed80f9806b6c7
noncomputable def c1361tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2428994246101) c1361trl c1361trr
noncomputable def c1361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2061154780) c1361tl c1361tr
noncomputable def c1361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1ab68d6d5b5601ac0018000), (unpackWindows 7 3 5 0x158d671a81f38d62f9c40078000), c1361t⟩
theorem c1361tll_closed : every (GhostNGram.checkLocal c1361M c1361S 2) c1361tll.values = true := by
  decide +kernel
theorem c1361tlr_closed : every (GhostNGram.checkLocal c1361M c1361S 2) c1361tlr.values = true := by
  decide +kernel
theorem c1361tl_closed : every (GhostNGram.checkLocal c1361M c1361S 2) c1361tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2962051053740) c1361tll c1361tlr (by decide +kernel) c1361tll_closed c1361tlr_closed
theorem c1361trl_closed : every (GhostNGram.checkLocal c1361M c1361S 2) c1361trl.values = true := by
  decide +kernel
theorem c1361trr_closed : every (GhostNGram.checkLocal c1361M c1361S 2) c1361trr.values = true := by
  decide +kernel
theorem c1361tr_closed : every (GhostNGram.checkLocal c1361M c1361S 2) c1361tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2428994246101) c1361trl c1361trr (by decide +kernel) c1361trl_closed c1361trr_closed
theorem c1361t_closed : every (GhostNGram.checkLocal c1361M c1361S 2) c1361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2061154780) c1361tl c1361tr (by decide +kernel) c1361tl_closed c1361tr_closed
noncomputable def c1361 : VerifiedNonhalting4 := ⟨c1361M,
  GhostNGram.check_neverHalts c1361M c1361S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1361t_closed)⟩
noncomputable def c1362M : Machine 4 := unpackMachine4 23091517437
noncomputable def c1362tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff00f1f3f03fc3ff3c3c03f03f000c3c3030f0cfc
noncomputable def c1362tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcffefff83ff30f8cfe33f7cfd0f083fe
noncomputable def c1362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1362tl c1362tr
noncomputable def c1362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1362t⟩
theorem c1362tl_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362tl.values = true := by
  decide +kernel
theorem c1362tr_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362tr.values = true := by
  decide +kernel
theorem c1362t_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1362tl c1362tr (by decide +kernel) c1362tl_closed c1362tr_closed
noncomputable def c1362 : VerifiedNonhalting4 := ⟨c1362M,
  GhostNGram.check_neverHalts c1362M c1362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1362t_closed)⟩
noncomputable def c1363M : Machine 4 := unpackMachine4 23091837437
noncomputable def c1363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff00f1f3f03fc3ff3c3c03f03f000c3c3030f0cfc
noncomputable def c1363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff3ffbffe0ffc0fe33f83c233f7cfd30f83fe
noncomputable def c1363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1363tl c1363tr
noncomputable def c1363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1363t⟩
theorem c1363tl_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363tl.values = true := by
  decide +kernel
theorem c1363tr_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363tr.values = true := by
  decide +kernel
theorem c1363t_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1363tl c1363tr (by decide +kernel) c1363tl_closed c1363tr_closed
noncomputable def c1363 : VerifiedNonhalting4 := ⟨c1363M,
  GhostNGram.check_neverHalts c1363M c1363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1363t_closed)⟩
noncomputable def c1364M : Machine 4 := unpackMachine4 23091997437
noncomputable def c1364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3c230f80ff03f00f100c3c3030f0cfd
noncomputable def c1364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1364t⟩
theorem c1364t_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364t.values = true := by
  decide +kernel
noncomputable def c1364 : VerifiedNonhalting4 := ⟨c1364M,
  GhostNGram.check_neverHalts c1364M c1364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1364t_closed)⟩
noncomputable def c1365M : Machine 4 := unpackMachine4 23092317437
noncomputable def c1365t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcc3e3cf8ffd03c4cfd0f08f3cffc0c3cfcc0030f0c0330f3c00fc
noncomputable def c1365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1365t⟩
theorem c1365t_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365t.values = true := by
  decide +kernel
noncomputable def c1365 : VerifiedNonhalting4 := ⟨c1365M,
  GhostNGram.check_neverHalts c1365M c1365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1365t_closed)⟩
noncomputable def c1366M : Machine 4 := unpackMachine4 23092637437
noncomputable def c1366tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3e3cf830233f4ffd00083c2
noncomputable def c1366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1366tl c1366tr
noncomputable def c1366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1366t⟩
theorem c1366tl_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366tl.values = true := by
  decide +kernel
theorem c1366tr_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366tr.values = true := by
  decide +kernel
theorem c1366t_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1366tl c1366tr (by decide +kernel) c1366tl_closed c1366tr_closed
noncomputable def c1366 : VerifiedNonhalting4 := ⟨c1366M,
  GhostNGram.check_neverHalts c1366M c1366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1366t_closed)⟩
noncomputable def c1367M : Machine 4 := unpackMachine4 23093117437
noncomputable def c1367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff00f1f3f03fc3ff3c3c03f03f000c3c3030f0cfc
noncomputable def c1367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcffefff83ff30f8cfe33f7cfd0fc83fe
noncomputable def c1367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1367tl c1367tr
noncomputable def c1367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1367t⟩
theorem c1367tl_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367tl.values = true := by
  decide +kernel
theorem c1367tr_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367tr.values = true := by
  decide +kernel
theorem c1367t_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1367tl c1367tr (by decide +kernel) c1367tl_closed c1367tr_closed
noncomputable def c1367 : VerifiedNonhalting4 := ⟨c1367M,
  GhostNGram.check_neverHalts c1367M c1367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1367t_closed)⟩
noncomputable def c1368M : Machine 4 := unpackMachine4 23093277437
noncomputable def c1368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcffd0fc8c3e03f00f100c3c3030f0cfd
noncomputable def c1368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1368t⟩
theorem c1368t_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368t.values = true := by
  decide +kernel
noncomputable def c1368 : VerifiedNonhalting4 := ⟨c1368M,
  GhostNGram.check_neverHalts c1368M c1368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1368t_closed)⟩
noncomputable def c1369M : Machine 4 := unpackMachine4 23093437437
noncomputable def c1369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff00f1f3f03fc3ff3c3c03f03f000c3c3030f0cfc
noncomputable def c1369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcffefff83ff30f8cfe33f7cfd0fc83fe
noncomputable def c1369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1369tl c1369tr
noncomputable def c1369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1369t⟩
theorem c1369tl_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tl.values = true := by
  decide +kernel
theorem c1369tr_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tr.values = true := by
  decide +kernel
theorem c1369t_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1369tl c1369tr (by decide +kernel) c1369tl_closed c1369tr_closed
noncomputable def c1369 : VerifiedNonhalting4 := ⟨c1369M,
  GhostNGram.check_neverHalts c1369M c1369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1369t_closed)⟩
noncomputable def c1370M : Machine 4 := unpackMachine4 23093597437
noncomputable def c1370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff00f1f3f03fc3ff3c3c03f03f000c3c3030f0cfc
noncomputable def c1370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffff8cff0ffccfe0ff83f233f7cfd30f8ffe
noncomputable def c1370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1370tl c1370tr
noncomputable def c1370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1370t⟩
theorem c1370tl_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370tl.values = true := by
  decide +kernel
theorem c1370tr_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370tr.values = true := by
  decide +kernel
theorem c1370t_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1370tl c1370tr (by decide +kernel) c1370tl_closed c1370tr_closed
noncomputable def c1370 : VerifiedNonhalting4 := ⟨c1370M,
  GhostNGram.check_neverHalts c1370M c1370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1370t_closed)⟩
noncomputable def c1371M : Machine 4 := unpackMachine4 23093917437
noncomputable def c1371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff00f1f3f03fc3ff3c3c03f03f000c3c3030f0cfc
noncomputable def c1371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcffefff83ff30f8cfe33f7cfd0fc83fe
noncomputable def c1371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1371tl c1371tr
noncomputable def c1371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1371t⟩
theorem c1371tl_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371tl.values = true := by
  decide +kernel
theorem c1371tr_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371tr.values = true := by
  decide +kernel
theorem c1371t_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1371tl c1371tr (by decide +kernel) c1371tl_closed c1371tr_closed
noncomputable def c1371 : VerifiedNonhalting4 := ⟨c1371M,
  GhostNGram.check_neverHalts c1371M c1371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1371t_closed)⟩
noncomputable def c1372M : Machine 4 := unpackMachine4 23094077437
noncomputable def c1372tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff00f1f3f03fc3ff3c3c03f03f000c3c3030f0cfc
noncomputable def c1372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcffefff83ff30f8cfe33f7cfd0fc83fe
noncomputable def c1372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1372tl c1372tr
noncomputable def c1372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1372t⟩
theorem c1372tl_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372tl.values = true := by
  decide +kernel
theorem c1372tr_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372tr.values = true := by
  decide +kernel
theorem c1372t_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1372tl c1372tr (by decide +kernel) c1372tl_closed c1372tr_closed
noncomputable def c1372 : VerifiedNonhalting4 := ⟨c1372M,
  GhostNGram.check_neverHalts c1372M c1372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1372t_closed)⟩
noncomputable def c1373M : Machine 4 := unpackMachine4 23094237437
noncomputable def c1373t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33f43f230f80fc00c3c3030f00f1
noncomputable def c1373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1373t⟩
theorem c1373t_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373t.values = true := by
  decide +kernel
noncomputable def c1373 : VerifiedNonhalting4 := ⟨c1373M,
  GhostNGram.check_neverHalts c1373M c1373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1373t_closed)⟩
noncomputable def c1374M : Machine 4 := unpackMachine4 1075861457
noncomputable def c1374t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccc0230f83cd30340cdcf370f1c0c40f1c3f003033c00fc00c400d
noncomputable def c1374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1374t⟩
theorem c1374t_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374t.values = true := by
  decide +kernel
noncomputable def c1374 : VerifiedNonhalting4 := ⟨c1374M,
  GhostNGram.check_neverHalts c1374M c1374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1374t_closed)⟩
noncomputable def c1375M : Machine 4 := unpackMachine4 565461457
noncomputable def c1375t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cc0d30c8c3ec0c40f100c00fcc3f30f1
noncomputable def c1375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1375t⟩
theorem c1375t_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375t.values = true := by
  decide +kernel
noncomputable def c1375 : VerifiedNonhalting4 := ⟨c1375M,
  GhostNGram.check_neverHalts c1375M c1375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1375t_closed)⟩
noncomputable def c1376M : Machine 4 := unpackMachine4 1205461457
noncomputable def c1376t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccc3e33f8ccdc034c0d30c80f100c70310ff003003f30fccff30f1
noncomputable def c1376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1376t⟩
theorem c1376t_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376t.values = true := by
  decide +kernel
noncomputable def c1376 : VerifiedNonhalting4 := ⟨c1376M,
  GhostNGram.check_neverHalts c1376M c1376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1376t_closed)⟩
noncomputable def c1377M : Machine 4 := unpackMachine4 435869457
noncomputable def c1377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3ef0fbc0df3c4c0dc00b0f1f3f00f1c3f0030c0c00fc33f0cf1
noncomputable def c1377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1377t⟩
theorem c1377t_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377t.values = true := by
  decide +kernel
noncomputable def c1377 : VerifiedNonhalting4 := ⟨c1377M,
  GhostNGram.check_neverHalts c1377M c1377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1377t_closed)⟩
noncomputable def c1378M : Machine 4 := unpackMachine4 755869457
noncomputable def c1378tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff003f03f0cfc0ff0c3c0cf000c0c3003c3cf0
noncomputable def c1378tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1fff00f10ff33fc3ff30f1
noncomputable def c1378tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1378tll c1378tlr
noncomputable def c1378trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf8fcdff37002f3343cd03370cd33373cd
noncomputable def c1378trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3fe3ffbffe33fbcfe30f80fec3f83fe
noncomputable def c1378tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1378trl c1378trr
noncomputable def c1378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1378tl c1378tr
noncomputable def c1378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1378t⟩
theorem c1378tll_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378tll.values = true := by
  decide +kernel
theorem c1378tlr_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378tlr.values = true := by
  decide +kernel
theorem c1378tl_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1378tll c1378tlr (by decide +kernel) c1378tll_closed c1378tlr_closed
theorem c1378trl_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378trl.values = true := by
  decide +kernel
theorem c1378trr_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378trr.values = true := by
  decide +kernel
theorem c1378tr_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1378trl c1378trr (by decide +kernel) c1378trl_closed c1378trr_closed
theorem c1378t_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1378tl c1378tr (by decide +kernel) c1378tl_closed c1378tr_closed
noncomputable def c1378 : VerifiedNonhalting4 := ⟨c1378M,
  GhostNGram.check_neverHalts c1378M c1378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1378t_closed)⟩
noncomputable def c1379M : Machine 4 := unpackMachine4 1075869457
noncomputable def c1379tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f33f03fc3ff033c3cf000c00f0c3c03f0
noncomputable def c1379tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc7ffc0ff33fc3ff00f1
noncomputable def c1379tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1379tll c1379tlr
noncomputable def c1379trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303e3f37fcdc0083cd3034ccdf3373cd
noncomputable def c1379trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cff8ffefffbcfe03fb0fe33f83fe
noncomputable def c1379tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1379trl c1379trr
noncomputable def c1379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1379tl c1379tr
noncomputable def c1379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1379t⟩
theorem c1379tll_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tll.values = true := by
  decide +kernel
theorem c1379tlr_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tlr.values = true := by
  decide +kernel
theorem c1379tl_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1379tll c1379tlr (by decide +kernel) c1379tll_closed c1379tlr_closed
theorem c1379trl_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379trl.values = true := by
  decide +kernel
theorem c1379trr_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379trr.values = true := by
  decide +kernel
theorem c1379tr_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1379trl c1379trr (by decide +kernel) c1379trl_closed c1379trr_closed
theorem c1379t_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1379tl c1379tr (by decide +kernel) c1379tl_closed c1379tr_closed
noncomputable def c1379 : VerifiedNonhalting4 := ⟨c1379M,
  GhostNGram.check_neverHalts c1379M c1379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1379t_closed)⟩
noncomputable def c1380M : Machine 4 := unpackMachine4 564669457
noncomputable def c1380tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33343cd03c43f13034ff003f0cf000c00f00fc03fc
noncomputable def c1380tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe300ccfe0ffb3fe30f80fec00803ec0fb0fe
noncomputable def c1380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1380tl c1380tr
noncomputable def c1380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1380t⟩
theorem c1380tl_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380tl.values = true := by
  decide +kernel
theorem c1380tr_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380tr.values = true := by
  decide +kernel
theorem c1380t_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1380tl c1380tr (by decide +kernel) c1380tl_closed c1380tr_closed
noncomputable def c1380 : VerifiedNonhalting4 := ⟨c1380M,
  GhostNGram.check_neverHalts c1380M c1380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1380t_closed)⟩
noncomputable def c1381M : Machine 4 := unpackMachine4 1204669457
noncomputable def c1381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccd0f340f10fc4c0d3fc00fc00c0cf00fc03fc
noncomputable def c1381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc3fecff8ffe03fb0fec00b03e30f8cfe
noncomputable def c1381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1381tl c1381tr
noncomputable def c1381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1381t⟩
theorem c1381tl_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381tl.values = true := by
  decide +kernel
theorem c1381tr_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381tr.values = true := by
  decide +kernel
theorem c1381t_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1381tl c1381tr (by decide +kernel) c1381tl_closed c1381tr_closed
noncomputable def c1381 : VerifiedNonhalting4 := ⟨c1381M,
  GhostNGram.check_neverHalts c1381M c1381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1381t_closed)⟩
noncomputable def c1382M : Machine 4 := unpackMachine4 565469457
noncomputable def c1382tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f33f03fc3ff033c3cf000c00f0c3c03f0
noncomputable def c1382tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc7ffc0ff33fc3ff00f1
noncomputable def c1382tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1382tll c1382tlr
noncomputable def c1382trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fbfcdc0c803e0f373cd3034ccdf334fcd
noncomputable def c1382trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03cff8ffefffbcfe03fb0fe33f83fe
noncomputable def c1382tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1382trl c1382trr
noncomputable def c1382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1382tl c1382tr
noncomputable def c1382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1382t⟩
theorem c1382tll_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382tll.values = true := by
  decide +kernel
theorem c1382tlr_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382tlr.values = true := by
  decide +kernel
theorem c1382tl_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1382tll c1382tlr (by decide +kernel) c1382tll_closed c1382tlr_closed
theorem c1382trl_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382trl.values = true := by
  decide +kernel
theorem c1382trr_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382trr.values = true := by
  decide +kernel
theorem c1382tr_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1382trl c1382trr (by decide +kernel) c1382trl_closed c1382trr_closed
theorem c1382t_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1382tl c1382tr (by decide +kernel) c1382tl_closed c1382tr_closed
noncomputable def c1382 : VerifiedNonhalting4 := ⟨c1382M,
  GhostNGram.check_neverHalts c1382M c1382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1382t_closed)⟩
noncomputable def c1383M : Machine 4 := unpackMachine4 757469457
noncomputable def c1383tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfccfc0ff0ffc3cf000c3c3033c03f0
noncomputable def c1383tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc7ffc0ff33fc3ff00f1
noncomputable def c1383tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1383tll c1383tlr
noncomputable def c1383trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303e3f37fcdc0c83cd3034ccdf3373cd
noncomputable def c1383trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33cff8ffefffbcfe03fb0fe33f83fe
noncomputable def c1383tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1383trl c1383trr
noncomputable def c1383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1383tl c1383tr
noncomputable def c1383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1383t⟩
theorem c1383tll_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383tll.values = true := by
  decide +kernel
theorem c1383tlr_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383tlr.values = true := by
  decide +kernel
theorem c1383tl_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1383tll c1383tlr (by decide +kernel) c1383tll_closed c1383tlr_closed
theorem c1383trl_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383trl.values = true := by
  decide +kernel
theorem c1383trr_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383trr.values = true := by
  decide +kernel
theorem c1383tr_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1383trl c1383trr (by decide +kernel) c1383trl_closed c1383trr_closed
theorem c1383t_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1383tl c1383tr (by decide +kernel) c1383tl_closed c1383tr_closed
noncomputable def c1383 : VerifiedNonhalting4 := ⟨c1383M,
  GhostNGram.check_neverHalts c1383M c1383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1383t_closed)⟩
noncomputable def c1384M : Machine 4 := unpackMachine4 1141469457
noncomputable def c1384tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f33f03fc3ff033c3cf000c00f0c3c03f0
noncomputable def c1384tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1fff00f10ff33fc3ff30f1
noncomputable def c1384tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1384tll c1384tlr
noncomputable def c1384trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf8fcdff37032f3343cd03370cd33373cd
noncomputable def c1384trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cf3fe3ffbffe33fbcfe30f80fec3f83fe
noncomputable def c1384tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1384trl c1384trr
noncomputable def c1384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1384tl c1384tr
noncomputable def c1384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1384t⟩
theorem c1384tll_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384tll.values = true := by
  decide +kernel
theorem c1384tlr_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384tlr.values = true := by
  decide +kernel
theorem c1384tl_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1384tll c1384tlr (by decide +kernel) c1384tll_closed c1384tlr_closed
theorem c1384trl_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384trl.values = true := by
  decide +kernel
theorem c1384trr_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384trr.values = true := by
  decide +kernel
theorem c1384tr_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1384trl c1384trr (by decide +kernel) c1384trl_closed c1384trr_closed
theorem c1384t_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1384tl c1384tr (by decide +kernel) c1384tl_closed c1384tr_closed
noncomputable def c1384 : VerifiedNonhalting4 := ⟨c1384M,
  GhostNGram.check_neverHalts c1384M c1384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1384t_closed)⟩
noncomputable def c1385M : Machine 4 := unpackMachine4 1205469457
noncomputable def c1385tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fc3fc3ff003f03f000c0cf0f3c33f0
noncomputable def c1385tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f1cff0ffcfff30f1
noncomputable def c1385tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1385tll c1385tlr
noncomputable def c1385trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3eff37032c0fb3cd3337ccd0f34fcd
noncomputable def c1385trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccffefff83fec3f8cfef3fb3fe
noncomputable def c1385tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1385trl c1385trr
noncomputable def c1385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1385tl c1385tr
noncomputable def c1385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1385t⟩
theorem c1385tll_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385tll.values = true := by
  decide +kernel
theorem c1385tlr_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385tlr.values = true := by
  decide +kernel
theorem c1385tl_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1385tll c1385tlr (by decide +kernel) c1385tll_closed c1385tlr_closed
theorem c1385trl_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385trl.values = true := by
  decide +kernel
theorem c1385trr_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385trr.values = true := by
  decide +kernel
theorem c1385tr_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1385trl c1385trr (by decide +kernel) c1385trl_closed c1385trr_closed
theorem c1385t_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1385tl c1385tr (by decide +kernel) c1385tl_closed c1385tr_closed
noncomputable def c1385 : VerifiedNonhalting4 := ⟨c1385M,
  GhostNGram.check_neverHalts c1385M c1385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1385t_closed)⟩
noncomputable def c1386M : Machine 4 := unpackMachine4 438269457
noncomputable def c1386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4cfcf3f3f3c00c033c3cf00fc
noncomputable def c1386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc3e330f032f3c4c0df034c3e
noncomputable def c1386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1386tl c1386tr
noncomputable def c1386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1386t⟩
theorem c1386tl_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386tl.values = true := by
  decide +kernel
theorem c1386tr_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386tr.values = true := by
  decide +kernel
theorem c1386t_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1386tl c1386tr (by decide +kernel) c1386tl_closed c1386tr_closed
noncomputable def c1386 : VerifiedNonhalting4 := ⟨c1386M,
  GhostNGram.check_neverHalts c1386M c1386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1386t_closed)⟩
noncomputable def c1387M : Machine 4 := unpackMachine4 566269457
noncomputable def c1387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30320f34fcd3c343f13034ccd0ff0ff003f0cf000c00f00fc00f1
noncomputable def c1387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc33ff8cc30ffb0fe33fb3fe3cf833eccfb03ec3cb3f230f80fe
noncomputable def c1387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1387tl c1387tr
noncomputable def c1387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1387t⟩
theorem c1387tl_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387tl.values = true := by
  decide +kernel
theorem c1387tr_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387tr.values = true := by
  decide +kernel
theorem c1387t_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1387tl c1387tr (by decide +kernel) c1387tl_closed c1387tr_closed
noncomputable def c1387 : VerifiedNonhalting4 := ⟨c1387M,
  GhostNGram.check_neverHalts c1387M c1387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1387t_closed)⟩
noncomputable def c1388M : Machine 4 := unpackMachine4 1206269457
noncomputable def c1388tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccd0f340f10fc4c0d3fc00fc00c0cf00fc03fc
noncomputable def c1388tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc3fecff8ffe03fb0fec0cb03e30f8cfe
noncomputable def c1388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1388tl c1388tr
noncomputable def c1388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1388t⟩
theorem c1388tl_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388tl.values = true := by
  decide +kernel
theorem c1388tr_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388tr.values = true := by
  decide +kernel
theorem c1388t_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1388tl c1388tr (by decide +kernel) c1388tl_closed c1388tr_closed
noncomputable def c1388 : VerifiedNonhalting4 := ⟨c1388M,
  GhostNGram.check_neverHalts c1388M c1388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1388t_closed)⟩
noncomputable def c1389M : Machine 4 := unpackMachine4 244197457
noncomputable def c1389t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00cc3ef0fbc0df3c4c0d000b0f1f3f00f1c3f0030c0c00fc33f0cf1
noncomputable def c1389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1389t⟩
theorem c1389t_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389t.values = true := by
  decide +kernel
noncomputable def c1389 : VerifiedNonhalting4 := ⟨c1389M,
  GhostNGram.check_neverHalts c1389M c1389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1389t_closed)⟩
noncomputable def c1390M : Machine 4 := unpackMachine4 11955237457
noncomputable def c1390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc3e000f00303c4c0d00c0c3003f00cd
noncomputable def c1390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1390t⟩
theorem c1390t_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390t.values = true := by
  decide +kernel
noncomputable def c1390 : VerifiedNonhalting4 := ⟨c1390M,
  GhostNGram.check_neverHalts c1390M c1390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1390t_closed)⟩
noncomputable def c1391M : Machine 4 := unpackMachine4 24755237457
noncomputable def c1391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c340f13034f3000c0c300cc00fc
noncomputable def c1391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff0c300ff30330f8f3ec00c0c3
noncomputable def c1391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1391tl c1391tr
noncomputable def c1391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1391t⟩
theorem c1391tl_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391tl.values = true := by
  decide +kernel
theorem c1391tr_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391tr.values = true := by
  decide +kernel
theorem c1391t_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1391tl c1391tr (by decide +kernel) c1391tl_closed c1391tr_closed
noncomputable def c1391 : VerifiedNonhalting4 := ⟨c1391M,
  GhostNGram.check_neverHalts c1391M c1391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1391t_closed)⟩
noncomputable def c1392M : Machine 4 := unpackMachine4 500517457
noncomputable def c1392t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fc0230f80f100c00fc30c4c0d
noncomputable def c1392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1392t⟩
theorem c1392t_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392t.values = true := by
  decide +kernel
noncomputable def c1392 : VerifiedNonhalting4 := ⟨c1392M,
  GhostNGram.check_neverHalts c1392M c1392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1392t_closed)⟩
noncomputable def c1393M : Machine 4 := unpackMachine4 564197457
noncomputable def c1393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ec00cc0203c4c0df0080fc30c4c3c00c003cf0f3c31
noncomputable def c1393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1393t⟩
theorem c1393t_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393t.values = true := by
  decide +kernel
noncomputable def c1393 : VerifiedNonhalting4 := ⟨c1393M,
  GhostNGram.check_neverHalts c1393M c1393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1393t_closed)⟩
noncomputable def c1394M : Machine 4 := unpackMachine4 565477457
noncomputable def c1394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3ec00cc0d00c00fc03c4c32
noncomputable def c1394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1394t⟩
theorem c1394t_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394t.values = true := by
  decide +kernel
noncomputable def c1394 : VerifiedNonhalting4 := ⟨c1394M,
  GhostNGram.check_neverHalts c1394M c1394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1394t_closed)⟩
noncomputable def c1395M : Machine 4 := unpackMachine4 565797457
noncomputable def c1395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300330c8c3e03c403003f0c0d
noncomputable def c1395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1395t⟩
theorem c1395t_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395t.values = true := by
  decide +kernel
noncomputable def c1395 : VerifiedNonhalting4 := ⟨c1395M,
  GhostNGram.check_neverHalts c1395M c1395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1395t_closed)⟩
noncomputable def c1396M : Machine 4 := unpackMachine4 8307237457
noncomputable def c1396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f003300cc0d00c00fc03c4c3e
noncomputable def c1396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1396t⟩
theorem c1396t_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396t.values = true := by
  decide +kernel
noncomputable def c1396 : VerifiedNonhalting4 := ⟨c1396M,
  GhostNGram.check_neverHalts c1396M c1396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1396t_closed)⟩
noncomputable def c1397M : Machine 4 := unpackMachine4 21235237457
noncomputable def c1397tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc03f0cfc0ff0c3c0cf000c0c3003c3cf0
noncomputable def c1397tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc70f10fc73f13ff3ffcc3f03fccff00f1
noncomputable def c1397tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1397tll c1397tlr
noncomputable def c1397trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fb3cd3f37fcd3337ccd30340cdc3343cd
noncomputable def c1397trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ffc0cc03ff3f8ffefffb03f
noncomputable def c1397tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1397trl c1397trr
noncomputable def c1397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1397tl c1397tr
noncomputable def c1397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1397t⟩
theorem c1397tll_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tll.values = true := by
  decide +kernel
theorem c1397tlr_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tlr.values = true := by
  decide +kernel
theorem c1397tl_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1397tll c1397tlr (by decide +kernel) c1397tll_closed c1397tlr_closed
theorem c1397trl_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397trl.values = true := by
  decide +kernel
theorem c1397trr_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397trr.values = true := by
  decide +kernel
theorem c1397tr_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1397trl c1397trr (by decide +kernel) c1397trl_closed c1397trr_closed
theorem c1397t_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1397tl c1397tr (by decide +kernel) c1397tl_closed c1397tr_closed
noncomputable def c1397 : VerifiedNonhalting4 := ⟨c1397M,
  GhostNGram.check_neverHalts c1397M c1397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1397t_closed)⟩
noncomputable def c1398M : Machine 4 := unpackMachine4 820517457
noncomputable def c1398t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccc0df008c3e30c40f100c00fcc3f30f1
noncomputable def c1398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1398t⟩
theorem c1398t_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398t.values = true := by
  decide +kernel
noncomputable def c1398 : VerifiedNonhalting4 := ⟨c1398M,
  GhostNGram.check_neverHalts c1398M c1398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1398t_closed)⟩
noncomputable def c1399M : Machine 4 := unpackMachine4 16435237457
noncomputable def c1399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f34c3ec0cc0f100c0cf003f0c0d
noncomputable def c1399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1399t⟩
theorem c1399t_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399t.values = true := by
  decide +kernel
noncomputable def c1399 : VerifiedNonhalting4 := ⟨c1399M,
  GhostNGram.check_neverHalts c1399M c1399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1399t_closed)⟩
noncomputable def c1400M : Machine 4 := unpackMachine4 17715237457
noncomputable def c1400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f34c3ec0cc0f100c0cf003f0c0d
noncomputable def c1400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1400t⟩
theorem c1400t_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400t.values = true := by
  decide +kernel
noncomputable def c1400 : VerifiedNonhalting4 := ⟨c1400M,
  GhostNGram.check_neverHalts c1400M c1400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1400t_closed)⟩
noncomputable def c1401M : Machine 4 := unpackMachine4 1204197457
noncomputable def c1401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4cfcf3f3f3c00c033c3cf00fc
noncomputable def c1401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc3ef0f8cc2f3c4c0df037cc2
noncomputable def c1401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1401tl c1401tr
noncomputable def c1401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1401t⟩
theorem c1401tl_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tl.values = true := by
  decide +kernel
theorem c1401tr_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tr.values = true := by
  decide +kernel
theorem c1401t_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1401tl c1401tr (by decide +kernel) c1401tl_closed c1401tr_closed
noncomputable def c1401 : VerifiedNonhalting4 := ⟨c1401M,
  GhostNGram.check_neverHalts c1401M c1401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1401t_closed)⟩
noncomputable def c1402M : Machine 4 := unpackMachine4 2547237457
noncomputable def c1402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f03333ccc0d00c00fc03c4c3e
noncomputable def c1402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1402t⟩
theorem c1402t_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402t.values = true := by
  decide +kernel
noncomputable def c1402 : VerifiedNonhalting4 := ⟨c1402M,
  GhostNGram.check_neverHalts c1402M c1402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1402t_closed)⟩
noncomputable def c1403M : Machine 4 := unpackMachine4 8947237457
noncomputable def c1403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfcfccff3c3cf033cccccf330f8c0d3c340fc00c033003c4f3e
noncomputable def c1403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1403t⟩
theorem c1403t_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403t.values = true := by
  decide +kernel
noncomputable def c1403 : VerifiedNonhalting4 := ⟨c1403M,
  GhostNGram.check_neverHalts c1403M c1403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1403t_closed)⟩
noncomputable def c1404M : Machine 4 := unpackMachine4 15347237457
noncomputable def c1404t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3cf03333cc3fff0340f13034cfc00c00fcf3f0c3e
noncomputable def c1404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1404t⟩
theorem c1404t_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404t.values = true := by
  decide +kernel
noncomputable def c1404 : VerifiedNonhalting4 := ⟨c1404M,
  GhostNGram.check_neverHalts c1404M c1404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1404t_closed)⟩
noncomputable def c1405M : Machine 4 := unpackMachine4 435893457
noncomputable def c1405tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0f03cfc0f0003c000c0f030fc0c0303c
noncomputable def c1405tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c7f0fc0c0c430fc3ccf3f33c003f0f0fc
noncomputable def c1405tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c1405tll c1405tlr
noncomputable def c1405tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf000cf03efc0fbf002fc334f0020c0f830cd3c037f00dfc3c400f10c3c4f0f10c034f0cd
noncomputable def c1405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258097) c1405tl c1405tr
noncomputable def c1405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1405t⟩
theorem c1405tll_closed : every (GhostNGram.checkLocal c1405M c1405S 2) c1405tll.values = true := by
  decide +kernel
theorem c1405tlr_closed : every (GhostNGram.checkLocal c1405M c1405S 2) c1405tlr.values = true := by
  decide +kernel
theorem c1405tl_closed : every (GhostNGram.checkLocal c1405M c1405S 2) c1405tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c1405tll c1405tlr (by decide +kernel) c1405tll_closed c1405tlr_closed
theorem c1405tr_closed : every (GhostNGram.checkLocal c1405M c1405S 2) c1405tr.values = true := by
  decide +kernel
theorem c1405t_closed : every (GhostNGram.checkLocal c1405M c1405S 2) c1405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258097) c1405tl c1405tr (by decide +kernel) c1405tl_closed c1405tr_closed
noncomputable def c1405 : VerifiedNonhalting4 := ⟨c1405M,
  GhostNGram.check_neverHalts c1405M c1405S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1405t_closed)⟩
noncomputable def c1406M : Machine 4 := unpackMachine4 1075893457
noncomputable def c1406tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf0333c3ccf3f33c000f0f03c000c0f0f0fc3c3f03c
noncomputable def c1406tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30310cff0f3fcfcff0f0fc3fcf3ff3c003f3f0fc
noncomputable def c1406tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16188) c1406tll c1406tlr
noncomputable def c1406trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc334300dfc034f0cd0cfc4f3f1003c4f0f1fc3c7f3f1
noncomputable def c1406trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c033fc0f8f0fefc3fbf0023cf37f3cd3c008303e
noncomputable def c1406tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1406trl c1406trr
noncomputable def c1406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258097) c1406tl c1406tr
noncomputable def c1406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1406t⟩
theorem c1406tll_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406tll.values = true := by
  decide +kernel
theorem c1406tlr_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406tlr.values = true := by
  decide +kernel
theorem c1406tl_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16188) c1406tll c1406tlr (by decide +kernel) c1406tll_closed c1406tlr_closed
theorem c1406trl_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406trl.values = true := by
  decide +kernel
theorem c1406trr_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406trr.values = true := by
  decide +kernel
theorem c1406tr_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1406trl c1406trr (by decide +kernel) c1406trl_closed c1406trr_closed
theorem c1406t_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258097) c1406tl c1406tr (by decide +kernel) c1406tl_closed c1406tr_closed
noncomputable def c1406 : VerifiedNonhalting4 := ⟨c1406M,
  GhostNGram.check_neverHalts c1406M c1406S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1406t_closed)⟩
noncomputable def c1407M : Machine 4 := unpackMachine4 10292693457
noncomputable def c1407tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c7c3133f3cfc0ff3c3c0cf003c00c00f030f00fc
noncomputable def c1407tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f30fbc3e33f8ccdf008c0d33c43f1f03403e
noncomputable def c1407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1407tl c1407tr
noncomputable def c1407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1407t⟩
theorem c1407tl_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407tl.values = true := by
  decide +kernel
theorem c1407tr_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407tr.values = true := by
  decide +kernel
theorem c1407t_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1407tl c1407tr (by decide +kernel) c1407tl_closed c1407tr_closed
noncomputable def c1407 : VerifiedNonhalting4 := ⟨c1407M,
  GhostNGram.check_neverHalts c1407M c1407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1407t_closed)⟩
noncomputable def c1408M : Machine 4 := unpackMachine4 23092693457
noncomputable def c1408tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc0cf0f3cfcf0c3c00c03f000f3c3c
noncomputable def c1408tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c40f133c7ffcf3f03fc3ff0c31
noncomputable def c1408tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1408tll c1408tlr
noncomputable def c1408trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02f334fcdff37c0d3fc7ff13034ccd
noncomputable def c1408trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffffe30ffcfef0f80fe33f8ffe
noncomputable def c1408tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1408trl c1408trr
noncomputable def c1408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1408tl c1408tr
noncomputable def c1408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1408t⟩
theorem c1408tll_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408tll.values = true := by
  decide +kernel
theorem c1408tlr_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408tlr.values = true := by
  decide +kernel
theorem c1408tl_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1408tll c1408tlr (by decide +kernel) c1408tll_closed c1408tlr_closed
theorem c1408trl_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408trl.values = true := by
  decide +kernel
theorem c1408trr_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408trr.values = true := by
  decide +kernel
theorem c1408tr_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1408trl c1408trr (by decide +kernel) c1408trl_closed c1408trr_closed
theorem c1408t_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1408tl c1408tr (by decide +kernel) c1408tl_closed c1408tr_closed
noncomputable def c1408 : VerifiedNonhalting4 := ⟨c1408M,
  GhostNGram.check_neverHalts c1408M c1408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1408t_closed)⟩
noncomputable def c1409M : Machine 4 := unpackMachine4 501493457
noncomputable def c1409t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef00fc0d03c4c0df0c80fc30c4c3c00c003cf0f3c31
noncomputable def c1409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1409t⟩
theorem c1409t_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409t.values = true := by
  decide +kernel
noncomputable def c1409 : VerifiedNonhalting4 := ⟨c1409M,
  GhostNGram.check_neverHalts c1409M c1409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1409t_closed)⟩
noncomputable def c1410M : Machine 4 := unpackMachine4 565493457
noncomputable def c1410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00cc3ef0fbc0d03c4c0df0c8c3133f3cfcf0f003000f0c3c03f3c31
noncomputable def c1410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1410t⟩
theorem c1410t_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410t.values = true := by
  decide +kernel
noncomputable def c1410 : VerifiedNonhalting4 := ⟨c1410M,
  GhostNGram.check_neverHalts c1410M c1410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1410t_closed)⟩
noncomputable def c1411M : Machine 4 := unpackMachine4 757493457
noncomputable def c1411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f0c31fcf00fc33f3c3c0cf003c00c3c3030f0f3c
noncomputable def c1411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef0cfccdf0c8c3e3037c0d03c4cf1f3c4ccd
noncomputable def c1411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1411tl c1411tr
noncomputable def c1411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1411t⟩
theorem c1411tl_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411tl.values = true := by
  decide +kernel
theorem c1411tr_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411tr.values = true := by
  decide +kernel
theorem c1411t_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1411tl c1411tr (by decide +kernel) c1411tl_closed c1411tr_closed
noncomputable def c1411 : VerifiedNonhalting4 := ⟨c1411M,
  GhostNGram.check_neverHalts c1411M c1411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1411t_closed)⟩
noncomputable def c1412M : Machine 4 := unpackMachine4 1141493457
noncomputable def c1412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfc30c7f3c03f0cfcf0f033c00c003c30f0f3c
noncomputable def c1412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef0cfccdf0c8c3e3037c0d03c4cf1f3c4ccd
noncomputable def c1412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1412tl c1412tr
noncomputable def c1412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1412t⟩
theorem c1412tl_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412tl.values = true := by
  decide +kernel
theorem c1412tr_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412tr.values = true := by
  decide +kernel
theorem c1412t_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1412tl c1412tr (by decide +kernel) c1412tl_closed c1412tr_closed
noncomputable def c1412 : VerifiedNonhalting4 := ⟨c1412M,
  GhostNGram.check_neverHalts c1412M c1412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1412t_closed)⟩
noncomputable def c1413M : Machine 4 := unpackMachine4 1205493457
noncomputable def c1413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff0c310ff0cfcf3f0ffcfcf033c3cf0c3c00c003cf0f00fc
noncomputable def c1413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef0cfc3ef0c8c3e33fbc0d3337cf103c4cf13037ccd
noncomputable def c1413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1413tl c1413tr
noncomputable def c1413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1413t⟩
theorem c1413tl_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413tl.values = true := by
  decide +kernel
theorem c1413tr_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413tr.values = true := by
  decide +kernel
theorem c1413t_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1413tl c1413tr (by decide +kernel) c1413tl_closed c1413tr_closed
noncomputable def c1413 : VerifiedNonhalting4 := ⟨c1413M,
  GhostNGram.check_neverHalts c1413M c1413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1413t_closed)⟩
noncomputable def c1414M : Machine 4 := unpackMachine4 10294293457
noncomputable def c1414tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f03fcfcf00fc33f3c3c0cf003c00c00f030f0f3c
noncomputable def c1414tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc4cf1f3c43f13cc7f31fff0c31f0c40f1
noncomputable def c1414tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1414tll c1414tlr
noncomputable def c1414trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc8c3ef0cbf32f3cbccd3f37f0df034f0d3337fcd
noncomputable def c1414trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fffe333fccf33fbcfe0cf8f3efcf8ffe
noncomputable def c1414tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1414trl c1414trr
noncomputable def c1414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1414tl c1414tr
noncomputable def c1414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1414t⟩
theorem c1414tll_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414tll.values = true := by
  decide +kernel
theorem c1414tlr_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414tlr.values = true := by
  decide +kernel
theorem c1414tl_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1414tll c1414tlr (by decide +kernel) c1414tll_closed c1414tlr_closed
theorem c1414trl_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414trl.values = true := by
  decide +kernel
theorem c1414trr_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414trr.values = true := by
  decide +kernel
theorem c1414tr_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1414trl c1414trr (by decide +kernel) c1414trl_closed c1414trr_closed
theorem c1414t_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1414tl c1414tr (by decide +kernel) c1414tl_closed c1414tr_closed
noncomputable def c1414 : VerifiedNonhalting4 := ⟨c1414M,
  GhostNGram.check_neverHalts c1414M c1414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1414t_closed)⟩
noncomputable def c1415M : Machine 4 := unpackMachine4 23094293457
noncomputable def c1415tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc0cf0f3cfcf0c3c00c03f000f3c3c
noncomputable def c1415tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c40f133c7ffcf3f03fc3ff0c31
noncomputable def c1415tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1415tll c1415tlr
noncomputable def c1415trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f334fcdff37c0d3fc7ff13034ccd
noncomputable def c1415trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffffe33fc3fef0f8cfef3f8ffe
noncomputable def c1415tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1415trl c1415trr
noncomputable def c1415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1415tl c1415tr
noncomputable def c1415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1415t⟩
theorem c1415tll_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415tll.values = true := by
  decide +kernel
theorem c1415tlr_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415tlr.values = true := by
  decide +kernel
theorem c1415tl_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1415tll c1415tlr (by decide +kernel) c1415tll_closed c1415tlr_closed
theorem c1415trl_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415trl.values = true := by
  decide +kernel
theorem c1415trr_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415trr.values = true := by
  decide +kernel
theorem c1415tr_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1415trl c1415trr (by decide +kernel) c1415trl_closed c1415trr_closed
theorem c1415t_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1415tl c1415tr (by decide +kernel) c1415tl_closed c1415tr_closed
noncomputable def c1415 : VerifiedNonhalting4 := ⟨c1415M,
  GhostNGram.check_neverHalts c1415M c1415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1415t_closed)⟩
noncomputable def c1416M : Machine 4 := unpackMachine4 565501457
noncomputable def c1416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c033034c3230f80f100c00fc00c400d
noncomputable def c1416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1416t⟩
theorem c1416t_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416t.values = true := by
  decide +kernel
noncomputable def c1416 : VerifiedNonhalting4 := ⟨c1416M,
  GhostNGram.check_neverHalts c1416M c1416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1416t_closed)⟩
noncomputable def c1417M : Machine 4 := unpackMachine4 757501457
noncomputable def c1417tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0d00034300d000c7fff0003f000f1ff3c3ff30fc3c3fc30000c3f030fccc3f3f0
noncomputable def c1417tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccccff333c0cc303e0f0f8fc330c0c8f3cd3ff34f0cd0cc343f0d3f3343c32
noncomputable def c1417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15373) c1417tl c1417tr
noncomputable def c1417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1417t⟩
theorem c1417tl_closed : every (GhostNGram.checkLocal c1417M c1417S 2) c1417tl.values = true := by
  decide +kernel
theorem c1417tr_closed : every (GhostNGram.checkLocal c1417M c1417S 2) c1417tr.values = true := by
  decide +kernel
theorem c1417t_closed : every (GhostNGram.checkLocal c1417M c1417S 2) c1417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15373) c1417tl c1417tr (by decide +kernel) c1417tl_closed c1417tr_closed
noncomputable def c1417 : VerifiedNonhalting4 := ⟨c1417M,
  GhostNGram.check_neverHalts c1417M c1417S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1417t_closed)⟩
noncomputable def c1418M : Machine 4 := unpackMachine4 1141501457
noncomputable def c1418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd303430d3c340f100c00fc00c400d
noncomputable def c1418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3ccf3e30c8f3230fbc33
noncomputable def c1418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1418tl c1418tr
noncomputable def c1418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1418t⟩
theorem c1418tl_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418tl.values = true := by
  decide +kernel
theorem c1418tr_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418tr.values = true := by
  decide +kernel
theorem c1418t_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1418tl c1418tr (by decide +kernel) c1418tl_closed c1418tr_closed
noncomputable def c1418 : VerifiedNonhalting4 := ⟨c1418M,
  GhostNGram.check_neverHalts c1418M c1418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1418t_closed)⟩
noncomputable def c1419M : Machine 4 := unpackMachine4 1205501457
noncomputable def c1419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3334c0d0c34f0d00c40f100c00fc0ff000d
noncomputable def c1419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfc33fccfcf33cf8cfe30c8f3230f8ffe
noncomputable def c1419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1419tl c1419tr
noncomputable def c1419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1419t⟩
theorem c1419tl_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419tl.values = true := by
  decide +kernel
theorem c1419tr_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419tr.values = true := by
  decide +kernel
theorem c1419t_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1419tl c1419tr (by decide +kernel) c1419tl_closed c1419tr_closed
noncomputable def c1419 : VerifiedNonhalting4 := ⟨c1419M,
  GhostNGram.check_neverHalts c1419M c1419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1419t_closed)⟩
noncomputable def c1420M : Machine 4 := unpackMachine4 2613037457
noncomputable def c1420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0c3cccd30c8c3e00c40f100c3c3003f0c0d
noncomputable def c1420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1420t⟩
theorem c1420t_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420t.values = true := by
  decide +kernel
noncomputable def c1420 : VerifiedNonhalting4 := ⟨c1420M,
  GhostNGram.check_neverHalts c1420M c1420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1420t_closed)⟩
noncomputable def c1421M : Machine 4 := unpackMachine4 9013037457
noncomputable def c1421tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d03f003103c7cf000c3c30fcc3ff0
noncomputable def c1421tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf3e003cf323334fcd30c8c3e
noncomputable def c1421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1421tl c1421tr
noncomputable def c1421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1421t⟩
theorem c1421tl_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421tl.values = true := by
  decide +kernel
theorem c1421tr_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421tr.values = true := by
  decide +kernel
theorem c1421t_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1421tl c1421tr (by decide +kernel) c1421tl_closed c1421tr_closed
noncomputable def c1421 : VerifiedNonhalting4 := ⟨c1421M,
  GhostNGram.check_neverHalts c1421M c1421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1421t_closed)⟩
noncomputable def c1422M : Machine 4 := unpackMachine4 14259277457
noncomputable def c1422t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0334c3e0c0c0f100c0c3003f0c0d
noncomputable def c1422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1422t⟩
theorem c1422t_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422t.values = true := by
  decide +kernel
noncomputable def c1422 : VerifiedNonhalting4 := ⟨c1422M,
  GhostNGram.check_neverHalts c1422M c1422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1422t_closed)⟩
noncomputable def c1423M : Machine 4 := unpackMachine4 14387277457
noncomputable def c1423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3e0c0c0c303c4c0d00c0c3003f00cd
noncomputable def c1423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1423t⟩
theorem c1423t_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423t.values = true := by
  decide +kernel
noncomputable def c1423 : VerifiedNonhalting4 := ⟨c1423M,
  GhostNGram.check_neverHalts c1423M c1423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1423t_closed)⟩
noncomputable def c1424M : Machine 4 := unpackMachine4 14899277457
noncomputable def c1424tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0d3fc4c0d03c4cfc3ff0cf1ffc3cf03fc3c3000c0c3033c00fc
noncomputable def c1424tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfcf3f00ffffe0cccc3ff0fbfcd30f83cd3337ccd3f37cfe
noncomputable def c1424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1424tl c1424tr
noncomputable def c1424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1424t⟩
theorem c1424tl_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424tl.values = true := by
  decide +kernel
theorem c1424tr_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424tr.values = true := by
  decide +kernel
theorem c1424t_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1424tl c1424tr (by decide +kernel) c1424tl_closed c1424tr_closed
noncomputable def c1424 : VerifiedNonhalting4 := ⟨c1424M,
  GhostNGram.check_neverHalts c1424M c1424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1424t_closed)⟩
noncomputable def c1425M : Machine 4 := unpackMachine4 15027277457
noncomputable def c1425tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x1eef000034d43ddf1002b5aa83ddf1056b5aa83ddf1ad6b5aa83ddf100000aa8000000000018001eef00000180000000000d9943ddf100015aa8
noncomputable def c1425tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xfb002b5af001eff00015af00001b00075af00001100000ae001eef002b54d401eef056b54d401eefad6b54d4000fb00003af0
noncomputable def c1425tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 34011846104276) c1425tlll c1425tllr
noncomputable def c1425tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x3dde90000050d01effad6b5af000000000032810001bad6b5af00001b056b5af0000fb056b5af001eff056b5af0000fbad6b5af0
noncomputable def c1425tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x3dde90001555501eefad6b5e453dde90000055501eef002b5e45000f700003e3d0000000015e4501eef00015e4501eef056b5e45
noncomputable def c1425tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 81604381749) c1425tlrl c1425tlrr
noncomputable def c1425tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 34080568335088) c1425tll c1425tlr
noncomputable def c1425trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xf7056b5e7d00000ad6b5e6d00007ad6b5e6d000f7002b5e7d0000000eb5e6d3dde9056b55553dde9ad6b55550000700075e6d00007056b5e6d
noncomputable def c1425trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x1eef002aa8a700000ad6bcd9f01eef0000a8a700000ad6bc383000050000068e00000002bc383000001d6bc3830000000ebcd9f
noncomputable def c1425trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1063766417021) c1425trll c1425trlr
noncomputable def c1425trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xf7002b57d7000f7000007d7000f7000757d7000f7ad6bcfbf01eefad6aa8a7000f7002bcfbf000f7056bcfbf00000000188cf
noncomputable def c1425trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x7ad6b5bf30000700eb5bf300007056b5bf300007ad6bcddf000f7ad6b57d7000070007cddf00007056bcddf0000700015bf3
noncomputable def c1425trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1060947843031) c1425trrl c1425trrr
noncomputable def c1425tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 34011936893095) c1425trl c1425trr
noncomputable def c1425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1088417730090325) c1425tl c1425tr
noncomputable def c1425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 4 5 0xad6b5056b500eb5002b500075000150000300000), (unpackWindows 4 4 5 0xf701eef0000700000), c1425t⟩
theorem c1425tlll_closed : every (GhostNGram.checkLocal c1425M c1425S 3) c1425tlll.values = true := by
  decide +kernel
theorem c1425tllr_closed : every (GhostNGram.checkLocal c1425M c1425S 3) c1425tllr.values = true := by
  decide +kernel
theorem c1425tll_closed : every (GhostNGram.checkLocal c1425M c1425S 3) c1425tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 34011846104276) c1425tlll c1425tllr (by decide +kernel) c1425tlll_closed c1425tllr_closed
theorem c1425tlrl_closed : every (GhostNGram.checkLocal c1425M c1425S 3) c1425tlrl.values = true := by
  decide +kernel
theorem c1425tlrr_closed : every (GhostNGram.checkLocal c1425M c1425S 3) c1425tlrr.values = true := by
  decide +kernel
theorem c1425tlr_closed : every (GhostNGram.checkLocal c1425M c1425S 3) c1425tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 81604381749) c1425tlrl c1425tlrr (by decide +kernel) c1425tlrl_closed c1425tlrr_closed
theorem c1425tl_closed : every (GhostNGram.checkLocal c1425M c1425S 3) c1425tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 34080568335088) c1425tll c1425tlr (by decide +kernel) c1425tll_closed c1425tlr_closed
theorem c1425trll_closed : every (GhostNGram.checkLocal c1425M c1425S 3) c1425trll.values = true := by
  decide +kernel
theorem c1425trlr_closed : every (GhostNGram.checkLocal c1425M c1425S 3) c1425trlr.values = true := by
  decide +kernel
theorem c1425trl_closed : every (GhostNGram.checkLocal c1425M c1425S 3) c1425trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1063766417021) c1425trll c1425trlr (by decide +kernel) c1425trll_closed c1425trlr_closed
theorem c1425trrl_closed : every (GhostNGram.checkLocal c1425M c1425S 3) c1425trrl.values = true := by
  decide +kernel
theorem c1425trrr_closed : every (GhostNGram.checkLocal c1425M c1425S 3) c1425trrr.values = true := by
  decide +kernel
theorem c1425trr_closed : every (GhostNGram.checkLocal c1425M c1425S 3) c1425trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1060947843031) c1425trrl c1425trrr (by decide +kernel) c1425trrl_closed c1425trrr_closed
theorem c1425tr_closed : every (GhostNGram.checkLocal c1425M c1425S 3) c1425tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 34011936893095) c1425trl c1425trr (by decide +kernel) c1425trl_closed c1425trr_closed
theorem c1425t_closed : every (GhostNGram.checkLocal c1425M c1425S 3) c1425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1088417730090325) c1425tl c1425tr (by decide +kernel) c1425tl_closed c1425tr_closed
noncomputable def c1425 : VerifiedNonhalting4 := ⟨c1425M,
  GhostNGram.check_neverHalts c1425M c1425S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1425t_closed)⟩
noncomputable def c1426M : Machine 4 := unpackMachine4 15412397457
noncomputable def c1426t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc0230f80f100c00fc30c4c0d
noncomputable def c1426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1426t⟩
theorem c1426t_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426t.values = true := by
  decide +kernel
noncomputable def c1426 : VerifiedNonhalting4 := ⟨c1426M,
  GhostNGram.check_neverHalts c1426M c1426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1426t_closed)⟩
noncomputable def c1427M : Machine 4 := unpackMachine4 15412557457
noncomputable def c1427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc0230f80f100c00fc30c4c0d
noncomputable def c1427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1427t⟩
theorem c1427t_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427t.values = true := by
  decide +kernel
noncomputable def c1427 : VerifiedNonhalting4 := ⟨c1427M,
  GhostNGram.check_neverHalts c1427M c1427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1427t_closed)⟩
noncomputable def c1428M : Machine 4 := unpackMachine4 15413037457
noncomputable def c1428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf13037c3103c4cf133f3cfc00c3c3003f0c31
noncomputable def c1428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33f30fbc3e3337ccdf0c803f
noncomputable def c1428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1428tl c1428tr
noncomputable def c1428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1428t⟩
theorem c1428tl_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428tl.values = true := by
  decide +kernel
theorem c1428tr_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428tr.values = true := by
  decide +kernel
theorem c1428t_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1428tl c1428tr (by decide +kernel) c1428tl_closed c1428tr_closed
noncomputable def c1428 : VerifiedNonhalting4 := ⟨c1428M,
  GhostNGram.check_neverHalts c1428M c1428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1428t_closed)⟩
noncomputable def c1429M : Machine 4 := unpackMachine4 15413997457
noncomputable def c1429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0df0340f133c7cf1f3f0c3100c00fc33f3c31
noncomputable def c1429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3ff0f803ff337c3230f8c3f
noncomputable def c1429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1429tl c1429tr
noncomputable def c1429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1429t⟩
theorem c1429tl_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429tl.values = true := by
  decide +kernel
theorem c1429tr_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429tr.values = true := by
  decide +kernel
theorem c1429t_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1429tl c1429tr (by decide +kernel) c1429tl_closed c1429tr_closed
noncomputable def c1429 : VerifiedNonhalting4 := ⟨c1429M,
  GhostNGram.check_neverHalts c1429M c1429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1429t_closed)⟩
noncomputable def c1430M : Machine 4 := unpackMachine4 15414157457
noncomputable def c1430tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf130340f130c7c3133c43fc3ff0cfc00c00fcf3f3ffc
noncomputable def c1430tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3f00fcc3f0cffc3e33fbc323337ccd30fbcfe
noncomputable def c1430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1430tl c1430tr
noncomputable def c1430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1430t⟩
theorem c1430tl_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430tl.values = true := by
  decide +kernel
theorem c1430tr_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430tr.values = true := by
  decide +kernel
theorem c1430t_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1430tl c1430tr (by decide +kernel) c1430tl_closed c1430tr_closed
noncomputable def c1430 : VerifiedNonhalting4 := ⟨c1430M,
  GhostNGram.check_neverHalts c1430M c1430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1430t_closed)⟩
noncomputable def c1431M : Machine 4 := unpackMachine4 16693037457
noncomputable def c1431tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c4c0d33340fc00c3c30f0f3c31
noncomputable def c1431tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ef0c8cf2f3c803f
noncomputable def c1431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1431tl c1431tr
noncomputable def c1431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1431t⟩
theorem c1431tl_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431tl.values = true := by
  decide +kernel
theorem c1431tr_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431tr.values = true := by
  decide +kernel
theorem c1431t_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1431tl c1431tr (by decide +kernel) c1431tl_closed c1431tr_closed
noncomputable def c1431 : VerifiedNonhalting4 := ⟨c1431M,
  GhostNGram.check_neverHalts c1431M c1431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1431t_closed)⟩
noncomputable def c1432M : Machine 4 := unpackMachine4 23091437457
noncomputable def c1432tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3f0f03c3ccf000fc3c330000c3c030f30c3cf30
noncomputable def c1432tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf0033cf0cf00c3cf3fc0003cf00f3cc3c
noncomputable def c1432tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c1432tllll c1432tlllr
noncomputable def c1432tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3f3ccfc0f3f330fc003f3c0fc0c3f0f0fc
noncomputable def c1432tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfff00ffcf3ff333fc00ff3c3fc0cff0f3fc
noncomputable def c1432tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64764) c1432tllrl c1432tllrr
noncomputable def c1432tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249660) c1432tlll c1432tllr
noncomputable def c1432tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f310ccc733310fcc43c313fff03031cc0c73c31
noncomputable def c1432tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfc4fcf10cfc43cf10c3c730f13c3c73cf1
noncomputable def c1432tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1432tlrll c1432tlrlr
noncomputable def c1432tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc037300d3c034fff103fc43ff1cffc4300d
noncomputable def c1432tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc37f30dcfc37330dcf034fc0dff034f30d
noncomputable def c1432tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15373) c1432tlrrl c1432tlrrr
noncomputable def c1432tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c1432tlrl c1432tlrr
noncomputable def c1432tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212988) c1432tll c1432tlr
noncomputable def c1432trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cdcf334fccdff337f0cd0c33730cd3c3343ccd
noncomputable def c1432trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f00bffcd3c00b3fcd3cf37f3cd0ff34ffcd
noncomputable def c1432trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209869) c1432trlll c1432trllr
noncomputable def c1432trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f8f3c23ff080cc23fc0800c23c308fcc2
noncomputable def c1432trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcfbf33e3fcfbfc3efc0f83c3e3f0f8f33e
noncomputable def c1432trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c1432trlrl c1432trlrr
noncomputable def c1432trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62210) c1432trll c1432trlr
noncomputable def c1432trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cfe033fbccfe0f3f8f0fef03f830fecc3fbf0fe
noncomputable def c1432trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfffeffffbf3feff3f833fe3cff83ffe
noncomputable def c1432trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64766) c1432trrll c1432trrlr
noncomputable def c1432trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff3c3f3f0ffcc3f0c0ff303f3c0fc3c3f
noncomputable def c1432trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcfc3f3fcfcfc0f3f0ccff333f3ccffcf3f
noncomputable def c1432trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246591) c1432trrrl c1432trrrr
noncomputable def c1432trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245823) c1432trrl c1432trrr
noncomputable def c1432tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c1432trl c1432trr
noncomputable def c1432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261901) c1432tl c1432tr
noncomputable def c1432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 5 3 2 0xfcc3f00), c1432t⟩
theorem c1432tllll_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432tllll.values = true := by
  decide +kernel
theorem c1432tlllr_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432tlllr.values = true := by
  decide +kernel
theorem c1432tlll_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c1432tllll c1432tlllr (by decide +kernel) c1432tllll_closed c1432tlllr_closed
theorem c1432tllrl_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432tllrl.values = true := by
  decide +kernel
theorem c1432tllrr_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432tllrr.values = true := by
  decide +kernel
theorem c1432tllr_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64764) c1432tllrl c1432tllrr (by decide +kernel) c1432tllrl_closed c1432tllrr_closed
theorem c1432tll_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249660) c1432tlll c1432tllr (by decide +kernel) c1432tlll_closed c1432tllr_closed
theorem c1432tlrll_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432tlrll.values = true := by
  decide +kernel
theorem c1432tlrlr_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432tlrlr.values = true := by
  decide +kernel
theorem c1432tlrl_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1432tlrll c1432tlrlr (by decide +kernel) c1432tlrll_closed c1432tlrlr_closed
theorem c1432tlrrl_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432tlrrl.values = true := by
  decide +kernel
theorem c1432tlrrr_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432tlrrr.values = true := by
  decide +kernel
theorem c1432tlrr_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15373) c1432tlrrl c1432tlrrr (by decide +kernel) c1432tlrrl_closed c1432tlrrr_closed
theorem c1432tlr_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c1432tlrl c1432tlrr (by decide +kernel) c1432tlrl_closed c1432tlrr_closed
theorem c1432tl_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212988) c1432tll c1432tlr (by decide +kernel) c1432tll_closed c1432tlr_closed
theorem c1432trlll_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432trlll.values = true := by
  decide +kernel
theorem c1432trllr_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432trllr.values = true := by
  decide +kernel
theorem c1432trll_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209869) c1432trlll c1432trllr (by decide +kernel) c1432trlll_closed c1432trllr_closed
theorem c1432trlrl_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432trlrl.values = true := by
  decide +kernel
theorem c1432trlrr_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432trlrr.values = true := by
  decide +kernel
theorem c1432trlr_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c1432trlrl c1432trlrr (by decide +kernel) c1432trlrl_closed c1432trlrr_closed
theorem c1432trl_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62210) c1432trll c1432trlr (by decide +kernel) c1432trll_closed c1432trlr_closed
theorem c1432trrll_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432trrll.values = true := by
  decide +kernel
theorem c1432trrlr_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432trrlr.values = true := by
  decide +kernel
theorem c1432trrl_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64766) c1432trrll c1432trrlr (by decide +kernel) c1432trrll_closed c1432trrlr_closed
theorem c1432trrrl_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432trrrl.values = true := by
  decide +kernel
theorem c1432trrrr_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432trrrr.values = true := by
  decide +kernel
theorem c1432trrr_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246591) c1432trrrl c1432trrrr (by decide +kernel) c1432trrrl_closed c1432trrrr_closed
theorem c1432trr_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245823) c1432trrl c1432trrr (by decide +kernel) c1432trrl_closed c1432trrr_closed
theorem c1432tr_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c1432trl c1432trr (by decide +kernel) c1432trl_closed c1432trr_closed
theorem c1432t_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261901) c1432tl c1432tr (by decide +kernel) c1432tl_closed c1432tr_closed
noncomputable def c1432 : VerifiedNonhalting4 := ⟨c1432M,
  GhostNGram.check_neverHalts c1432M c1432S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1432t_closed)⟩
noncomputable def c1433M : Machine 4 := unpackMachine4 23093037457
noncomputable def c1433tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0cfcf0f0f3cfcf03f0ffc3f3000c3c30f3c0c3c
noncomputable def c1433tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf034f0d0fc7ff13037f3103c7ffc0ff0ffcf0c7cf1
noncomputable def c1433tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1433tll c1433tlr
noncomputable def c1433trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f8f3ef3cbff230fbc32fcc8fcd3337ccdff340f2
noncomputable def c1433trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33f3ffbffe03f8cfef3f803f
noncomputable def c1433tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1433trl c1433trr
noncomputable def c1433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1433tl c1433tr
noncomputable def c1433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1433t⟩
theorem c1433tll_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433tll.values = true := by
  decide +kernel
theorem c1433tlr_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433tlr.values = true := by
  decide +kernel
theorem c1433tl_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1433tll c1433tlr (by decide +kernel) c1433tll_closed c1433tlr_closed
theorem c1433trl_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433trl.values = true := by
  decide +kernel
theorem c1433trr_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433trr.values = true := by
  decide +kernel
theorem c1433tr_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1433trl c1433trr (by decide +kernel) c1433trl_closed c1433trr_closed
theorem c1433t_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1433tl c1433tr (by decide +kernel) c1433tl_closed c1433tr_closed
noncomputable def c1433 : VerifiedNonhalting4 := ⟨c1433M,
  GhostNGram.check_neverHalts c1433M c1433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1433t_closed)⟩
noncomputable def c1434M : Machine 4 := unpackMachine4 1075933457
noncomputable def c1434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4cfcf3f3c31f3c3c3c00c3c3033c00fc
noncomputable def c1434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033fff7c0230f83fdf0f4cfdf3f4ffd
noncomputable def c1434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1434tl c1434tr
noncomputable def c1434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1434t⟩
theorem c1434tl_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434tl.values = true := by
  decide +kernel
theorem c1434tr_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434tr.values = true := by
  decide +kernel
theorem c1434t_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1434tl c1434tr (by decide +kernel) c1434tl_closed c1434tr_closed
noncomputable def c1434 : VerifiedNonhalting4 := ⟨c1434M,
  GhostNGram.check_neverHalts c1434M c1434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1434t_closed)⟩
noncomputable def c1435M : Machine 4 := unpackMachine4 10292733457
noncomputable def c1435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc7cfc0ff3c31f0f00fc00c3c3003c0cfc
noncomputable def c1435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fc3e33f8c0ff00803ef0f4cfdf3f4c3e
noncomputable def c1435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1435tl c1435tr
noncomputable def c1435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1435t⟩
theorem c1435tl_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tl.values = true := by
  decide +kernel
theorem c1435tr_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tr.values = true := by
  decide +kernel
theorem c1435t_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1435tl c1435tr (by decide +kernel) c1435tl_closed c1435tr_closed
noncomputable def c1435 : VerifiedNonhalting4 := ⟨c1435M,
  GhostNGram.check_neverHalts c1435M c1435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1435t_closed)⟩
noncomputable def c1436M : Machine 4 := unpackMachine4 23092733457
noncomputable def c1436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f130f7c313ff3ffc03c40fcf3f03f000c3c30f0f03fc
noncomputable def c1436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f33fbcfe3ffbc0230f8ffd33f7cfdfff40fe
noncomputable def c1436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1436tl c1436tr
noncomputable def c1436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1436t⟩
theorem c1436tl_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436tl.values = true := by
  decide +kernel
theorem c1436tr_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436tr.values = true := by
  decide +kernel
theorem c1436t_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1436tl c1436tr (by decide +kernel) c1436tl_closed c1436tr_closed
noncomputable def c1436 : VerifiedNonhalting4 := ⟨c1436M,
  GhostNGram.check_neverHalts c1436M c1436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1436t_closed)⟩
noncomputable def c1437M : Machine 4 := unpackMachine4 565533457
noncomputable def c1437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00cc3ef0fbcfdf0f4cfdf0c80f1f3f3c3103f0030f0c3c3c33f0c3d
noncomputable def c1437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1437t⟩
theorem c1437t_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437t.values = true := by
  decide +kernel
noncomputable def c1437 : VerifiedNonhalting4 := ⟨c1437M,
  GhostNGram.check_neverHalts c1437M c1437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1437t_closed)⟩
noncomputable def c1438M : Machine 4 := unpackMachine4 1205533457
noncomputable def c1438tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4ffcfff00fc00c3c30f0f03fc
noncomputable def c1438tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3fbc3230f4cfdf3f4c3e
noncomputable def c1438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1438tl c1438tr
noncomputable def c1438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1438t⟩
theorem c1438tl_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438tl.values = true := by
  decide +kernel
theorem c1438tr_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438tr.values = true := by
  decide +kernel
theorem c1438t_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1438tl c1438tr (by decide +kernel) c1438tl_closed c1438tr_closed
noncomputable def c1438 : VerifiedNonhalting4 := ⟨c1438M,
  GhostNGram.check_neverHalts c1438M c1438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1438t_closed)⟩
noncomputable def c1439M : Machine 4 := unpackMachine4 10294333457
noncomputable def c1439tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfcf3f3c3cfcf00fc03c3cf000c3c30fcc3ff0
noncomputable def c1439tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f43f1ffc4c3dfcc40f13ff3ffcf0c7cf1
noncomputable def c1439tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1439tll c1439tlr
noncomputable def c1439trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0fbf32f3cbff23ff7ffdfcf4cfdf3f7c32
noncomputable def c1439trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcff3f8ffe3cfbf3e33fbffe
noncomputable def c1439tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1439trl c1439trr
noncomputable def c1439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1439tl c1439tr
noncomputable def c1439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1439t⟩
theorem c1439tll_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439tll.values = true := by
  decide +kernel
theorem c1439tlr_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439tlr.values = true := by
  decide +kernel
theorem c1439tl_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1439tll c1439tlr (by decide +kernel) c1439tll_closed c1439tlr_closed
theorem c1439trl_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439trl.values = true := by
  decide +kernel
theorem c1439trr_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439trr.values = true := by
  decide +kernel
theorem c1439tr_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1439trl c1439trr (by decide +kernel) c1439trl_closed c1439trr_closed
theorem c1439t_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1439tl c1439tr (by decide +kernel) c1439tl_closed c1439tr_closed
noncomputable def c1439 : VerifiedNonhalting4 := ⟨c1439M,
  GhostNGram.check_neverHalts c1439M c1439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1439t_closed)⟩
noncomputable def c1440M : Machine 4 := unpackMachine4 23094333457
noncomputable def c1440tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f130f7c313ff3ffc03c40fcf3f03f000c3c30f0f03fc
noncomputable def c1440tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff0ff8ffefffbc3230f8ffd33f7cfdfff4cfe
noncomputable def c1440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1440tl c1440tr
noncomputable def c1440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1440t⟩
theorem c1440tl_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440tl.values = true := by
  decide +kernel
theorem c1440tr_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440tr.values = true := by
  decide +kernel
theorem c1440t_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1440tl c1440tr (by decide +kernel) c1440tl_closed c1440tr_closed
noncomputable def c1440 : VerifiedNonhalting4 := ⟨c1440M,
  GhostNGram.check_neverHalts c1440M c1440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1440t_closed)⟩
noncomputable def c1441M : Machine 4 := unpackMachine4 1075941457
noncomputable def c1441t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfc0230f8ffdf3f43fdfff7c3d03c4c3d03f003033c3cf0f0c4cfd
noncomputable def c1441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1441t⟩
theorem c1441t_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441t.values = true := by
  decide +kernel
noncomputable def c1441 : VerifiedNonhalting4 := ⟨c1441M,
  GhostNGram.check_neverHalts c1441M c1441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1441t_closed)⟩
noncomputable def c1442M : Machine 4 := unpackMachine4 10292741457
noncomputable def c1442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f10ff3c3103c4cfc00c00f003f3cfc
noncomputable def c1442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff0f8cfe303c03ef0f4cfdf008c3e
noncomputable def c1442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1442tl c1442tr
noncomputable def c1442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1442t⟩
theorem c1442tl_closed : every (GhostNGram.checkLocal c1442M c1442S 1) c1442tl.values = true := by
  decide +kernel
theorem c1442tr_closed : every (GhostNGram.checkLocal c1442M c1442S 1) c1442tr.values = true := by
  decide +kernel
theorem c1442t_closed : every (GhostNGram.checkLocal c1442M c1442S 1) c1442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1442tl c1442tr (by decide +kernel) c1442tl_closed c1442tr_closed
noncomputable def c1442 : VerifiedNonhalting4 := ⟨c1442M,
  GhostNGram.check_neverHalts c1442M c1442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1442t_closed)⟩
noncomputable def c1443M : Machine 4 := unpackMachine4 23092741457
noncomputable def c1443tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f7c3103c43f10ff0ffc00c03f003f3ffc
noncomputable def c1443tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fccfef3f8ffef008c3ef3f4ffdfff40fe
noncomputable def c1443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1443tl c1443tr
noncomputable def c1443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1443t⟩
theorem c1443tl_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443tl.values = true := by
  decide +kernel
theorem c1443tr_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443tr.values = true := by
  decide +kernel
theorem c1443t_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1443tl c1443tr (by decide +kernel) c1443tl_closed c1443tr_closed
noncomputable def c1443 : VerifiedNonhalting4 := ⟨c1443M,
  GhostNGram.check_neverHalts c1443M c1443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1443t_closed)⟩
noncomputable def c1444M : Machine 4 := unpackMachine4 565541457
noncomputable def c1444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc03f0f7c3230fbc3103c4cfc00c00fcf3f0c3d
noncomputable def c1444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1444t⟩
theorem c1444t_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444t.values = true := by
  decide +kernel
noncomputable def c1444 : VerifiedNonhalting4 := ⟨c1444M,
  GhostNGram.check_neverHalts c1444M c1444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1444t_closed)⟩
noncomputable def c1445M : Machine 4 := unpackMachine4 1205541457
noncomputable def c1445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cccfef3fbc3233f7cfd30f8c3df0c40f13ff003003f03fcfff3c3d
noncomputable def c1445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1445t⟩
theorem c1445t_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445t.values = true := by
  decide +kernel
noncomputable def c1445 : VerifiedNonhalting4 := ⟨c1445M,
  GhostNGram.check_neverHalts c1445M c1445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1445t_closed)⟩
noncomputable def c1446M : Machine 4 := unpackMachine4 10294341457
noncomputable def c1446tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c310ff0ffcfff0cfc00c00f003f3cfc
noncomputable def c1446tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0f4f3dfcf7ff103c7cf10fc4c3d
noncomputable def c1446tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1446tll c1446tlr
noncomputable def c1446trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33effc8c3ef0fbf323ff7ffdf0cbcf2
noncomputable def c1446trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cffefcf8cfef3fbffe
noncomputable def c1446tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1446trl c1446trr
noncomputable def c1446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1446tl c1446tr
noncomputable def c1446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1446t⟩
theorem c1446tll_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446tll.values = true := by
  decide +kernel
theorem c1446tlr_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446tlr.values = true := by
  decide +kernel
theorem c1446tl_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1446tll c1446tlr (by decide +kernel) c1446tll_closed c1446tlr_closed
theorem c1446trl_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446trl.values = true := by
  decide +kernel
theorem c1446trr_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446trr.values = true := by
  decide +kernel
theorem c1446tr_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1446trl c1446trr (by decide +kernel) c1446trl_closed c1446trr_closed
theorem c1446t_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1446tl c1446tr (by decide +kernel) c1446tl_closed c1446tr_closed
noncomputable def c1446 : VerifiedNonhalting4 := ⟨c1446M,
  GhostNGram.check_neverHalts c1446M c1446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1446t_closed)⟩
noncomputable def c1447M : Machine 4 := unpackMachine4 23094341457
noncomputable def c1447tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f7c3103c43f10ff0ffc00c03f003f3ffc
noncomputable def c1447tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fc3fe3ffbffef0c8c3ef3f4ffdfff4cfe
noncomputable def c1447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1447tl c1447tr
noncomputable def c1447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1447t⟩
theorem c1447tl_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447tl.values = true := by
  decide +kernel
theorem c1447tr_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447tr.values = true := by
  decide +kernel
theorem c1447t_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1447tl c1447tr (by decide +kernel) c1447tl_closed c1447tr_closed
noncomputable def c1447 : VerifiedNonhalting4 := ⟨c1447M,
  GhostNGram.check_neverHalts c1447M c1447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1447t_closed)⟩
noncomputable def c1448M : Machine 4 := unpackMachine4 1075949457
noncomputable def c1448tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf130f43fc3ff3ffc03f0cfc00c0cf0f3c3cfc
noncomputable def c1448tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfec0ccc3ef0f8cfe3ff7ffd33f7cfd0ff7c02
noncomputable def c1448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1448tl c1448tr
noncomputable def c1448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1448t⟩
theorem c1448tl_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448tl.values = true := by
  decide +kernel
theorem c1448tr_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448tr.values = true := by
  decide +kernel
theorem c1448t_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1448tl c1448tr (by decide +kernel) c1448tl_closed c1448tr_closed
noncomputable def c1448 : VerifiedNonhalting4 := ⟨c1448M,
  GhostNGram.check_neverHalts c1448M c1448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1448t_closed)⟩
noncomputable def c1449M : Machine 4 := unpackMachine4 10292749457
noncomputable def c1449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d0ff00f10fc4cfc00c00f003f3cfc
noncomputable def c1449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccfe303cc3e33f7c0200fbc3e
noncomputable def c1449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1449tl c1449tr
noncomputable def c1449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1449t⟩
theorem c1449tl_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449tl.values = true := by
  decide +kernel
theorem c1449tr_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449tr.values = true := by
  decide +kernel
theorem c1449t_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1449tl c1449tr (by decide +kernel) c1449tl_closed c1449tr_closed
noncomputable def c1449 : VerifiedNonhalting4 := ⟨c1449M,
  GhostNGram.check_neverHalts c1449M c1449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1449t_closed)⟩
noncomputable def c1450M : Machine 4 := unpackMachine4 23092749457
noncomputable def c1450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d33f43f1fff00f130f7cfc0ff00fc00c03f033f0ffc
noncomputable def c1450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3ff3f8ffefffbc3e03fbc023ff7ffd30f8cfe
noncomputable def c1450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1450tl c1450tr
noncomputable def c1450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1450t⟩
theorem c1450tl_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450tl.values = true := by
  decide +kernel
theorem c1450tr_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450tr.values = true := by
  decide +kernel
theorem c1450t_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1450tl c1450tr (by decide +kernel) c1450tl_closed c1450tr_closed
noncomputable def c1450 : VerifiedNonhalting4 := ⟨c1450M,
  GhostNGram.check_neverHalts c1450M c1450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1450t_closed)⟩
noncomputable def c1451M : Machine 4 := unpackMachine4 565549457
noncomputable def c1451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef00fc3df0c8c3ef3f00f100c00fc33f0c3d
noncomputable def c1451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1451t⟩
theorem c1451t_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451t.values = true := by
  decide +kernel
noncomputable def c1451 : VerifiedNonhalting4 := ⟨c1451M,
  GhostNGram.check_neverHalts c1451M c1451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1451t_closed)⟩
noncomputable def c1452M : Machine 4 := unpackMachine4 1205549457
noncomputable def c1452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d3ff3ffc03c7cfc00c00fc33f03fc
noncomputable def c1452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3f8c3e33f7cfdf0cbc3e
noncomputable def c1452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1452tl c1452tr
noncomputable def c1452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1452t⟩
theorem c1452tl_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452tl.values = true := by
  decide +kernel
theorem c1452tr_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452tr.values = true := by
  decide +kernel
theorem c1452t_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1452tl c1452tr (by decide +kernel) c1452tl_closed c1452tr_closed
noncomputable def c1452 : VerifiedNonhalting4 := ⟨c1452M,
  GhostNGram.check_neverHalts c1452M c1452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1452t_closed)⟩
noncomputable def c1453M : Machine 4 := unpackMachine4 10294349457
noncomputable def c1453tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c00f003f3cfc
noncomputable def c1453tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfdf3f4f3d0fc4c3df0f7f3d
noncomputable def c1453tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1453tll c1453tlr
noncomputable def c1453trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfbc3e0cfbff2f0cbf32f3c8c3e
noncomputable def c1453trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fffe33fbcfe3ff8ccf
noncomputable def c1453tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1453trl c1453trr
noncomputable def c1453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1453tl c1453tr
noncomputable def c1453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1453t⟩
theorem c1453tll_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453tll.values = true := by
  decide +kernel
theorem c1453tlr_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453tlr.values = true := by
  decide +kernel
theorem c1453tl_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1453tll c1453tlr (by decide +kernel) c1453tll_closed c1453tlr_closed
theorem c1453trl_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453trl.values = true := by
  decide +kernel
theorem c1453trr_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453trr.values = true := by
  decide +kernel
theorem c1453tr_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1453trl c1453trr (by decide +kernel) c1453trl_closed c1453trr_closed
theorem c1453t_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1453tl c1453tr (by decide +kernel) c1453tl_closed c1453tr_closed
noncomputable def c1453 : VerifiedNonhalting4 := ⟨c1453M,
  GhostNGram.check_neverHalts c1453M c1453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1453t_closed)⟩
noncomputable def c1454M : Machine 4 := unpackMachine4 23094349457
noncomputable def c1454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d33f43f1fff00f130f7cfc0ff00fc00c03f033f0ffc
noncomputable def c1454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff0ff8ffefffbc3e33fbc323ff7ffd30fbcfe
noncomputable def c1454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1454tl c1454tr
noncomputable def c1454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1454t⟩
theorem c1454tl_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454tl.values = true := by
  decide +kernel
theorem c1454tr_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454tr.values = true := by
  decide +kernel
theorem c1454t_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1454tl c1454tr (by decide +kernel) c1454tl_closed c1454tr_closed
noncomputable def c1454 : VerifiedNonhalting4 := ⟨c1454M,
  GhostNGram.check_neverHalts c1454M c1454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1454t_closed)⟩
noncomputable def c1455M : Machine 4 := unpackMachine4 244597457
noncomputable def c1455t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c00cf0020c0f8303d000c000fc003c7c002
noncomputable def c1455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c1455t⟩
theorem c1455t_closed : every (GhostNGram.checkLocal c1455M c1455S 2) c1455t.values = true := by
  decide +kernel
noncomputable def c1455 : VerifiedNonhalting4 := ⟨c1455M,
  GhostNGram.check_neverHalts c1455M c1455S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1455t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part179

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part179
noncomputable def c1456M : Machine 4 := unpackMachine4 436597457
noncomputable def c1456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fbc03f008c3df0f4c3ef0c4cfcf3f3c3c00c0c3c03f00f1
noncomputable def c1456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1456t⟩
theorem c1456t_closed : every (GhostNGram.checkLocal c1456M c1456S 1) c1456t.values = true := by
  decide +kernel
noncomputable def c1456 : VerifiedNonhalting4 := ⟨c1456M,
  GhostNGram.check_neverHalts c1456M c1456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1456t_closed)⟩
noncomputable def c1457M : Machine 4 := unpackMachine4 563317457
noncomputable def c1457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30fbc0303c403003f0c3d
noncomputable def c1457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1457t⟩
theorem c1457t_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457t.values = true := by
  decide +kernel
noncomputable def c1457 : VerifiedNonhalting4 := ⟨c1457M,
  GhostNGram.check_neverHalts c1457M c1457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1457t_closed)⟩
noncomputable def c1458M : Machine 4 := unpackMachine4 10867317457
noncomputable def c1458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f33f803e30fbc0330f40f10fc40fc00c00f00ff0cfd
noncomputable def c1458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1458t⟩
theorem c1458t_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458t.values = true := by
  decide +kernel
noncomputable def c1458 : VerifiedNonhalting4 := ⟨c1458M,
  GhostNGram.check_neverHalts c1458M c1458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1458t_closed)⟩
noncomputable def c1459M : Machine 4 := unpackMachine4 23667317457
noncomputable def c1459tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd0fc4c3d33f43fc00c03f003f00f1
noncomputable def c1459tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3ffc0303f8cfe3ff8c3f
noncomputable def c1459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1459tl c1459tr
noncomputable def c1459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1459t⟩
theorem c1459tl_closed : every (GhostNGram.checkLocal c1459M c1459S 1) c1459tl.values = true := by
  decide +kernel
theorem c1459tr_closed : every (GhostNGram.checkLocal c1459M c1459S 1) c1459tr.values = true := by
  decide +kernel
theorem c1459t_closed : every (GhostNGram.checkLocal c1459M c1459S 1) c1459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1459tl c1459tr (by decide +kernel) c1459tl_closed c1459tr_closed
noncomputable def c1459 : VerifiedNonhalting4 := ⟨c1459M,
  GhostNGram.check_neverHalts c1459M c1459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1459t_closed)⟩
noncomputable def c1460M : Machine 4 := unpackMachine4 10995317457
noncomputable def c1460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc0f30f8cfdf3f7c3e30f7cfc03c40fc00c3c3033f3c3d
noncomputable def c1460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1460t⟩
theorem c1460t_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460t.values = true := by
  decide +kernel
noncomputable def c1460 : VerifiedNonhalting4 := ⟨c1460M,
  GhostNGram.check_neverHalts c1460M c1460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1460t_closed)⟩
noncomputable def c1461M : Machine 4 := unpackMachine4 23795317457
noncomputable def c1461t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff3fbc3330f8cfdf3f4cfe03c4ffcfff00fc00c3c300ff0c3d
noncomputable def c1461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1461t⟩
theorem c1461t_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461t.values = true := by
  decide +kernel
noncomputable def c1461 : VerifiedNonhalting4 := ⟨c1461M,
  GhostNGram.check_neverHalts c1461M c1461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1461t_closed)⟩
noncomputable def c1462M : Machine 4 := unpackMachine4 25075317457
noncomputable def c1462tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f4c3df0f4cfd33f0ffc00c3c3003f00f1
noncomputable def c1462tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f30fbc330fcccff
noncomputable def c1462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1462tl c1462tr
noncomputable def c1462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1462t⟩
theorem c1462tl_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462tl.values = true := by
  decide +kernel
theorem c1462tr_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462tr.values = true := by
  decide +kernel
theorem c1462t_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1462tl c1462tr (by decide +kernel) c1462tl_closed c1462tr_closed
noncomputable def c1462 : VerifiedNonhalting4 := ⟨c1462M,
  GhostNGram.check_neverHalts c1462M c1462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1462t_closed)⟩
noncomputable def c1463M : Machine 4 := unpackMachine4 820597457
noncomputable def c1463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc33f0f7c0230fbc3103c4cfc00c00fcf3f0c3d
noncomputable def c1463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1463t⟩
theorem c1463t_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463t.values = true := by
  decide +kernel
noncomputable def c1463 : VerifiedNonhalting4 := ⟨c1463M,
  GhostNGram.check_neverHalts c1463M c1463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1463t_closed)⟩
noncomputable def c1464M : Machine 4 := unpackMachine4 884597457
noncomputable def c1464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef0cfc3df008c3ef3f00f100c00fc33f0c3d
noncomputable def c1464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1464t⟩
theorem c1464t_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464t.values = true := by
  decide +kernel
noncomputable def c1464 : VerifiedNonhalting4 := ⟨c1464M,
  GhostNGram.check_neverHalts c1464M c1464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1464t_closed)⟩
noncomputable def c1465M : Machine 4 := unpackMachine4 2483317457
noncomputable def c1465tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4ffcfff00f133f3cfc00c303003f03fc
noncomputable def c1465tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ccfef3fbc33f3f4c3e30f7c3d33f7c3e
noncomputable def c1465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1465tl c1465tr
noncomputable def c1465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1465t⟩
theorem c1465tl_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tl.values = true := by
  decide +kernel
theorem c1465tr_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tr.values = true := by
  decide +kernel
theorem c1465t_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1465tl c1465tr (by decide +kernel) c1465tl_closed c1465tr_closed
noncomputable def c1465 : VerifiedNonhalting4 := ⟨c1465M,
  GhostNGram.check_neverHalts c1465M c1465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1465t_closed)⟩
noncomputable def c1466M : Machine 4 := unpackMachine4 15283317457
noncomputable def c1466t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff3fbc3330f8cfdf3f4cfe03c4ffcfff00fc00c3c300ff0c3d
noncomputable def c1466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1466t⟩
theorem c1466t_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466t.values = true := by
  decide +kernel
noncomputable def c1466 : VerifiedNonhalting4 := ⟨c1466M,
  GhostNGram.check_neverHalts c1466M c1466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1466t_closed)⟩
noncomputable def c1467M : Machine 4 := unpackMachine4 5107317457
noncomputable def c1467t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333f03e30fbc3303c4c3d00c0cf003f03fd
noncomputable def c1467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1467t⟩
theorem c1467t_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467t.values = true := by
  decide +kernel
noncomputable def c1467 : VerifiedNonhalting4 := ⟨c1467M,
  GhostNGram.check_neverHalts c1467M c1467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1467t_closed)⟩
noncomputable def c1468M : Machine 4 := unpackMachine4 8947317457
noncomputable def c1468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4cfcf3f3f3c00c033c3cf00fc
noncomputable def c1468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc33333cc3ef3c4c3df0f7c3e
noncomputable def c1468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1468tl c1468tr
noncomputable def c1468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1468t⟩
theorem c1468tl_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468tl.values = true := by
  decide +kernel
theorem c1468tr_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468tr.values = true := by
  decide +kernel
theorem c1468t_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1468tl c1468tr (by decide +kernel) c1468tl_closed c1468tr_closed
noncomputable def c1468 : VerifiedNonhalting4 := ⟨c1468M,
  GhostNGram.check_neverHalts c1468M c1468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1468t_closed)⟩
noncomputable def c1469M : Machine 4 := unpackMachine4 11507317457
noncomputable def c1469tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f833e3cf4cfd3ff40f10fc40fc00c00f00ff0c3d
noncomputable def c1469tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcffc3cccff33fcf3ffcfc3333f8ffefccfc0f
noncomputable def c1469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1469tl c1469tr
noncomputable def c1469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1469t⟩
theorem c1469tl_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469tl.values = true := by
  decide +kernel
theorem c1469tr_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469tr.values = true := by
  decide +kernel
theorem c1469t_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1469tl c1469tr (by decide +kernel) c1469tl_closed c1469tr_closed
noncomputable def c1469 : VerifiedNonhalting4 := ⟨c1469M,
  GhostNGram.check_neverHalts c1469M c1469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1469t_closed)⟩
noncomputable def c1470M : Machine 4 := unpackMachine4 24307317457
noncomputable def c1470tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd0fc4c3d33f43fc00c03f003f00f1
noncomputable def c1470tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffccfff3ffc3333f83fe3ffbc3f
noncomputable def c1470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1470tl c1470tr
noncomputable def c1470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1470t⟩
theorem c1470tl_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470tl.values = true := by
  decide +kernel
theorem c1470tr_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470tr.values = true := by
  decide +kernel
theorem c1470t_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1470tl c1470tr (by decide +kernel) c1470tl_closed c1470tr_closed
noncomputable def c1470 : VerifiedNonhalting4 := ⟨c1470M,
  GhostNGram.check_neverHalts c1470M c1470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1470t_closed)⟩
noncomputable def c1471M : Machine 4 := unpackMachine4 1332477457
noncomputable def c1471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30f7c0230f8c3100c003c03f00f1
noncomputable def c1471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1471t⟩
theorem c1471t_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471t.values = true := by
  decide +kernel
noncomputable def c1471 : VerifiedNonhalting4 := ⟨c1471M,
  GhostNGram.check_neverHalts c1471M c1471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1471t_closed)⟩
noncomputable def c1472M : Machine 4 := unpackMachine4 1332637457
noncomputable def c1472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30f7c0230f8c3100c003c03f00f1
noncomputable def c1472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1472t⟩
theorem c1472t_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472t.values = true := by
  decide +kernel
noncomputable def c1472 : VerifiedNonhalting4 := ⟨c1472M,
  GhostNGram.check_neverHalts c1472M c1472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1472t_closed)⟩
noncomputable def c1473M : Machine 4 := unpackMachine4 1333117457
noncomputable def c1473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d30c40f1c3c40fc00c3c3000f30fc
noncomputable def c1473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cff3f7c3230fb0cf
noncomputable def c1473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1473tl c1473tr
noncomputable def c1473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1473t⟩
theorem c1473tl_closed : every (GhostNGram.checkLocal c1473M c1473S 1) c1473tl.values = true := by
  decide +kernel
theorem c1473tr_closed : every (GhostNGram.checkLocal c1473M c1473S 1) c1473tr.values = true := by
  decide +kernel
theorem c1473t_closed : every (GhostNGram.checkLocal c1473M c1473S 1) c1473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1473tl c1473tr (by decide +kernel) c1473tl_closed c1473tr_closed
noncomputable def c1473 : VerifiedNonhalting4 := ⟨c1473M,
  GhostNGram.check_neverHalts c1473M c1473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1473t_closed)⟩
noncomputable def c1474M : Machine 4 := unpackMachine4 1334077457
noncomputable def c1474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3ccfdf0c8c3e30c40f100c003c03f0c3d
noncomputable def c1474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1474t⟩
theorem c1474t_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474t.values = true := by
  decide +kernel
noncomputable def c1474 : VerifiedNonhalting4 := ⟨c1474M,
  GhostNGram.check_neverHalts c1474M c1474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1474t_closed)⟩
noncomputable def c1475M : Machine 4 := unpackMachine4 1334237457
noncomputable def c1475t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3cc3e33f7c3233f8c3103c40fc00c003c0ff0c3d
noncomputable def c1475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1475t⟩
theorem c1475t_closed : every (GhostNGram.checkLocal c1475M c1475S 1) c1475t.values = true := by
  decide +kernel
noncomputable def c1475 : VerifiedNonhalting4 := ⟨c1475M,
  GhostNGram.check_neverHalts c1475M c1475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1475t_closed)⟩
noncomputable def c1476M : Machine 4 := unpackMachine4 5875357457
noncomputable def c1476tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdc3c4c3df0f4cfcf3f00fc00c0c30c3f00f1
noncomputable def c1476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f00f033f0cf3fcfff300cc3f3cfcc00f
noncomputable def c1476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1476tl c1476tr
noncomputable def c1476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1476t⟩
theorem c1476tl_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476tl.values = true := by
  decide +kernel
theorem c1476tr_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476tr.values = true := by
  decide +kernel
theorem c1476t_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1476tl c1476tr (by decide +kernel) c1476tl_closed c1476tr_closed
noncomputable def c1476 : VerifiedNonhalting4 := ⟨c1476M,
  GhostNGram.check_neverHalts c1476M c1476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1476t_closed)⟩
noncomputable def c1477M : Machine 4 := unpackMachine4 9013597457
noncomputable def c1477t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf33c8c3ef03c0f100c00fc0cc4c3d
noncomputable def c1477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1477t⟩
theorem c1477t_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477t.values = true := by
  decide +kernel
noncomputable def c1477 : VerifiedNonhalting4 := ⟨c1477M,
  GhostNGram.check_neverHalts c1477M c1477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1477t_closed)⟩
noncomputable def c1478M : Machine 4 := unpackMachine4 10291677457
noncomputable def c1478t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0c08c3e03c403003f0c3d
noncomputable def c1478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1478t⟩
theorem c1478t_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478t.values = true := by
  decide +kernel
noncomputable def c1478 : VerifiedNonhalting4 := ⟨c1478M,
  GhostNGram.check_neverHalts c1478M c1478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1478t_closed)⟩
noncomputable def c1479M : Machine 4 := unpackMachine4 10293277457
noncomputable def c1479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f7f3d33f7c3d3fc4c3d3cf4cf13ff00f133f003003c00fc0ff03f1
noncomputable def c1479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf333c3cffffbcfe3ff80cffcf833e3cf8c3efff4332f0f8cfe
noncomputable def c1479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1479tl c1479tr
noncomputable def c1479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1479t⟩
theorem c1479tl_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479tl.values = true := by
  decide +kernel
theorem c1479tr_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479tr.values = true := by
  decide +kernel
theorem c1479t_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1479tl c1479tr (by decide +kernel) c1479tl_closed c1479tr_closed
noncomputable def c1479 : VerifiedNonhalting4 := ⟨c1479M,
  GhostNGram.check_neverHalts c1479M c1479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1479t_closed)⟩
noncomputable def c1480M : Machine 4 := unpackMachine4 10293437457
noncomputable def c1480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff7cfd3ff7f3df0f4f3d33f43f13ff00f133f003003c00fc0ff0c3d
noncomputable def c1480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf333c3cffffbcfe3ff80cffcf833e3cf8c3e33c8ff2f0f8cfe
noncomputable def c1480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1480tl c1480tr
noncomputable def c1480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1480t⟩
theorem c1480tl_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480tl.values = true := by
  decide +kernel
theorem c1480tr_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480tr.values = true := by
  decide +kernel
theorem c1480t_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1480tl c1480tr (by decide +kernel) c1480tl_closed c1480tr_closed
noncomputable def c1480 : VerifiedNonhalting4 := ⟨c1480M,
  GhostNGram.check_neverHalts c1480M c1480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1480t_closed)⟩
noncomputable def c1481M : Machine 4 := unpackMachine4 11699357457
noncomputable def c1481t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30f830303c403003f0c3d
noncomputable def c1481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1481t⟩
theorem c1481t_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481t.values = true := by
  decide +kernel
noncomputable def c1481 : VerifiedNonhalting4 := ⟨c1481M,
  GhostNGram.check_neverHalts c1481M c1481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1481t_closed)⟩
noncomputable def c1482M : Machine 4 := unpackMachine4 12275357457
noncomputable def c1482tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3dfcf4c3d3ff00f1f0f4ff003f0f3000c0c3033c0cfc
noncomputable def c1482tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf0fcc30f033cf3e00cfffdf3f43fd30f8333
noncomputable def c1482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1482tl c1482tr
noncomputable def c1482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1482t⟩
theorem c1482tl_closed : every (GhostNGram.checkLocal c1482M c1482S 1) c1482tl.values = true := by
  decide +kernel
theorem c1482tr_closed : every (GhostNGram.checkLocal c1482M c1482S 1) c1482tr.values = true := by
  decide +kernel
theorem c1482t_closed : every (GhostNGram.checkLocal c1482M c1482S 1) c1482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1482tl c1482tr (by decide +kernel) c1482tl_closed c1482tr_closed
noncomputable def c1482 : VerifiedNonhalting4 := ⟨c1482M,
  GhostNGram.check_neverHalts c1482M c1482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1482t_closed)⟩
noncomputable def c1483M : Machine 4 := unpackMachine4 14132477457
noncomputable def c1483t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcc3ef0f7c0203ffc3103c7c3c00c0c3c03f0c3d
noncomputable def c1483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1483t⟩
theorem c1483t_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483t.values = true := by
  decide +kernel
noncomputable def c1483 : VerifiedNonhalting4 := ⟨c1483M,
  GhostNGram.check_neverHalts c1483M c1483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1483t_closed)⟩
noncomputable def c1484M : Machine 4 := unpackMachine4 14132637457
noncomputable def c1484t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fcc3ef0f7c02f0f80f1f3f3c3103f003030f3c3c33f0c3d
noncomputable def c1484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1484t⟩
theorem c1484t_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484t.values = true := by
  decide +kernel
noncomputable def c1484 : VerifiedNonhalting4 := ⟨c1484M,
  GhostNGram.check_neverHalts c1484M c1484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1484t_closed)⟩
noncomputable def c1485M : Machine 4 := unpackMachine4 14132797457
noncomputable def c1485tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f7cfcf0c40f1f0f00fc00c3c3030f0cfc
noncomputable def c1485tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3ff3f7c0230f80ff
noncomputable def c1485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1485tl c1485tr
noncomputable def c1485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1485t⟩
theorem c1485tl_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485tl.values = true := by
  decide +kernel
theorem c1485tr_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485tr.values = true := by
  decide +kernel
theorem c1485t_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1485tl c1485tr (by decide +kernel) c1485tl_closed c1485tr_closed
noncomputable def c1485 : VerifiedNonhalting4 := ⟨c1485M,
  GhostNGram.check_neverHalts c1485M c1485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1485t_closed)⟩
noncomputable def c1486M : Machine 4 := unpackMachine4 14133117457
noncomputable def c1486tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7cfcf0c40f1f0f00fc00c3c3030f0cfc
noncomputable def c1486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff30f80ff33f7cfdf0c8cff
noncomputable def c1486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1486tl c1486tr
noncomputable def c1486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1486t⟩
theorem c1486tl_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486tl.values = true := by
  decide +kernel
theorem c1486tr_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486tr.values = true := by
  decide +kernel
theorem c1486t_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1486tl c1486tr (by decide +kernel) c1486tl_closed c1486tr_closed
noncomputable def c1486 : VerifiedNonhalting4 := ⟨c1486M,
  GhostNGram.check_neverHalts c1486M c1486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1486t_closed)⟩
noncomputable def c1487M : Machine 4 := unpackMachine4 14134077457
noncomputable def c1487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7c3103c4c3d03f0cfc00c0c3cf0f3cfc
noncomputable def c1487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff3f7c3230f8cff
noncomputable def c1487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1487tl c1487tr
noncomputable def c1487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1487t⟩
theorem c1487tl_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487tl.values = true := by
  decide +kernel
theorem c1487tr_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487tr.values = true := by
  decide +kernel
theorem c1487t_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1487tl c1487tr (by decide +kernel) c1487tl_closed c1487tr_closed
noncomputable def c1487 : VerifiedNonhalting4 := ⟨c1487M,
  GhostNGram.check_neverHalts c1487M c1487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1487t_closed)⟩
noncomputable def c1488M : Machine 4 := unpackMachine4 14134237457
noncomputable def c1488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c4c3d3ff3ffcf0c4cfcf3f3c3c00c0c3c03f03fc
noncomputable def c1488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffccfef3fbc3233f7cfd30f80ff
noncomputable def c1488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1488tl c1488tr
noncomputable def c1488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1488t⟩
theorem c1488tl_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488tl.values = true := by
  decide +kernel
theorem c1488tr_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488tr.values = true := by
  decide +kernel
theorem c1488t_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1488tl c1488tr (by decide +kernel) c1488tl_closed c1488tr_closed
noncomputable def c1488 : VerifiedNonhalting4 := ⟨c1488M,
  GhostNGram.check_neverHalts c1488M c1488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1488t_closed)⟩
noncomputable def c1489M : Machine 4 := unpackMachine4 18419357457
noncomputable def c1489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fcc3d00c00fc03c4c3e
noncomputable def c1489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1489t⟩
theorem c1489t_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489t.values = true := by
  decide +kernel
noncomputable def c1489 : VerifiedNonhalting4 := ⟨c1489M,
  GhostNGram.check_neverHalts c1489M c1489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1489t_closed)⟩
noncomputable def c1490M : Machine 4 := unpackMachine4 18483357457
noncomputable def c1490t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fcc3d00c00fc03c4c3e
noncomputable def c1490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1490t⟩
theorem c1490t_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490t.values = true := by
  decide +kernel
noncomputable def c1490 : VerifiedNonhalting4 := ⟨c1490M,
  GhostNGram.check_neverHalts c1490M c1490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1490t_closed)⟩
noncomputable def c1491M : Machine 4 := unpackMachine4 18675357457
noncomputable def c1491tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f8cfdf3f40f100c3c3003f0c3d
noncomputable def c1491tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c1491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1491tl c1491tr
noncomputable def c1491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1491t⟩
theorem c1491tl_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491tl.values = true := by
  decide +kernel
theorem c1491tr_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491tr.values = true := by
  decide +kernel
theorem c1491t_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1491tl c1491tr (by decide +kernel) c1491tl_closed c1491tr_closed
noncomputable def c1491 : VerifiedNonhalting4 := ⟨c1491M,
  GhostNGram.check_neverHalts c1491M c1491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1491t_closed)⟩
noncomputable def c1492M : Machine 4 := unpackMachine4 19123357457
noncomputable def c1492tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8c3d33f7cfd3ff3ffc00c00fc0ff00f1
noncomputable def c1492tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff3fbc3330fccff
noncomputable def c1492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1492tl c1492tr
noncomputable def c1492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1492t⟩
theorem c1492tl_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492tl.values = true := by
  decide +kernel
theorem c1492tr_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492tr.values = true := by
  decide +kernel
theorem c1492t_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1492tl c1492tr (by decide +kernel) c1492tl_closed c1492tr_closed
noncomputable def c1492 : VerifiedNonhalting4 := ⟨c1492M,
  GhostNGram.check_neverHalts c1492M c1492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1492t_closed)⟩
noncomputable def c1493M : Machine 4 := unpackMachine4 23091517457
noncomputable def c1493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f08c3e03c403003f0c3d
noncomputable def c1493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1493t⟩
theorem c1493t_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493t.values = true := by
  decide +kernel
noncomputable def c1493 : VerifiedNonhalting4 := ⟨c1493M,
  GhostNGram.check_neverHalts c1493M c1493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1493t_closed)⟩
noncomputable def c1494M : Machine 4 := unpackMachine4 23093117457
noncomputable def c1494tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d33f40f10fc4c3d33f03fc00c03f003f0ffc
noncomputable def c1494tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffcffe03fccff30f8cfe3ff7ffd0fc83fe
noncomputable def c1494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1494tl c1494tr
noncomputable def c1494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1494t⟩
theorem c1494tl_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494tl.values = true := by
  decide +kernel
theorem c1494tr_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494tr.values = true := by
  decide +kernel
theorem c1494t_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1494tl c1494tr (by decide +kernel) c1494tl_closed c1494tr_closed
noncomputable def c1494 : VerifiedNonhalting4 := ⟨c1494M,
  GhostNGram.check_neverHalts c1494M c1494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1494t_closed)⟩
noncomputable def c1495M : Machine 4 := unpackMachine4 24435357457
noncomputable def c1495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30f83c303c403003f0c3d
noncomputable def c1495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1495t⟩
theorem c1495t_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495t.values = true := by
  decide +kernel
noncomputable def c1495 : VerifiedNonhalting4 := ⟨c1495M,
  GhostNGram.check_neverHalts c1495M c1495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1495t_closed)⟩
noncomputable def c1496M : Machine 4 := unpackMachine4 25075357457
noncomputable def c1496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff0fcfffd30f80fff0f40f130f4cfc00c00fc3ff3cfd
noncomputable def c1496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1496t⟩
theorem c1496t_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496t.values = true := by
  decide +kernel
noncomputable def c1496 : VerifiedNonhalting4 := ⟨c1496M,
  GhostNGram.check_neverHalts c1496M c1496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1496t_closed)⟩
noncomputable def c1497M : Machine 4 := unpackMachine4 2612373497
noncomputable def c1497tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303c40cf1300c40cfc333f000f1003f03330cccc33030000c0303000cc0c0fc
noncomputable def c1497tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3f330f0c03c333ecccfb300f0c0f8cccdcc008c0cd3003400cd03337303e
noncomputable def c1497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c1497tl c1497tr
noncomputable def c1497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1497t⟩
theorem c1497tl_closed : every (GhostNGram.checkLocal c1497M c1497S 2) c1497tl.values = true := by
  decide +kernel
theorem c1497tr_closed : every (GhostNGram.checkLocal c1497M c1497S 2) c1497tr.values = true := by
  decide +kernel
theorem c1497t_closed : every (GhostNGram.checkLocal c1497M c1497S 2) c1497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c1497tl c1497tr (by decide +kernel) c1497tl_closed c1497tr_closed
noncomputable def c1497 : VerifiedNonhalting4 := ⟨c1497M,
  GhostNGram.check_neverHalts c1497M c1497S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1497t_closed)⟩
noncomputable def c1498M : Machine 4 := unpackMachine4 2612493497
noncomputable def c1498tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc70f10fc70313ff3ffc03c43fc03f30fc33c003003c30f0f3c33fc
noncomputable def c1498tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf303cccf33fb03e30fbcfe3008fcdff343cdffc700dcf3403e
noncomputable def c1498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1498tl c1498tr
noncomputable def c1498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1498t⟩
theorem c1498tl_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498tl.values = true := by
  decide +kernel
theorem c1498tr_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498tr.values = true := by
  decide +kernel
theorem c1498t_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1498tl c1498tr (by decide +kernel) c1498tl_closed c1498tr_closed
noncomputable def c1498 : VerifiedNonhalting4 := ⟨c1498M,
  GhostNGram.check_neverHalts c1498M c1498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1498t_closed)⟩
noncomputable def c1499M : Machine 4 := unpackMachine4 2612533497
noncomputable def c1499tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcccc003300ccc03c30000c03030cc0c33c30
noncomputable def c1499tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303f33cf0003f330f00fcc33f300c3c03cf0
noncomputable def c1499tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3888) c1499tlll c1499tllr
noncomputable def c1499tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303c4cf31003c4cc31333f0c3fc300c4c331
noncomputable def c1499tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30334cf0d00334cc0d333c4c3f130034c30d
noncomputable def c1499tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c1499tlrl c1499tlrr
noncomputable def c1499tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3324) c1499tll c1499tlr
noncomputable def c1499trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc30b3302cfc0b30023333403cd30f373c02
noncomputable def c1499trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cf83c3ecf0fb303eccf08c03e0c0f8cc3e
noncomputable def c1499trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212162) c1499trll c1499trlr
noncomputable def c1499trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf33f3f0fcc33f330fcf03c330f0fc3f300fcf3f8300fcfcfb333e33cf83f3ecc3f83c0f
noncomputable def c1499tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c1499trl c1499trr
noncomputable def c1499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1499tl c1499tr
noncomputable def c1499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1499t⟩
theorem c1499tlll_closed : every (GhostNGram.checkLocal c1499M c1499S 2) c1499tlll.values = true := by
  decide +kernel
theorem c1499tllr_closed : every (GhostNGram.checkLocal c1499M c1499S 2) c1499tllr.values = true := by
  decide +kernel
theorem c1499tll_closed : every (GhostNGram.checkLocal c1499M c1499S 2) c1499tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3888) c1499tlll c1499tllr (by decide +kernel) c1499tlll_closed c1499tllr_closed
theorem c1499tlrl_closed : every (GhostNGram.checkLocal c1499M c1499S 2) c1499tlrl.values = true := by
  decide +kernel
theorem c1499tlrr_closed : every (GhostNGram.checkLocal c1499M c1499S 2) c1499tlrr.values = true := by
  decide +kernel
theorem c1499tlr_closed : every (GhostNGram.checkLocal c1499M c1499S 2) c1499tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c1499tlrl c1499tlrr (by decide +kernel) c1499tlrl_closed c1499tlrr_closed
theorem c1499tl_closed : every (GhostNGram.checkLocal c1499M c1499S 2) c1499tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3324) c1499tll c1499tlr (by decide +kernel) c1499tll_closed c1499tlr_closed
theorem c1499trll_closed : every (GhostNGram.checkLocal c1499M c1499S 2) c1499trll.values = true := by
  decide +kernel
theorem c1499trlr_closed : every (GhostNGram.checkLocal c1499M c1499S 2) c1499trlr.values = true := by
  decide +kernel
theorem c1499trl_closed : every (GhostNGram.checkLocal c1499M c1499S 2) c1499trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212162) c1499trll c1499trlr (by decide +kernel) c1499trll_closed c1499trlr_closed
theorem c1499trr_closed : every (GhostNGram.checkLocal c1499M c1499S 2) c1499trr.values = true := by
  decide +kernel
theorem c1499tr_closed : every (GhostNGram.checkLocal c1499M c1499S 2) c1499tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c1499trl c1499trr (by decide +kernel) c1499trl_closed c1499trr_closed
theorem c1499t_closed : every (GhostNGram.checkLocal c1499M c1499S 2) c1499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1499tl c1499tr (by decide +kernel) c1499tl_closed c1499tr_closed
noncomputable def c1499 : VerifiedNonhalting4 := ⟨c1499M,
  GhostNGram.check_neverHalts c1499M c1499S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1499t_closed)⟩
noncomputable def c1500M : Machine 4 := unpackMachine4 2612573497
noncomputable def c1500tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c031003c4f0fcfc3f0c031fc3c000fc000c030f03c3c030fc
noncomputable def c1500tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc03c303e0c03cf00fcc008c03e0cff4f3fdfcff7c03e
noncomputable def c1500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1500tl c1500tr
noncomputable def c1500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c1500t⟩
theorem c1500tl_closed : every (GhostNGram.checkLocal c1500M c1500S 2) c1500tl.values = true := by
  decide +kernel
theorem c1500tr_closed : every (GhostNGram.checkLocal c1500M c1500S 2) c1500tr.values = true := by
  decide +kernel
theorem c1500t_closed : every (GhostNGram.checkLocal c1500M c1500S 2) c1500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1500tl c1500tr (by decide +kernel) c1500tl_closed c1500tr_closed
noncomputable def c1500 : VerifiedNonhalting4 := ⟨c1500M,
  GhostNGram.check_neverHalts c1500M c1500S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1500t_closed)⟩
noncomputable def c1501M : Machine 4 := unpackMachine4 2612989497
noncomputable def c1501tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc00fc0fc33f03fc30f033c3c3000c0c3003c3cf0
noncomputable def c1501tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc700d0fc73f13fc703103c4ffc0ff33fcfff30f1
noncomputable def c1501tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1501tll c1501tlr
noncomputable def c1501trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f8c3e00c8c3200fb3cd3f37ccdc334ccd0f37fcd
noncomputable def c1501trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf303cccff33f3fe3ffbcfec3f8cfe0ffbffe
noncomputable def c1501tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1501trl c1501trr
noncomputable def c1501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1501tl c1501tr
noncomputable def c1501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1501t⟩
theorem c1501tll_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501tll.values = true := by
  decide +kernel
theorem c1501tlr_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501tlr.values = true := by
  decide +kernel
theorem c1501tl_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1501tll c1501tlr (by decide +kernel) c1501tll_closed c1501tlr_closed
theorem c1501trl_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501trl.values = true := by
  decide +kernel
theorem c1501trr_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501trr.values = true := by
  decide +kernel
theorem c1501tr_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1501trl c1501trr (by decide +kernel) c1501trl_closed c1501trr_closed
theorem c1501t_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1501tl c1501tr (by decide +kernel) c1501tl_closed c1501tr_closed
noncomputable def c1501 : VerifiedNonhalting4 := ⟨c1501M,
  GhostNGram.check_neverHalts c1501M c1501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1501t_closed)⟩
noncomputable def c1502M : Machine 4 := unpackMachine4 2613021497
noncomputable def c1502tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x598e318d0016748d22e1b9980038d0016601c63400598e348b800000000602c53800018000000025a50059c6348b8
noncomputable def c1502tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x118d1c54000468e281036c01d1c540000003281016748c6340059c6918d0036c0000a0400051ca281
noncomputable def c1502tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24098576592) c1502tll c1502tlr
noncomputable def c1502trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1a3a3b364002d231a4d000b1a469340028e31a4d6d8a000e874000468e535037201c6934002c631a4d
noncomputable def c1502trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1a0002c9c002c6349ba000b48d26e80dc80749ba6d8a0000e08002800048e000b1a3a6a80028e349ba
noncomputable def c1502tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1759725413) c1502trl c1502trr
noncomputable def c1502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 86198037) c1502tl c1502tr
noncomputable def c1502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xa46918d071a00748d2348c63188e3100e31a380018000), (unpackWindows 6 3 5 0xdc81b6001adb140028000), c1502t⟩
theorem c1502tll_closed : every (GhostNGram.checkLocal c1502M c1502S 2) c1502tll.values = true := by
  decide +kernel
theorem c1502tlr_closed : every (GhostNGram.checkLocal c1502M c1502S 2) c1502tlr.values = true := by
  decide +kernel
theorem c1502tl_closed : every (GhostNGram.checkLocal c1502M c1502S 2) c1502tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24098576592) c1502tll c1502tlr (by decide +kernel) c1502tll_closed c1502tlr_closed
theorem c1502trl_closed : every (GhostNGram.checkLocal c1502M c1502S 2) c1502trl.values = true := by
  decide +kernel
theorem c1502trr_closed : every (GhostNGram.checkLocal c1502M c1502S 2) c1502trr.values = true := by
  decide +kernel
theorem c1502tr_closed : every (GhostNGram.checkLocal c1502M c1502S 2) c1502tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1759725413) c1502trl c1502trr (by decide +kernel) c1502trl_closed c1502trr_closed
theorem c1502t_closed : every (GhostNGram.checkLocal c1502M c1502S 2) c1502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 86198037) c1502tl c1502tr (by decide +kernel) c1502tl_closed c1502tr_closed
noncomputable def c1502 : VerifiedNonhalting4 := ⟨c1502M,
  GhostNGram.check_neverHalts c1502M c1502S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1502t_closed)⟩
noncomputable def c1503M : Machine 4 := unpackMachine4 2613029497
noncomputable def c1503tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff03ffc33cf00cfc0f3f03fcc00cf0000c0f0303ccc03cf0
noncomputable def c1503tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf334cf0d0c33730cd00fc4c00d00ff0c031003c4c30d
noncomputable def c1503tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c1503tll c1503tlr
noncomputable def c1503trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf320fccb30320f0cb3c320ff373fcd00f34c3cd03f343032
noncomputable def c1503trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33c3cfe0c03c30cf03cf8cf3e0c0f8033e30cf830fe
noncomputable def c1503tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212786) c1503trl c1503trr
noncomputable def c1503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212173) c1503tl c1503tr
noncomputable def c1503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1503t⟩
theorem c1503tll_closed : every (GhostNGram.checkLocal c1503M c1503S 2) c1503tll.values = true := by
  decide +kernel
theorem c1503tlr_closed : every (GhostNGram.checkLocal c1503M c1503S 2) c1503tlr.values = true := by
  decide +kernel
theorem c1503tl_closed : every (GhostNGram.checkLocal c1503M c1503S 2) c1503tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c1503tll c1503tlr (by decide +kernel) c1503tll_closed c1503tlr_closed
theorem c1503trl_closed : every (GhostNGram.checkLocal c1503M c1503S 2) c1503trl.values = true := by
  decide +kernel
theorem c1503trr_closed : every (GhostNGram.checkLocal c1503M c1503S 2) c1503trr.values = true := by
  decide +kernel
theorem c1503tr_closed : every (GhostNGram.checkLocal c1503M c1503S 2) c1503tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212786) c1503trl c1503trr (by decide +kernel) c1503trl_closed c1503trr_closed
theorem c1503t_closed : every (GhostNGram.checkLocal c1503M c1503S 2) c1503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212173) c1503tl c1503tr (by decide +kernel) c1503tl_closed c1503tr_closed
noncomputable def c1503 : VerifiedNonhalting4 := ⟨c1503M,
  GhostNGram.check_neverHalts c1503M c1503S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1503t_closed)⟩
noncomputable def c1504M : Machine 4 := unpackMachine4 2613037497
noncomputable def c1504t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fcc3cc3e3334c32303f03103c40fc00c3c30c3f30f1
noncomputable def c1504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1504t⟩
theorem c1504t_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504t.values = true := by
  decide +kernel
noncomputable def c1504 : VerifiedNonhalting4 := ⟨c1504M,
  GhostNGram.check_neverHalts c1504M c1504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1504t_closed)⟩
noncomputable def c1505M : Machine 4 := unpackMachine4 2613093497
noncomputable def c1505tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f0ff0ffc00fcf3c03f000c3c3033c33f0
noncomputable def c1505tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc7031cff0ffcfff00f1
noncomputable def c1505tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1505tll c1505tlr
noncomputable def c1505trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32cff4ffdfff7cfdc0f70fd33f43fd
noncomputable def c1505trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3fffe33fbcfe3ff8c0f
noncomputable def c1505tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1505trl c1505trr
noncomputable def c1505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1505tl c1505tr
noncomputable def c1505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1505t⟩
theorem c1505tll_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505tll.values = true := by
  decide +kernel
theorem c1505tlr_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505tlr.values = true := by
  decide +kernel
theorem c1505tl_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1505tll c1505tlr (by decide +kernel) c1505tll_closed c1505tlr_closed
theorem c1505trl_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505trl.values = true := by
  decide +kernel
theorem c1505trr_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505trr.values = true := by
  decide +kernel
theorem c1505tr_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1505trl c1505trr (by decide +kernel) c1505trl_closed c1505trr_closed
theorem c1505t_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1505tl c1505tr (by decide +kernel) c1505tl_closed c1505tr_closed
noncomputable def c1505 : VerifiedNonhalting4 := ⟨c1505M,
  GhostNGram.check_neverHalts c1505M c1505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1505t_closed)⟩
noncomputable def c1506M : Machine 4 := unpackMachine4 2613101497
noncomputable def c1506tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff03fccff0ffcc3f0cfc00c3c3003f3cfc
noncomputable def c1506tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303dcfc4ff1ffc7cf103c70f133c43f1
noncomputable def c1506tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1506tll c1506tlr
noncomputable def c1506trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3efff4c3230fb3fd33f7cfd0ff4ffd
noncomputable def c1506trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cc0ff3f8ffefffbc0f
noncomputable def c1506tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1506trl c1506trr
noncomputable def c1506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1506tl c1506tr
noncomputable def c1506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1506t⟩
theorem c1506tll_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506tll.values = true := by
  decide +kernel
theorem c1506tlr_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506tlr.values = true := by
  decide +kernel
theorem c1506tl_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1506tll c1506tlr (by decide +kernel) c1506tll_closed c1506tlr_closed
theorem c1506trl_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506trl.values = true := by
  decide +kernel
theorem c1506trr_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506trr.values = true := by
  decide +kernel
theorem c1506tr_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1506trl c1506trr (by decide +kernel) c1506trl_closed c1506trr_closed
theorem c1506t_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1506tl c1506tr (by decide +kernel) c1506tl_closed c1506tr_closed
noncomputable def c1506 : VerifiedNonhalting4 := ⟨c1506M,
  GhostNGram.check_neverHalts c1506M c1506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1506t_closed)⟩
noncomputable def c1507M : Machine 4 := unpackMachine4 3125445497
noncomputable def c1507t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc3230fbc03c0c40f100c00fcc3f30f1
noncomputable def c1507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1507t⟩
theorem c1507t_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507t.values = true := by
  decide +kernel
noncomputable def c1507 : VerifiedNonhalting4 := ⟨c1507M,
  GhostNGram.check_neverHalts c1507M c1507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1507t_closed)⟩
noncomputable def c1508M : Machine 4 := unpackMachine4 2613973497
noncomputable def c1508tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303c40cf1333f0c031003c400fc303f03330000c00330cccc00cfc
noncomputable def c1508tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3f330fcccf8300fcc03c303ecc0f8cccd303340ccdcc0c8333e
noncomputable def c1508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c1508tl c1508tr
noncomputable def c1508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1508t⟩
theorem c1508tl_closed : every (GhostNGram.checkLocal c1508M c1508S 2) c1508tl.values = true := by
  decide +kernel
theorem c1508tr_closed : every (GhostNGram.checkLocal c1508M c1508S 2) c1508tr.values = true := by
  decide +kernel
theorem c1508t_closed : every (GhostNGram.checkLocal c1508M c1508S 2) c1508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c1508tl c1508tr (by decide +kernel) c1508tl_closed c1508tr_closed
noncomputable def c1508 : VerifiedNonhalting4 := ⟨c1508M,
  GhostNGram.check_neverHalts c1508M c1508S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1508t_closed)⟩
noncomputable def c1509M : Machine 4 := unpackMachine4 2614093497
noncomputable def c1509tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c700f100ff303fc300c400fcc03f033f0000c30030ccfc0c0fc
noncomputable def c1509tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3300f0c33f303e303f8300f33f373032300340fcdc3f34303e
noncomputable def c1509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c1509tl c1509tr
noncomputable def c1509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1509t⟩
theorem c1509tl_closed : every (GhostNGram.checkLocal c1509M c1509S 2) c1509tl.values = true := by
  decide +kernel
theorem c1509tr_closed : every (GhostNGram.checkLocal c1509M c1509S 2) c1509tr.values = true := by
  decide +kernel
theorem c1509t_closed : every (GhostNGram.checkLocal c1509M c1509S 2) c1509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c1509tl c1509tr (by decide +kernel) c1509tl_closed c1509tr_closed
noncomputable def c1509 : VerifiedNonhalting4 := ⟨c1509M,
  GhostNGram.check_neverHalts c1509M c1509S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1509t_closed)⟩
noncomputable def c1510M : Machine 4 := unpackMachine4 2614117497
noncomputable def c1510tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfff0cffcf3ff00ffc003f300fcc3ff0f3f00cfc333f030fc0003000fc303f0f0fc3f3f0
noncomputable def c1510tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcd3ffc7fff10ffc4cff1f3fc73ff103fc400f1c03c400313fff3fffc300c70ff1
noncomputable def c1510tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212988) c1510tll c1510tlr
noncomputable def c1510trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303f800fec03fb3032fff3430320c0fb3fcdf3f343fcdc3f34c0cdf03340fcd33f34ffcd
noncomputable def c1510trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3cfccf3cf3cff0f3f03cf30f3c33cf0c03c000fc003cf3fe0cffb33fefcff803cf
noncomputable def c1510tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246014) c1510trl c1510trr
noncomputable def c1510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196813) c1510tl c1510tr
noncomputable def c1510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1510t⟩
theorem c1510tll_closed : every (GhostNGram.checkLocal c1510M c1510S 2) c1510tll.values = true := by
  decide +kernel
theorem c1510tlr_closed : every (GhostNGram.checkLocal c1510M c1510S 2) c1510tlr.values = true := by
  decide +kernel
theorem c1510tl_closed : every (GhostNGram.checkLocal c1510M c1510S 2) c1510tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212988) c1510tll c1510tlr (by decide +kernel) c1510tll_closed c1510tlr_closed
theorem c1510trl_closed : every (GhostNGram.checkLocal c1510M c1510S 2) c1510trl.values = true := by
  decide +kernel
theorem c1510trr_closed : every (GhostNGram.checkLocal c1510M c1510S 2) c1510trr.values = true := by
  decide +kernel
theorem c1510tr_closed : every (GhostNGram.checkLocal c1510M c1510S 2) c1510tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246014) c1510trl c1510trr (by decide +kernel) c1510trl_closed c1510trr_closed
theorem c1510t_closed : every (GhostNGram.checkLocal c1510M c1510S 2) c1510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196813) c1510tl c1510tr (by decide +kernel) c1510tl_closed c1510tr_closed
noncomputable def c1510 : VerifiedNonhalting4 := ⟨c1510M,
  GhostNGram.check_neverHalts c1510M c1510S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1510t_closed)⟩
noncomputable def c1511M : Machine 4 := unpackMachine4 2614133497
noncomputable def c1511tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3000cc03330cccc03c30000c03030cc0c33c30
noncomputable def c1511tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccfc003f0c0fc033f03ff0cfcc033f0ccfc33ff0
noncomputable def c1511tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16176) c1511tlll c1511tllr
noncomputable def c1511tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf1003c4c0f1033c4c33133ff0c031330c4cf31
noncomputable def c1511tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccd00334c0cd03334c30d33fc4c00d33034cf0d
noncomputable def c1511tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c1511tlrl c1511tlrr
noncomputable def c1511tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50172) c1511tll c1511tlr
noncomputable def c1511trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f2cfccb30f2cf3cb3c3203f34cfcdcc0cb3332
noncomputable def c1511trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fecccf83f3ecfcfb3c3e0c0fb303e0f0f8333e
noncomputable def c1511trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212978) c1511trll c1511trlr
noncomputable def c1511trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fcfff8300fcc03f33fe333fb3cfe30ff8cffe
noncomputable def c1511trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff3f3ccfccf3f3f0f0cc3f330f0fc3f30cf
noncomputable def c1511trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211983) c1511trrl c1511trrr
noncomputable def c1511tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209150) c1511trl c1511trr
noncomputable def c1511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c1511tl c1511tr
noncomputable def c1511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1511t⟩
theorem c1511tlll_closed : every (GhostNGram.checkLocal c1511M c1511S 2) c1511tlll.values = true := by
  decide +kernel
theorem c1511tllr_closed : every (GhostNGram.checkLocal c1511M c1511S 2) c1511tllr.values = true := by
  decide +kernel
theorem c1511tll_closed : every (GhostNGram.checkLocal c1511M c1511S 2) c1511tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16176) c1511tlll c1511tllr (by decide +kernel) c1511tlll_closed c1511tllr_closed
theorem c1511tlrl_closed : every (GhostNGram.checkLocal c1511M c1511S 2) c1511tlrl.values = true := by
  decide +kernel
theorem c1511tlrr_closed : every (GhostNGram.checkLocal c1511M c1511S 2) c1511tlrr.values = true := by
  decide +kernel
theorem c1511tlr_closed : every (GhostNGram.checkLocal c1511M c1511S 2) c1511tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c1511tlrl c1511tlrr (by decide +kernel) c1511tlrl_closed c1511tlrr_closed
theorem c1511tl_closed : every (GhostNGram.checkLocal c1511M c1511S 2) c1511tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50172) c1511tll c1511tlr (by decide +kernel) c1511tll_closed c1511tlr_closed
theorem c1511trll_closed : every (GhostNGram.checkLocal c1511M c1511S 2) c1511trll.values = true := by
  decide +kernel
theorem c1511trlr_closed : every (GhostNGram.checkLocal c1511M c1511S 2) c1511trlr.values = true := by
  decide +kernel
theorem c1511trl_closed : every (GhostNGram.checkLocal c1511M c1511S 2) c1511trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212978) c1511trll c1511trlr (by decide +kernel) c1511trll_closed c1511trlr_closed
theorem c1511trrl_closed : every (GhostNGram.checkLocal c1511M c1511S 2) c1511trrl.values = true := by
  decide +kernel
theorem c1511trrr_closed : every (GhostNGram.checkLocal c1511M c1511S 2) c1511trrr.values = true := by
  decide +kernel
theorem c1511trr_closed : every (GhostNGram.checkLocal c1511M c1511S 2) c1511trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211983) c1511trrl c1511trrr (by decide +kernel) c1511trrl_closed c1511trrr_closed
theorem c1511tr_closed : every (GhostNGram.checkLocal c1511M c1511S 2) c1511tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209150) c1511trl c1511trr (by decide +kernel) c1511trl_closed c1511trr_closed
theorem c1511t_closed : every (GhostNGram.checkLocal c1511M c1511S 2) c1511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c1511tl c1511tr (by decide +kernel) c1511tl_closed c1511tr_closed
noncomputable def c1511 : VerifiedNonhalting4 := ⟨c1511M,
  GhostNGram.check_neverHalts c1511M c1511S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1511t_closed)⟩
noncomputable def c1512M : Machine 4 := unpackMachine4 2614197497
noncomputable def c1512t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccf3f300f0cf3cc0fecc0c8303e0c03c0ffd003c4c0fd003f000300cfc333f0300c4cffd
noncomputable def c1512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1512t⟩
theorem c1512t_closed : every (GhostNGram.checkLocal c1512M c1512S 2) c1512t.values = true := by
  decide +kernel
noncomputable def c1512 : VerifiedNonhalting4 := ⟨c1512M,
  GhostNGram.check_neverHalts c1512M c1512S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1512t_closed)⟩
noncomputable def c1513M : Machine 4 := unpackMachine4 2614293497
noncomputable def c1513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1f3f303103c70fc00c303003f0cfc
noncomputable def c1513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf303fc0f033cc3ef3c400d30cbc3e
noncomputable def c1513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1513tl c1513tr
noncomputable def c1513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1513t⟩
theorem c1513tl_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513tl.values = true := by
  decide +kernel
theorem c1513tr_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513tr.values = true := by
  decide +kernel
theorem c1513t_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1513tl c1513tr (by decide +kernel) c1513tl_closed c1513tr_closed
noncomputable def c1513 : VerifiedNonhalting4 := ⟨c1513M,
  GhostNGram.check_neverHalts c1513M c1513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1513t_closed)⟩
noncomputable def c1514M : Machine 4 := unpackMachine4 4275845497
noncomputable def c1514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c003303cc3ef3c7002f0fb0f1f3f00f1c3f0030c0c00fc33f0cf1
noncomputable def c1514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1514t⟩
theorem c1514t_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514t.values = true := by
  decide +kernel
noncomputable def c1514 : VerifiedNonhalting4 := ⟨c1514M,
  GhostNGram.check_neverHalts c1514M c1514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1514t_closed)⟩
noncomputable def c1515M : Machine 4 := unpackMachine4 3892213497
noncomputable def c1515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f30fb302c308f3e03340fc03c433000c0c303cc3002
noncomputable def c1515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1515t⟩
theorem c1515t_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515t.values = true := by
  decide +kernel
noncomputable def c1515 : VerifiedNonhalting4 := ⟨c1515M,
  GhostNGram.check_neverHalts c1515M c1515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1515t_closed)⟩
noncomputable def c1516M : Machine 4 := unpackMachine4 3892229497
noncomputable def c1516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f30fb302c308f3ec0080f10334f3000c0c3003f0302
noncomputable def c1516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1516t⟩
theorem c1516t_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516t.values = true := by
  decide +kernel
noncomputable def c1516 : VerifiedNonhalting4 := ⟨c1516M,
  GhostNGram.check_neverHalts c1516M c1516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1516t_closed)⟩
noncomputable def c1517M : Machine 4 := unpackMachine4 3892309497
noncomputable def c1517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3cf3e303f3c2c3083c230fb00203c40fd3cc003030c033003f3302
noncomputable def c1517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1517t⟩
theorem c1517t_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517t.values = true := by
  decide +kernel
noncomputable def c1517 : VerifiedNonhalting4 := ⟨c1517M,
  GhostNGram.check_neverHalts c1517M c1517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1517t_closed)⟩
noncomputable def c1518M : Machine 4 := unpackMachine4 3892493497
noncomputable def c1518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333ccfe303f03e300803e30f83cd03c43f103f003003c0cf00ff3002
noncomputable def c1518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1518t⟩
theorem c1518t_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518t.values = true := by
  decide +kernel
noncomputable def c1518 : VerifiedNonhalting4 := ⟨c1518M,
  GhostNGram.check_neverHalts c1518M c1518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1518t_closed)⟩
noncomputable def c1519M : Machine 4 := unpackMachine4 3892533497
noncomputable def c1519tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc08f02c0083f10f34c020ff0ff003f00f000c033033c00f1
noncomputable def c1519tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf303f3fe3ff8f0fc3fb33e3cfb03ecf0803e30f8cfe
noncomputable def c1519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c1519tl c1519tr
noncomputable def c1519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1519t⟩
theorem c1519tl_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519tl.values = true := by
  decide +kernel
theorem c1519tr_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519tr.values = true := by
  decide +kernel
theorem c1519t_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c1519tl c1519tr (by decide +kernel) c1519tl_closed c1519tr_closed
noncomputable def c1519 : VerifiedNonhalting4 := ⟨c1519M,
  GhostNGram.check_neverHalts c1519M c1519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1519t_closed)⟩
noncomputable def c1520M : Machine 4 := unpackMachine4 3892573497
noncomputable def c1520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff4ffd0ff00f10fc40fc33f0cf000c00f0f3c3cfc
noncomputable def c1520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0f333fc3e33f8c0f00fb03ec008c02f008c3e
noncomputable def c1520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1520tl c1520tr
noncomputable def c1520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1520t⟩
theorem c1520tl_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520tl.values = true := by
  decide +kernel
theorem c1520tr_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520tr.values = true := by
  decide +kernel
theorem c1520t_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1520tl c1520tr (by decide +kernel) c1520tl_closed c1520tr_closed
noncomputable def c1520 : VerifiedNonhalting4 := ⟨c1520M,
  GhostNGram.check_neverHalts c1520M c1520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1520t_closed)⟩
noncomputable def c1521M : Machine 4 := unpackMachine4 4276645497
noncomputable def c1521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc3e300c0f100c003c03f3002
noncomputable def c1521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1521t⟩
theorem c1521t_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521t.values = true := by
  decide +kernel
noncomputable def c1521 : VerifiedNonhalting4 := ⟨c1521M,
  GhostNGram.check_neverHalts c1521M c1521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1521t_closed)⟩
noncomputable def c1522M : Machine 4 := unpackMachine4 4916645497
noncomputable def c1522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f30f8c3303c403003f3002
noncomputable def c1522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1522t⟩
theorem c1522t_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522t.values = true := by
  decide +kernel
noncomputable def c1522 : VerifiedNonhalting4 := ⟨c1522M,
  GhostNGram.check_neverHalts c1522M c1522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1522t_closed)⟩
noncomputable def c1523M : Machine 4 := unpackMachine4 3892989497
noncomputable def c1523tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff003f03f0cfc0ff0c3c0cf000c0c3003c3cf0
noncomputable def c1523tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1fff00f10ff33fc3ff30f1
noncomputable def c1523tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1523tll c1523tlr
noncomputable def c1523trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfec3f803ec0f8c3e3f37fcdc3343cdcf37032
noncomputable def c1523trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcf3ffbffef3f83fecff8c0f
noncomputable def c1523tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1523trl c1523trr
noncomputable def c1523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1523tl c1523tr
noncomputable def c1523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1523t⟩
theorem c1523tll_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523tll.values = true := by
  decide +kernel
theorem c1523tlr_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523tlr.values = true := by
  decide +kernel
theorem c1523tl_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1523tll c1523tlr (by decide +kernel) c1523tll_closed c1523tlr_closed
theorem c1523trl_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523trl.values = true := by
  decide +kernel
theorem c1523trr_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523trr.values = true := by
  decide +kernel
theorem c1523tr_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1523trl c1523trr (by decide +kernel) c1523trl_closed c1523trr_closed
theorem c1523t_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1523tl c1523tr (by decide +kernel) c1523tl_closed c1523tr_closed
noncomputable def c1523 : VerifiedNonhalting4 := ⟨c1523M,
  GhostNGram.check_neverHalts c1523M c1523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1523t_closed)⟩
noncomputable def c1524M : Machine 4 := unpackMachine4 3893029497
noncomputable def c1524tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc4c0cd00ff03ff0003f000f13f3c00cf00f3c030f0000c330303c3c033f0
noncomputable def c1524tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33c3ccf0f3f8cf3e0c3f8300f0c0f80f32300f8c0320cf340fcd0ccc80f3e
noncomputable def c1524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1524tl c1524tr
noncomputable def c1524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1524t⟩
theorem c1524tl_closed : every (GhostNGram.checkLocal c1524M c1524S 2) c1524tl.values = true := by
  decide +kernel
theorem c1524tr_closed : every (GhostNGram.checkLocal c1524M c1524S 2) c1524tr.values = true := by
  decide +kernel
theorem c1524t_closed : every (GhostNGram.checkLocal c1524M c1524S 2) c1524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1524tl c1524tr (by decide +kernel) c1524tl_closed c1524tr_closed
noncomputable def c1524 : VerifiedNonhalting4 := ⟨c1524M,
  GhostNGram.check_neverHalts c1524M c1524S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1524t_closed)⟩
noncomputable def c1525M : Machine 4 := unpackMachine4 3893093497
noncomputable def c1525tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f0ff0ffc00fcf3c03f000c0c3033c33f0
noncomputable def c1525tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f1cff0ffcfff30f1
noncomputable def c1525tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1525tll c1525tlr
noncomputable def c1525trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fec0cb03e30f8ffdc3f43fdcff7ffd
noncomputable def c1525trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3fffef3fb3fe3ff8c0f
noncomputable def c1525tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1525trl c1525trr
noncomputable def c1525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1525tl c1525tr
noncomputable def c1525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1525t⟩
theorem c1525tll_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tll.values = true := by
  decide +kernel
theorem c1525tlr_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tlr.values = true := by
  decide +kernel
theorem c1525tl_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1525tll c1525tlr (by decide +kernel) c1525tll_closed c1525tlr_closed
theorem c1525trl_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525trl.values = true := by
  decide +kernel
theorem c1525trr_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525trr.values = true := by
  decide +kernel
theorem c1525tr_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1525trl c1525trr (by decide +kernel) c1525trl_closed c1525trr_closed
theorem c1525t_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1525tl c1525tr (by decide +kernel) c1525tl_closed c1525tr_closed
noncomputable def c1525 : VerifiedNonhalting4 := ⟨c1525M,
  GhostNGram.check_neverHalts c1525M c1525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1525t_closed)⟩
noncomputable def c1526M : Machine 4 := unpackMachine4 3893101497
noncomputable def c1526tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcffc00fcc3f3cf000c0c3033c0ff0
noncomputable def c1526tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdcfc4ff1ffc70f13ff3ffc03c43f1
noncomputable def c1526tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1526tll c1526tlr
noncomputable def c1526trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfec0f8c3ec3fbffd0ff73fd3ff7032
noncomputable def c1526trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3cc0fcff8ffefff8ccf
noncomputable def c1526tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1526trl c1526trr
noncomputable def c1526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1526tl c1526tr
noncomputable def c1526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1526t⟩
theorem c1526tll_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526tll.values = true := by
  decide +kernel
theorem c1526tlr_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526tlr.values = true := by
  decide +kernel
theorem c1526tl_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1526tll c1526tlr (by decide +kernel) c1526tll_closed c1526tlr_closed
theorem c1526trl_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526trl.values = true := by
  decide +kernel
theorem c1526trr_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526trr.values = true := by
  decide +kernel
theorem c1526tr_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1526trl c1526trr (by decide +kernel) c1526trl_closed c1526trr_closed
theorem c1526t_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1526tl c1526tr (by decide +kernel) c1526tl_closed c1526tr_closed
noncomputable def c1526 : VerifiedNonhalting4 := ⟨c1526M,
  GhostNGram.check_neverHalts c1526M c1526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1526t_closed)⟩
noncomputable def c1527M : Machine 4 := unpackMachine4 3893109497
noncomputable def c1527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdf3f00f1c3c70fc00c0c3003f0cfc
noncomputable def c1527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc3e303cff2c0c83f2cfcbff2
noncomputable def c1527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1527tl c1527tr
noncomputable def c1527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1527t⟩
theorem c1527tl_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527tl.values = true := by
  decide +kernel
theorem c1527tr_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527tr.values = true := by
  decide +kernel
theorem c1527t_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1527tl c1527tr (by decide +kernel) c1527tl_closed c1527tr_closed
noncomputable def c1527 : VerifiedNonhalting4 := ⟨c1527M,
  GhostNGram.check_neverHalts c1527M c1527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1527t_closed)⟩
noncomputable def c1528M : Machine 4 := unpackMachine4 3893773497
noncomputable def c1528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f03230f80f100c0cf003f03cd
noncomputable def c1528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1528t⟩
theorem c1528t_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528t.values = true := by
  decide +kernel
noncomputable def c1528 : VerifiedNonhalting4 := ⟨c1528M,
  GhostNGram.check_neverHalts c1528M c1528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1528t_closed)⟩
noncomputable def c1529M : Machine 4 := unpackMachine4 3893813497
noncomputable def c1529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f3cf8c0fcfcb332c3c8c3e0f340fc03c4cf000c03303fc3032
noncomputable def c1529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1529t⟩
theorem c1529t_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529t.values = true := by
  decide +kernel
noncomputable def c1529 : VerifiedNonhalting4 := ⟨c1529M,
  GhostNGram.check_neverHalts c1529M c1529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1529t_closed)⟩
noncomputable def c1530M : Machine 4 := unpackMachine4 3893853497
noncomputable def c1530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0fc0c8ffdfff4c3e03c4cfcf3f3cf000c0cf003f03fd
noncomputable def c1530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1530t⟩
theorem c1530t_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530t.values = true := by
  decide +kernel
noncomputable def c1530 : VerifiedNonhalting4 := ⟨c1530M,
  GhostNGram.check_neverHalts c1530M c1530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1530t_closed)⟩
noncomputable def c1531M : Machine 4 := unpackMachine4 3894093497
noncomputable def c1531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c80f10fc43cd3fc00fc00c0cf00fc03fc
noncomputable def c1531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cffe303cccf33f83fec0f8c3ec3fb3fe
noncomputable def c1531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1531tl c1531tr
noncomputable def c1531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1531t⟩
theorem c1531tl_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531tl.values = true := by
  decide +kernel
theorem c1531tr_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531tr.values = true := by
  decide +kernel
theorem c1531t_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1531tl c1531tr (by decide +kernel) c1531tl_closed c1531tr_closed
noncomputable def c1531 : VerifiedNonhalting4 := ⟨c1531M,
  GhostNGram.check_neverHalts c1531M c1531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1531t_closed)⟩
noncomputable def c1532M : Machine 4 := unpackMachine4 3894133497
noncomputable def c1532tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c8cf2c0c83f10f373320ff0ff003f0cf000c03300fc00f1
noncomputable def c1532tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf303f3fe3ff8f0f33f8f3ec3f8c3e3fcb03eccf83fe
noncomputable def c1532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1532tl c1532tr
noncomputable def c1532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1532t⟩
theorem c1532tl_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532tl.values = true := by
  decide +kernel
theorem c1532tr_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532tr.values = true := by
  decide +kernel
theorem c1532t_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1532tl c1532tr (by decide +kernel) c1532tl_closed c1532tr_closed
noncomputable def c1532 : VerifiedNonhalting4 := ⟨c1532M,
  GhostNGram.check_neverHalts c1532M c1532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1532t_closed)⟩
noncomputable def c1533M : Machine 4 := unpackMachine4 3894173497
noncomputable def c1533tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f3ff003f03f000c0cf0f3c0ff0
noncomputable def c1533tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff43fd3ff40f10ff0ffcfff03f1
noncomputable def c1533tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1533tll c1533tlr
noncomputable def c1533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3fc0ffff8c0f333f3fe33f83fe30f8cf2f3cb03ec3f8ffe
noncomputable def c1533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1533tl c1533tr
noncomputable def c1533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1533t⟩
theorem c1533tll_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533tll.values = true := by
  decide +kernel
theorem c1533tlr_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533tlr.values = true := by
  decide +kernel
theorem c1533tl_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1533tll c1533tlr (by decide +kernel) c1533tll_closed c1533tlr_closed
theorem c1533tr_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533tr.values = true := by
  decide +kernel
theorem c1533t_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1533tl c1533tr (by decide +kernel) c1533tl_closed c1533tr_closed
noncomputable def c1533 : VerifiedNonhalting4 := ⟨c1533M,
  GhostNGram.check_neverHalts c1533M c1533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1533t_closed)⟩
noncomputable def c1534M : Machine 4 := unpackMachine4 4278245497
noncomputable def c1534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc3e330c0f100c033c03f3032
noncomputable def c1534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1534t⟩
theorem c1534t_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534t.values = true := by
  decide +kernel
noncomputable def c1534 : VerifiedNonhalting4 := ⟨c1534M,
  GhostNGram.check_neverHalts c1534M c1534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1534t_closed)⟩
noncomputable def c1535M : Machine 4 := unpackMachine4 5300485497
noncomputable def c1535tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3fcf0ff300fc00ff303fc303c3c0f0000c000f0c03c000fc
noncomputable def c1535tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30fc700f100fc703f1000c70031ccff0f3fcfcff000f1
noncomputable def c1535tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13308) c1535tll c1535tlr
noncomputable def c1535trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3fb003e0c0f830fefcfc430020cfc733f13cfc4003e
noncomputable def c1535trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc33c30cfcc33cf0cf3003fc00ffc3fb00033000c300f
noncomputable def c1535tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c1535trl c1535trr
noncomputable def c1535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246769) c1535tl c1535tr
noncomputable def c1535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1535t⟩
theorem c1535tll_closed : every (GhostNGram.checkLocal c1535M c1535S 2) c1535tll.values = true := by
  decide +kernel
theorem c1535tlr_closed : every (GhostNGram.checkLocal c1535M c1535S 2) c1535tlr.values = true := by
  decide +kernel
theorem c1535tl_closed : every (GhostNGram.checkLocal c1535M c1535S 2) c1535tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13308) c1535tll c1535tlr (by decide +kernel) c1535tll_closed c1535tlr_closed
theorem c1535trl_closed : every (GhostNGram.checkLocal c1535M c1535S 2) c1535trl.values = true := by
  decide +kernel
theorem c1535trr_closed : every (GhostNGram.checkLocal c1535M c1535S 2) c1535trr.values = true := by
  decide +kernel
theorem c1535tr_closed : every (GhostNGram.checkLocal c1535M c1535S 2) c1535tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c1535trl c1535trr (by decide +kernel) c1535trl_closed c1535trr_closed
theorem c1535t_closed : every (GhostNGram.checkLocal c1535M c1535S 2) c1535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246769) c1535tl c1535tr (by decide +kernel) c1535tl_closed c1535tr_closed
noncomputable def c1535 : VerifiedNonhalting4 := ⟨c1535M,
  GhostNGram.check_neverHalts c1535M c1535S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1535t_closed)⟩
noncomputable def c1536M : Machine 4 := unpackMachine4 5302085497
noncomputable def c1536tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcffcf3ff300fc03ff30ffc30fc3c3f0000c003f0c0fc000fc
noncomputable def c1536tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc700f103fc70ff1000c70031cfff0fffcffff000f1
noncomputable def c1536tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c1536tll c1536tlr
noncomputable def c1536trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333fe3cff800fec03f833fefffc430320ffc73ff13ffc4303e
noncomputable def c1536trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3c33cfccf3cf3cf0c03cc0cf0000cc003c003fc0cf
noncomputable def c1536tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259070) c1536trl c1536trr
noncomputable def c1536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249841) c1536tl c1536tr
noncomputable def c1536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1536t⟩
theorem c1536tll_closed : every (GhostNGram.checkLocal c1536M c1536S 2) c1536tll.values = true := by
  decide +kernel
theorem c1536tlr_closed : every (GhostNGram.checkLocal c1536M c1536S 2) c1536tlr.values = true := by
  decide +kernel
theorem c1536tl_closed : every (GhostNGram.checkLocal c1536M c1536S 2) c1536tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c1536tll c1536tlr (by decide +kernel) c1536tll_closed c1536tlr_closed
theorem c1536trl_closed : every (GhostNGram.checkLocal c1536M c1536S 2) c1536trl.values = true := by
  decide +kernel
theorem c1536trr_closed : every (GhostNGram.checkLocal c1536M c1536S 2) c1536trr.values = true := by
  decide +kernel
theorem c1536tr_closed : every (GhostNGram.checkLocal c1536M c1536S 2) c1536tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259070) c1536trl c1536trr (by decide +kernel) c1536trl_closed c1536trr_closed
theorem c1536t_closed : every (GhostNGram.checkLocal c1536M c1536S 2) c1536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249841) c1536tl c1536tr (by decide +kernel) c1536tl_closed c1536tr_closed
noncomputable def c1536 : VerifiedNonhalting4 := ⟨c1536M,
  GhostNGram.check_neverHalts c1536M c1536S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1536t_closed)⟩
noncomputable def c1537M : Machine 4 := unpackMachine4 5364165497
noncomputable def c1537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03f003303cc3ef3c4002f0fb0f1f3f00f1c3f0030c0c00fc33f0cf1
noncomputable def c1537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1537t⟩
theorem c1537t_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537t.values = true := by
  decide +kernel
noncomputable def c1537 : VerifiedNonhalting4 := ⟨c1537M,
  GhostNGram.check_neverHalts c1537M c1537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1537t_closed)⟩
noncomputable def c1538M : Machine 4 := unpackMachine4 5364485497
noncomputable def c1538tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb8c356380fa0006b227d100000c08002800058e000b6c3563800061ab7940000000ca04000630d180000000006000005b0d1800000002de5000061a3281
noncomputable def c1538tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xfa4216c5203e9685b149f4a42d0b4a001e035b1480fa1a16c527d290842d29f4a5a10b4a00016c61af9f4a00d0b4a7d286842d29f4a1ad0b4a
noncomputable def c1538tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28149438) c1538tll c1538tlr
noncomputable def c1538trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa525685a1880fa0000403a524035a18a9491a16862a525085a18a9495a1085aa5246b4216a9491a1085aa524001a16a94900d085aa525084216a94942d085a
noncomputable def c1538trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1f4a1ad89637d290b6258df4a1a169637d29085a58df4a5a1696303e90b628dc0fa5b18a37001f6c368bc007e30da2f03e86b628ddf4a00d6963
noncomputable def c1538tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2013268527) c1538trl c1538trr
noncomputable def c1538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2083359826) c1538tl c1538tr
noncomputable def c1538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x5b1885b06b62d0b4216342c035a1681ad0b4210840d0800d0c61b6c340030000), (unpackWindows 4 3 5 0x7d2807d00078000), c1538t⟩
theorem c1538tll_closed : every (GhostNGram.checkLocal c1538M c1538S 2) c1538tll.values = true := by
  decide +kernel
theorem c1538tlr_closed : every (GhostNGram.checkLocal c1538M c1538S 2) c1538tlr.values = true := by
  decide +kernel
theorem c1538tl_closed : every (GhostNGram.checkLocal c1538M c1538S 2) c1538tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28149438) c1538tll c1538tlr (by decide +kernel) c1538tll_closed c1538tlr_closed
theorem c1538trl_closed : every (GhostNGram.checkLocal c1538M c1538S 2) c1538trl.values = true := by
  decide +kernel
theorem c1538trr_closed : every (GhostNGram.checkLocal c1538M c1538S 2) c1538trr.values = true := by
  decide +kernel
theorem c1538tr_closed : every (GhostNGram.checkLocal c1538M c1538S 2) c1538tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2013268527) c1538trl c1538trr (by decide +kernel) c1538trl_closed c1538trr_closed
theorem c1538t_closed : every (GhostNGram.checkLocal c1538M c1538S 2) c1538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2083359826) c1538tl c1538tr (by decide +kernel) c1538tl_closed c1538tr_closed
noncomputable def c1538 : VerifiedNonhalting4 := ⟨c1538M,
  GhostNGram.check_neverHalts c1538M c1538S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1538t_closed)⟩
noncomputable def c1539M : Machine 4 := unpackMachine4 5365765497
noncomputable def c1539tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c43f13ff3ffc03c70fc0ff30f000c00f003f33fc
noncomputable def c1539tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfc00f00f303ccfef3f80323fc7ff130f8003
noncomputable def c1539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1539tl c1539tr
noncomputable def c1539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1539t⟩
theorem c1539tl_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539tl.values = true := by
  decide +kernel
theorem c1539tr_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539tr.values = true := by
  decide +kernel
theorem c1539t_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1539tl c1539tr (by decide +kernel) c1539tl_closed c1539tr_closed
noncomputable def c1539 : VerifiedNonhalting4 := ⟨c1539M,
  GhostNGram.check_neverHalts c1539M c1539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1539t_closed)⟩
noncomputable def c1540M : Machine 4 := unpackMachine4 5366085497
noncomputable def c1540tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7addafa5080007aa203e4001ea88002deed58e000a0001638002d6ed58e8420001ea8a10400003820000000ca040005da32810000002de50000000018000015bb46000005eed180000176ade51f240000382
noncomputable def c1540tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1f295ef7bc294217bdef0a5285ef7bc27ca55bdef0a50856f7bc294a15bdef0a1085ef7bc27ca47adef0a5081eb7bc294a07adef0a52800f5bc2842003d6f0a50800f5bc284207adef0a10856f7bc2
noncomputable def c1540tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 99579582) c1540tll c1540tlr
noncomputable def c1540trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x94a0001e15e10800078579420001e15c0f956f7937001f7bb64bc0f91eb793703e57bde4dc007800092f8420000207e508000081f8420000100c0f956f7bca001f7bdef280f95ef7bca03e4000100c007d6ed92f
noncomputable def c1540trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1f295ef785f94217bde17e5285ef785f7ca55bde17e50856f785f94a15bde17e1085ef785f7ca47ade17e5081eb785f94a07ade17df2900f585f942003d617e52800f585f84207ade17e10856f785f
noncomputable def c1540tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2269891221599) c1540trl c1540trr
noncomputable def c1540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2014272458) c1540tl c1540tr
noncomputable def c1540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbdef5bdcf5b80f5bddb5bb40038000), (unpackWindows 7 3 5 0xf9480f94a50942108400078000), c1540t⟩
theorem c1540tll_closed : every (GhostNGram.checkLocal c1540M c1540S 2) c1540tll.values = true := by
  decide +kernel
theorem c1540tlr_closed : every (GhostNGram.checkLocal c1540M c1540S 2) c1540tlr.values = true := by
  decide +kernel
theorem c1540tl_closed : every (GhostNGram.checkLocal c1540M c1540S 2) c1540tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 99579582) c1540tll c1540tlr (by decide +kernel) c1540tll_closed c1540tlr_closed
theorem c1540trl_closed : every (GhostNGram.checkLocal c1540M c1540S 2) c1540trl.values = true := by
  decide +kernel
theorem c1540trr_closed : every (GhostNGram.checkLocal c1540M c1540S 2) c1540trr.values = true := by
  decide +kernel
theorem c1540tr_closed : every (GhostNGram.checkLocal c1540M c1540S 2) c1540tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2269891221599) c1540trl c1540trr (by decide +kernel) c1540trl_closed c1540trr_closed
theorem c1540t_closed : every (GhostNGram.checkLocal c1540M c1540S 2) c1540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2014272458) c1540tl c1540tr (by decide +kernel) c1540tl_closed c1540tr_closed
noncomputable def c1540 : VerifiedNonhalting4 := ⟨c1540M,
  GhostNGram.check_neverHalts c1540M c1540S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1540t_closed)⟩
noncomputable def c1541M : Machine 4 := unpackMachine4 5366245497
noncomputable def c1541tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc4ff1c3c7ffc03c43f1cff30fc0ff30f000c00f003f0ffc
noncomputable def c1541tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33f00f030f0c3303fcfe000cc3e00c803e33fb003
noncomputable def c1541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1541tl c1541tr
noncomputable def c1541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1541t⟩
theorem c1541tl_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541tl.values = true := by
  decide +kernel
theorem c1541tr_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541tr.values = true := by
  decide +kernel
theorem c1541t_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1541tl c1541tr (by decide +kernel) c1541tl_closed c1541tr_closed
noncomputable def c1541 : VerifiedNonhalting4 := ⟨c1541M,
  GhostNGram.check_neverHalts c1541M c1541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1541t_closed)⟩
noncomputable def c1542M : Machine 4 := unpackMachine4 5620485497
noncomputable def c1542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc3ec00c0f100c00fc30c7c02
noncomputable def c1542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1542t⟩
theorem c1542t_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542t.values = true := by
  decide +kernel
noncomputable def c1542 : VerifiedNonhalting4 := ⟨c1542M,
  GhostNGram.check_neverHalts c1542M c1542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1542t_closed)⟩
noncomputable def c1543M : Machine 4 := unpackMachine4 5684485497
noncomputable def c1543t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc33cc00f0c03f00030c0f830fe3000c300200fc4c00200ff00030003c000fc003c4003e
noncomputable def c1543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1543t⟩
theorem c1543t_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543t.values = true := by
  decide +kernel
noncomputable def c1543 : VerifiedNonhalting4 := ⟨c1543M,
  GhostNGram.check_neverHalts c1543M c1543S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1543t_closed)⟩
noncomputable def c1544M : Machine 4 := unpackMachine4 5684645497
noncomputable def c1544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c003c00c00f0008c0200c00fc03c4c3e
noncomputable def c1544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1544t⟩
theorem c1544t_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544t.values = true := by
  decide +kernel
noncomputable def c1544 : VerifiedNonhalting4 := ⟨c1544M,
  GhostNGram.check_neverHalts c1544M c1544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1544t_closed)⟩
noncomputable def c1545M : Machine 4 := unpackMachine4 5685445497
noncomputable def c1545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f003f00cc3200c00fc03c4c3e
noncomputable def c1545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1545t⟩
theorem c1545t_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545t.values = true := by
  decide +kernel
noncomputable def c1545 : VerifiedNonhalting4 := ⟨c1545M,
  GhostNGram.check_neverHalts c1545M c1545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1545t_closed)⟩
noncomputable def c1546M : Machine 4 := unpackMachine4 5685765497
noncomputable def c1546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f30fb00303c403003f0c32
noncomputable def c1546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1546t⟩
theorem c1546t_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546t.values = true := by
  decide +kernel
noncomputable def c1546 : VerifiedNonhalting4 := ⟨c1546M,
  GhostNGram.check_neverHalts c1546M c1546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1546t_closed)⟩
noncomputable def c1547M : Machine 4 := unpackMachine4 5686085497
noncomputable def c1547tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x21070012aba739c004aaea0e70012aba000003556d80029aab48e000b5aad23800056b55b60001558ca0400055696940000000ca0400056ab180000000006000001aab18000000025a50002800048e
noncomputable def c1547tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1a001ab080d80255ac2841d5ad6ae9ce756b5aba839d5ad6ae9b0856b5aba841d2ad6ae9ce74ab5aba839d2ad6aea1070255aba739c0956aea0e70255aba6c200956ae9b084ab5aba
noncomputable def c1547tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1857573431994) c1547tll c1547tlr
noncomputable def c1547trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x839c000252db08000675703615ad60bc0d800d582f03612ad60bdce7000094b001a6aae09e107000091b001a000209c0d856b5ac203612ad6b08006d6b5ac203600000c0c006d6ab827
noncomputable def c1547trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x841d5ad5d5db0856b5757739d5ad5d5e1074ab57576c212ad5d5e0e756b5757739d2ad5d5e10702557576c200955d5dce70255757839c0049d5e1070012757839c0955d5e0e74ab5757
noncomputable def c1547tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1986154014551) c1547trl c1547trr
noncomputable def c1547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1823169218) c1547tl c1547tr
noncomputable def c1547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x56b5956a095406a8012ad566aac0030000), (unpackWindows 7 3 5 0xd8400d8420e839ce7380068000), c1547t⟩
theorem c1547tll_closed : every (GhostNGram.checkLocal c1547M c1547S 2) c1547tll.values = true := by
  decide +kernel
theorem c1547tlr_closed : every (GhostNGram.checkLocal c1547M c1547S 2) c1547tlr.values = true := by
  decide +kernel
theorem c1547tl_closed : every (GhostNGram.checkLocal c1547M c1547S 2) c1547tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1857573431994) c1547tll c1547tlr (by decide +kernel) c1547tll_closed c1547tlr_closed
theorem c1547trl_closed : every (GhostNGram.checkLocal c1547M c1547S 2) c1547trl.values = true := by
  decide +kernel
theorem c1547trr_closed : every (GhostNGram.checkLocal c1547M c1547S 2) c1547trr.values = true := by
  decide +kernel
theorem c1547tr_closed : every (GhostNGram.checkLocal c1547M c1547S 2) c1547tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1986154014551) c1547trl c1547trr (by decide +kernel) c1547trl_closed c1547trr_closed
theorem c1547t_closed : every (GhostNGram.checkLocal c1547M c1547S 2) c1547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1823169218) c1547tl c1547tr (by decide +kernel) c1547tl_closed c1547tr_closed
noncomputable def c1547 : VerifiedNonhalting4 := ⟨c1547M,
  GhostNGram.check_neverHalts c1547M c1547S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1547t_closed)⟩
noncomputable def c1548M : Machine 4 := unpackMachine4 5686245497
noncomputable def c1548tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3230f8f3e00c8c3200c00fc03c4332
noncomputable def c1548tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf303c30f3c3f0c30c0f303030c00f
noncomputable def c1548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c1548tl c1548tr
noncomputable def c1548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1548t⟩
theorem c1548tl_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548tl.values = true := by
  decide +kernel
theorem c1548tr_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548tr.values = true := by
  decide +kernel
theorem c1548t_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c1548tl c1548tr (by decide +kernel) c1548tl_closed c1548tr_closed
noncomputable def c1548 : VerifiedNonhalting4 := ⟨c1548M,
  GhostNGram.check_neverHalts c1548M c1548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1548t_closed)⟩
noncomputable def c1549M : Machine 4 := unpackMachine4 5940485497
noncomputable def c1549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303fc0230fb03330c40f100c00fcc3f30f1
noncomputable def c1549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1549t⟩
theorem c1549t_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549t.values = true := by
  decide +kernel
noncomputable def c1549 : VerifiedNonhalting4 := ⟨c1549M,
  GhostNGram.check_neverHalts c1549M c1549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1549t_closed)⟩
noncomputable def c1550M : Machine 4 := unpackMachine4 5942085497
noncomputable def c1550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333f00f303c03330f8cfec0cf0f130c40f10ff003003f30fccff3c32
noncomputable def c1550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1550t⟩
theorem c1550t_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550t.values = true := by
  decide +kernel
noncomputable def c1550 : VerifiedNonhalting4 := ⟨c1550M,
  GhostNGram.check_neverHalts c1550M c1550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1550t_closed)⟩
noncomputable def c1551M : Machine 4 := unpackMachine4 6324485497
noncomputable def c1551tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3030803f10cc083f02003f003fc000c000f0033c000f1
noncomputable def c1551tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fe030f83c3e00cf8cfc2333083cc230f08303e
noncomputable def c1551tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c1551tll c1551tlr
noncomputable def c1551trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33cf0f3333ccf00f3330cf0333c00ccc033c30ccc333
noncomputable def c1551trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf30c3ccf0f0c33ccc0fc3fccc00f0c03c3c0f
noncomputable def c1551tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197619) c1551trl c1551trr
noncomputable def c1551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15614) c1551tl c1551tr
noncomputable def c1551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1551t⟩
theorem c1551tll_closed : every (GhostNGram.checkLocal c1551M c1551S 2) c1551tll.values = true := by
  decide +kernel
theorem c1551tlr_closed : every (GhostNGram.checkLocal c1551M c1551S 2) c1551tlr.values = true := by
  decide +kernel
theorem c1551tl_closed : every (GhostNGram.checkLocal c1551M c1551S 2) c1551tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c1551tll c1551tlr (by decide +kernel) c1551tll_closed c1551tlr_closed
theorem c1551trl_closed : every (GhostNGram.checkLocal c1551M c1551S 2) c1551trl.values = true := by
  decide +kernel
theorem c1551trr_closed : every (GhostNGram.checkLocal c1551M c1551S 2) c1551trr.values = true := by
  decide +kernel
theorem c1551tr_closed : every (GhostNGram.checkLocal c1551M c1551S 2) c1551tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197619) c1551trl c1551trr (by decide +kernel) c1551trl_closed c1551trr_closed
theorem c1551t_closed : every (GhostNGram.checkLocal c1551M c1551S 2) c1551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15614) c1551tl c1551tr (by decide +kernel) c1551tl_closed c1551tr_closed
noncomputable def c1551 : VerifiedNonhalting4 := ⟨c1551M,
  GhostNGram.check_neverHalts c1551M c1551S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1551t_closed)⟩
noncomputable def c1552M : Machine 4 := unpackMachine4 6324645497
noncomputable def c1552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e0f08fc230f80c200c00fc03c4cc2
noncomputable def c1552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0fcfccc0f0c3f0f30ccf33303cc3f3
noncomputable def c1552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1552tl c1552tr
noncomputable def c1552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1552t⟩
theorem c1552tl_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552tl.values = true := by
  decide +kernel
theorem c1552tr_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552tr.values = true := by
  decide +kernel
theorem c1552t_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1552tl c1552tr (by decide +kernel) c1552tl_closed c1552tr_closed
noncomputable def c1552 : VerifiedNonhalting4 := ⟨c1552M,
  GhostNGram.check_neverHalts c1552M c1552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1552t_closed)⟩
noncomputable def c1553M : Machine 4 := unpackMachine4 6324965497
noncomputable def c1553tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c40f23ff3ffc03c70fc0ff3c3c00c0c3c03f33fc
noncomputable def c1553tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccff0cf00f303fcfe00ccc3e33cbcf233fb033
noncomputable def c1553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1553tl c1553tr
noncomputable def c1553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1553t⟩
theorem c1553tl_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553tl.values = true := by
  decide +kernel
theorem c1553tr_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553tr.values = true := by
  decide +kernel
theorem c1553t_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1553tl c1553tr (by decide +kernel) c1553tl_closed c1553tr_closed
noncomputable def c1553 : VerifiedNonhalting4 := ⟨c1553M,
  GhostNGram.check_neverHalts c1553M c1553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1553t_closed)⟩
noncomputable def c1554M : Machine 4 := unpackMachine4 6326085497
noncomputable def c1554tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x739c03d6aea0e700f5aba000003d56d80029eab48e000b5aad23800056b55b60001558ca0400055696940000000ca0400056ab180000000006000001eab18000000025a50002800048e
noncomputable def c1554tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3615ad6b09ce70007aca03607ad6b09b0856b5aba001a001eb08006d6b5ac2839d5ad6ae9b081eb5aba739d5ad6aea0e71eb5aba6c2003d6ae9ce71eb5aba841c7ad6aea10756b5aba
noncomputable def c1554tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2269622786746) c1554tll c1554tlr
noncomputable def c1554trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3615ad60bdce70007757036003d60bc0069eab827001b5aae09c0d81eb582f841c000247dce7000091f839c000247dce90000383841c001eb280d8000038383a40000e0c0068000827
noncomputable def c1554trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x841d5ad5d5db0856b5757739d5ad5d5e1071eb57576c207ad5d5e0e756b5757739c7ad5d5e10700f57576c2003d5d5dce700f5757841c001dd5db080007757839c03d5d5e0e71eb5757
noncomputable def c1554tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2261031876439) c1554trl c1554trr
noncomputable def c1554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2261031877322) c1554tl c1554tr
noncomputable def c1554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x15ad4f5a80f5ad567aac0038000), (unpackWindows 7 3 5 0xd8400d8420e839ce7380068000), c1554t⟩
theorem c1554tll_closed : every (GhostNGram.checkLocal c1554M c1554S 2) c1554tll.values = true := by
  decide +kernel
theorem c1554tlr_closed : every (GhostNGram.checkLocal c1554M c1554S 2) c1554tlr.values = true := by
  decide +kernel
theorem c1554tl_closed : every (GhostNGram.checkLocal c1554M c1554S 2) c1554tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2269622786746) c1554tll c1554tlr (by decide +kernel) c1554tll_closed c1554tlr_closed
theorem c1554trl_closed : every (GhostNGram.checkLocal c1554M c1554S 2) c1554trl.values = true := by
  decide +kernel
theorem c1554trr_closed : every (GhostNGram.checkLocal c1554M c1554S 2) c1554trr.values = true := by
  decide +kernel
theorem c1554tr_closed : every (GhostNGram.checkLocal c1554M c1554S 2) c1554tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2261031876439) c1554trl c1554trr (by decide +kernel) c1554trl_closed c1554trr_closed
theorem c1554t_closed : every (GhostNGram.checkLocal c1554M c1554S 2) c1554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2261031877322) c1554tl c1554tr (by decide +kernel) c1554tl_closed c1554tr_closed
noncomputable def c1554 : VerifiedNonhalting4 := ⟨c1554M,
  GhostNGram.check_neverHalts c1554M c1554S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1554t_closed)⟩
noncomputable def c1555M : Machine 4 := unpackMachine4 6326245497
noncomputable def c1555t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf003f0330fccc0f30f8cf20fc80f100c00fc03c8033
noncomputable def c1555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1555t⟩
theorem c1555t_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555t.values = true := by
  decide +kernel
noncomputable def c1555 : VerifiedNonhalting4 := ⟨c1555M,
  GhostNGram.check_neverHalts c1555M c1555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1555t_closed)⟩
noncomputable def c1556M : Machine 4 := unpackMachine4 8435269497
noncomputable def c1556tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c3cf003c30f3c3c03c3cf000c3c30fcc3ff0
noncomputable def c1556tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f343f13337ccd0ff3ffc03f0cfcf3f00f1
noncomputable def c1556tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1556tll c1556tlr
noncomputable def c1556trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3333ccc33f0ccf33fcf8cfe30f833e3cf8ffe
noncomputable def c1556trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcff03cf0f3fcfff3303ff0f
noncomputable def c1556tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1556trl c1556trr
noncomputable def c1556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1556tl c1556tr
noncomputable def c1556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1556t⟩
theorem c1556tll_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556tll.values = true := by
  decide +kernel
theorem c1556tlr_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556tlr.values = true := by
  decide +kernel
theorem c1556tl_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1556tll c1556tlr (by decide +kernel) c1556tll_closed c1556tlr_closed
theorem c1556trl_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556trl.values = true := by
  decide +kernel
theorem c1556trr_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556trr.values = true := by
  decide +kernel
theorem c1556tr_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1556trl c1556trr (by decide +kernel) c1556trl_closed c1556trr_closed
theorem c1556t_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1556tl c1556tr (by decide +kernel) c1556tl_closed c1556tr_closed
noncomputable def c1556 : VerifiedNonhalting4 := ⟨c1556M,
  GhostNGram.check_neverHalts c1556M c1556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1556t_closed)⟩
noncomputable def c1557M : Machine 4 := unpackMachine4 8435349497
noncomputable def c1557tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf3c3c0cf003c00c3c300fc0c3c
noncomputable def c1557tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f10fc4ffc03f3cfc0ff3ffc
noncomputable def c1557tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1557tll c1557tlr
noncomputable def c1557trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccc33f0ccffe30f8cfe0ffbffe
noncomputable def c1557trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fc0f3fcfff3303cccf
noncomputable def c1557tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1557trl c1557trr
noncomputable def c1557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1557tl c1557tr
noncomputable def c1557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1557t⟩
theorem c1557tll_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tll.values = true := by
  decide +kernel
theorem c1557tlr_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tlr.values = true := by
  decide +kernel
theorem c1557tl_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1557tll c1557tlr (by decide +kernel) c1557tll_closed c1557tlr_closed
theorem c1557trl_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557trl.values = true := by
  decide +kernel
theorem c1557trr_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557trr.values = true := by
  decide +kernel
theorem c1557tr_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1557trl c1557trr (by decide +kernel) c1557trl_closed c1557trr_closed
theorem c1557t_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1557tl c1557tr (by decide +kernel) c1557tl_closed c1557tr_closed
noncomputable def c1557 : VerifiedNonhalting4 := ⟨c1557M,
  GhostNGram.check_neverHalts c1557M c1557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1557t_closed)⟩
noncomputable def c1558M : Machine 4 := unpackMachine4 8500485497
noncomputable def c1558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc33303fc3ef008c3e30cfc3133f3cfcf0f003000f0c3c03f00f1
noncomputable def c1558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1558t⟩
theorem c1558t_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558t.values = true := by
  decide +kernel
noncomputable def c1558 : VerifiedNonhalting4 := ⟨c1558M,
  GhostNGram.check_neverHalts c1558M c1558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1558t_closed)⟩
noncomputable def c1559M : Machine 4 := unpackMachine4 8500645497
noncomputable def c1559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03cc33f008c3ef0cc0fcf0c4c3c00c003cf0f00f1
noncomputable def c1559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1559t⟩
theorem c1559t_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559t.values = true := by
  decide +kernel
noncomputable def c1559 : VerifiedNonhalting4 := ⟨c1559M,
  GhostNGram.check_neverHalts c1559M c1559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1559t_closed)⟩
noncomputable def c1560M : Machine 4 := unpackMachine4 8564485497
noncomputable def c1560t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc3e30cc0f100c003c03f3c02
noncomputable def c1560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1560t⟩
theorem c1560t_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560t.values = true := by
  decide +kernel
noncomputable def c1560 : VerifiedNonhalting4 := ⟨c1560M,
  GhostNGram.check_neverHalts c1560M c1560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1560t_closed)⟩
noncomputable def c1561M : Machine 4 := unpackMachine4 8564645497
noncomputable def c1561t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc3e30cc0f100c003c03f3c02
noncomputable def c1561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1561t⟩
theorem c1561t_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561t.values = true := by
  decide +kernel
noncomputable def c1561 : VerifiedNonhalting4 := ⟨c1561M,
  GhostNGram.check_neverHalts c1561M c1561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1561t_closed)⟩
noncomputable def c1562M : Machine 4 := unpackMachine4 8566085497
noncomputable def c1562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffcfff3cfc03f0cfc0ff033c3cf0c3c00c003cf0f3f3c
noncomputable def c1562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0f33cfcf3f03fcfe30cfc3ef0c8c3e33fbc33
noncomputable def c1562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1562tl c1562tr
noncomputable def c1562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1562t⟩
theorem c1562tl_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562tl.values = true := by
  decide +kernel
theorem c1562tr_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562tr.values = true := by
  decide +kernel
theorem c1562t_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1562tl c1562tr (by decide +kernel) c1562tl_closed c1562tr_closed
noncomputable def c1562 : VerifiedNonhalting4 := ⟨c1562M,
  GhostNGram.check_neverHalts c1562M c1562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1562t_closed)⟩
noncomputable def c1563M : Machine 4 := unpackMachine4 8566245497
noncomputable def c1563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfc03c7f3c03f0cfcf0f033c00c003c30f0f3c
noncomputable def c1563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc0ff03cccff0cccf330fbc3e30cfcf3
noncomputable def c1563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1563tl c1563tr
noncomputable def c1563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1563t⟩
theorem c1563tl_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563tl.values = true := by
  decide +kernel
theorem c1563tr_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563tr.values = true := by
  decide +kernel
theorem c1563t_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1563tl c1563tr (by decide +kernel) c1563tl_closed c1563tr_closed
noncomputable def c1563 : VerifiedNonhalting4 := ⟨c1563M,
  GhostNGram.check_neverHalts c1563M c1563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1563t_closed)⟩
noncomputable def c1564M : Machine 4 := unpackMachine4 9013021497
noncomputable def c1564tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd03f003103c7cf000c3c30fcc3ff0
noncomputable def c1564tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cf3e303cf323334fcd30c8c3e
noncomputable def c1564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1564tl c1564tr
noncomputable def c1564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1564t⟩
theorem c1564tl_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564tl.values = true := by
  decide +kernel
theorem c1564tr_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564tr.values = true := by
  decide +kernel
theorem c1564t_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1564tl c1564tr (by decide +kernel) c1564tl_closed c1564tr_closed
noncomputable def c1564 : VerifiedNonhalting4 := ⟨c1564M,
  GhostNGram.check_neverHalts c1564M c1564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1564t_closed)⟩
noncomputable def c1565M : Machine 4 := unpackMachine4 9587293497
noncomputable def c1565t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0fd30fbc0303f00f100c0c3030f003d
noncomputable def c1565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1565t⟩
theorem c1565t_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565t.values = true := by
  decide +kernel
noncomputable def c1565 : VerifiedNonhalting4 := ⟨c1565M,
  GhostNGram.check_neverHalts c1565M c1565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1565t_closed)⟩
noncomputable def c1566M : Machine 4 := unpackMachine4 10227293497
noncomputable def c1566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f7c3d03c4cfcf3f003df0f3cf030f3c3000c0c3033c00fc
noncomputable def c1566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf303cc3ef0cfc0f3ff7cfd0ff40fd3cf7f3d33f7ffd
noncomputable def c1566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1566tl c1566tr
noncomputable def c1566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1566t⟩
theorem c1566tl_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566tl.values = true := by
  decide +kernel
theorem c1566tr_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566tr.values = true := by
  decide +kernel
theorem c1566t_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1566tl c1566tr (by decide +kernel) c1566tl_closed c1566tr_closed
noncomputable def c1566 : VerifiedNonhalting4 := ⟨c1566M,
  GhostNGram.check_neverHalts c1566M c1566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1566t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part179

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part179
noncomputable def c1567M : Machine 4 := unpackMachine4 12019365497
noncomputable def c1567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f000cc3ef0f800f33c403103c40fc00c303033f0c02
noncomputable def c1567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1567t⟩
theorem c1567t_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567t.values = true := by
  decide +kernel
noncomputable def c1567 : VerifiedNonhalting4 := ⟨c1567M,
  GhostNGram.check_neverHalts c1567M c1567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1567t_closed)⟩
noncomputable def c1568M : Machine 4 := unpackMachine4 12340485497
noncomputable def c1568t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f30f8033003c0f100c00fc30c7c02
noncomputable def c1568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1568t⟩
theorem c1568t_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568t.values = true := by
  decide +kernel
noncomputable def c1568 : VerifiedNonhalting4 := ⟨c1568M,
  GhostNGram.check_neverHalts c1568M c1568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1568t_closed)⟩
noncomputable def c1569M : Machine 4 := unpackMachine4 12342085497
noncomputable def c1569tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcbc32fccbcf230c4f3100c00fc0ff00f1
noncomputable def c1569tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c30f3c3cccf00cc00f3cf8cfe3ff8c0f
noncomputable def c1569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1569tl c1569tr
noncomputable def c1569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1569t⟩
theorem c1569tl_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569tl.values = true := by
  decide +kernel
theorem c1569tr_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569tr.values = true := by
  decide +kernel
theorem c1569t_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1569tl c1569tr (by decide +kernel) c1569tl_closed c1569tr_closed
noncomputable def c1569 : VerifiedNonhalting4 := ⟨c1569M,
  GhostNGram.check_neverHalts c1569M c1569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1569t_closed)⟩
noncomputable def c1570M : Machine 4 := unpackMachine4 12724965497
noncomputable def c1570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe3ff80f230f8f3e03f03fc00c0c3c3cf00f1
noncomputable def c1570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c30f3c3cccfffcc00ff0cff33f3ccc0f
noncomputable def c1570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1570tl c1570tr
noncomputable def c1570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1570t⟩
theorem c1570tl_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570tl.values = true := by
  decide +kernel
theorem c1570tr_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570tr.values = true := by
  decide +kernel
theorem c1570t_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1570tl c1570tr (by decide +kernel) c1570tl_closed c1570tr_closed
noncomputable def c1570 : VerifiedNonhalting4 := ⟨c1570M,
  GhostNGram.check_neverHalts c1570M c1570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1570t_closed)⟩
noncomputable def c1571M : Machine 4 := unpackMachine4 14134101497
noncomputable def c1571tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3f00ffc003f300fc3c3f303f030fc3f030000c0f03000fc3c3f0
noncomputable def c1571tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3fc4cff1003c700f103fc4fffcffff03ffc33ff3cffccfff30031
noncomputable def c1571tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200700) c1571tll c1571tlr
noncomputable def c1571trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c8303ecc334f0cdfc334c00df0034fff10ffc73ff1fffc430cd
noncomputable def c1571trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fffcffff03f0cfff33ff3cffbf3fec03f833feccff8303f
noncomputable def c1571tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c1571trl c1571trr
noncomputable def c1571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249841) c1571tl c1571tr
noncomputable def c1571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1571t⟩
theorem c1571tll_closed : every (GhostNGram.checkLocal c1571M c1571S 2) c1571tll.values = true := by
  decide +kernel
theorem c1571tlr_closed : every (GhostNGram.checkLocal c1571M c1571S 2) c1571tlr.values = true := by
  decide +kernel
theorem c1571tl_closed : every (GhostNGram.checkLocal c1571M c1571S 2) c1571tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200700) c1571tll c1571tlr (by decide +kernel) c1571tll_closed c1571tlr_closed
theorem c1571trl_closed : every (GhostNGram.checkLocal c1571M c1571S 2) c1571trl.values = true := by
  decide +kernel
theorem c1571trr_closed : every (GhostNGram.checkLocal c1571M c1571S 2) c1571trr.values = true := by
  decide +kernel
theorem c1571tr_closed : every (GhostNGram.checkLocal c1571M c1571S 2) c1571tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c1571trl c1571trr (by decide +kernel) c1571trl_closed c1571trr_closed
theorem c1571t_closed : every (GhostNGram.checkLocal c1571M c1571S 2) c1571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249841) c1571tl c1571tr (by decide +kernel) c1571tl_closed c1571tr_closed
noncomputable def c1571 : VerifiedNonhalting4 := ⟨c1571M,
  GhostNGram.check_neverHalts c1571M c1571S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1571t_closed)⟩
noncomputable def c1572M : Machine 4 := unpackMachine4 14131229497
noncomputable def c1572tll : GhostNGram.LocalTree 4 := unpackTree4 2 5 4 12 0xbe67fdb802407ec04e4ffdb8be4ffdb84e67fdb8003f3494000ffab0bac00180000001804ac00180000074940027fab0
noncomputable def c1572tlr : GhostNGram.LocalTree 4 := unpackTree4 2 5 4 12 0x240382dcdc0382d003f5281000fd6250027d6254e7f3bfcbe7f3bfc4e407bfc027f3ec0cdff3ec0be407bfc00003281
noncomputable def c1572tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 5 3451944640) c1572tll c1572tlr
noncomputable def c1572trl : GhostNGram.LocalTree 4 := unpackTree4 2 5 4 12 0x4c0ff9eebc0ff9eebc00038e014ff9d60167f9d6cdffb8650140038ebe67d75dbe4fd75d4e67d75d027fb8654c00038e
noncomputable def c1572trr : GhostNGram.LocalTree 4 := unpackTree4 2 5 4 11 0x267fccfcde7fccfcdc0059f024ffccfcdcffccf033f3ff6cbbf3ff6bc27f9ee03007ff6cb807ff60240059f
noncomputable def c1572tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 5 1277688302) c1572trl c1572trr
noncomputable def c1572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 5 1313855325) c1572tl c1572tr
noncomputable def c1572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 2 5 0x27f3fff301c00), (unpackWindows 5 2 5 0x2f94e73702400), c1572t⟩
theorem c1572tll_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572tll.values = true := by
  decide +kernel
theorem c1572tlr_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572tlr.values = true := by
  decide +kernel
theorem c1572tl_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 5 3451944640) c1572tll c1572tlr (by decide +kernel) c1572tll_closed c1572tlr_closed
theorem c1572trl_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572trl.values = true := by
  decide +kernel
theorem c1572trr_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572trr.values = true := by
  decide +kernel
theorem c1572tr_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 5 1277688302) c1572trl c1572trr (by decide +kernel) c1572trl_closed c1572trr_closed
theorem c1572t_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 5 1313855325) c1572tl c1572tr (by decide +kernel) c1572tl_closed c1572tr_closed
noncomputable def c1572 : VerifiedNonhalting4 := ⟨c1572M,
  GhostNGram.check_neverHalts c1572M c1572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1572t_closed)⟩
noncomputable def c1573M : Machine 4 := unpackMachine4 14259253497
noncomputable def c1573tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c700dffc033c03f0f30fcc3c3000c0c300cc3cf0
noncomputable def c1573tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfcf3e330cfc3cf34fcd03370cd3334c3e
noncomputable def c1573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c1573tl c1573tr
noncomputable def c1573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1573t⟩
theorem c1573tl_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573tl.values = true := by
  decide +kernel
theorem c1573tr_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573tr.values = true := by
  decide +kernel
theorem c1573t_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c1573tl c1573tr (by decide +kernel) c1573tl_closed c1573tr_closed
noncomputable def c1573 : VerifiedNonhalting4 := ⟨c1573M,
  GhostNGram.check_neverHalts c1573M c1573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1573t_closed)⟩
noncomputable def c1574M : Machine 4 := unpackMachine4 14323253497
noncomputable def c1574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c4ccdffc033c03f0cf0f3c033000c3c30fcc0ff0
noncomputable def c1574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cff3fe330cfc3ccf8f3e3f3703e30fb0fe
noncomputable def c1574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1574tl c1574tr
noncomputable def c1574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1574t⟩
theorem c1574tl_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574tl.values = true := by
  decide +kernel
theorem c1574tr_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574tr.values = true := by
  decide +kernel
theorem c1574t_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1574tl c1574tr (by decide +kernel) c1574tl_closed c1574tr_closed
noncomputable def c1574 : VerifiedNonhalting4 := ⟨c1574M,
  GhostNGram.check_neverHalts c1574M c1574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1574t_closed)⟩
noncomputable def c1575M : Machine 4 := unpackMachine4 14963253497
noncomputable def c1575tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f00fc33f0f3c00c3c300cf3f3c
noncomputable def c1575tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffcf330ffc3e3337ccd30f8cf3
noncomputable def c1575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1575tl c1575tr
noncomputable def c1575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1575t⟩
theorem c1575tl_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575tl.values = true := by
  decide +kernel
theorem c1575tr_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575tr.values = true := by
  decide +kernel
theorem c1575t_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1575tl c1575tr (by decide +kernel) c1575tl_closed c1575tr_closed
noncomputable def c1575 : VerifiedNonhalting4 := ⟨c1575M,
  GhostNGram.check_neverHalts c1575M c1575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1575t_closed)⟩
noncomputable def c1576M : Machine 4 := unpackMachine4 14131581497
noncomputable def c1576tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c4c0f1cf0c4fc31ff0c7c0fc030c400fc000c0f030303f03c31
noncomputable def c1576tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0ff303ffcc08303ecc0fb30cd0cc0bc30d00c34c30d0c334f302
noncomputable def c1576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246001) c1576tl c1576tr
noncomputable def c1576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1576t⟩
theorem c1576tl_closed : every (GhostNGram.checkLocal c1576M c1576S 2) c1576tl.values = true := by
  decide +kernel
theorem c1576tr_closed : every (GhostNGram.checkLocal c1576M c1576S 2) c1576tr.values = true := by
  decide +kernel
theorem c1576t_closed : every (GhostNGram.checkLocal c1576M c1576S 2) c1576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246001) c1576tl c1576tr (by decide +kernel) c1576tl_closed c1576tr_closed
noncomputable def c1576 : VerifiedNonhalting4 := ⟨c1576M,
  GhostNGram.check_neverHalts c1576M c1576S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1576t_closed)⟩
noncomputable def c1577M : Machine 4 := unpackMachine4 14133021497
noncomputable def c1577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c40fc00c7cf000c3c30fcc3ff0
noncomputable def c1577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcf3e30fcf323334fcd30c8c3e
noncomputable def c1577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1577tl c1577tr
noncomputable def c1577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1577t⟩
theorem c1577tl_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577tl.values = true := by
  decide +kernel
theorem c1577tr_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577tr.values = true := by
  decide +kernel
theorem c1577t_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1577tl c1577tr (by decide +kernel) c1577tl_closed c1577tr_closed
noncomputable def c1577 : VerifiedNonhalting4 := ⟨c1577M,
  GhostNGram.check_neverHalts c1577M c1577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1577t_closed)⟩
noncomputable def c1578M : Machine 4 := unpackMachine4 14133181497
noncomputable def c1578tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4992615000001d90b4000324c28100003b20a04000224c2810001644985405880075bc8be2001d6f22ba8000180000000006000ba80001800000001d6500000003281
noncomputable def c1578tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2b24c9452c5ec932514b17a24c9457c5e3b22514002a24c9457c5e89325162f8c99263d000a3b225162f8d91263d8be201d90b4058d91263d016326498f4b178ec8945
noncomputable def c1578tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23757022253) c1578tll c1578tlr
noncomputable def c1578trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2800038e2c5e0000e3805880037d92c56000ed55f158003b558be2000df64058b24c7c98be2c931f24058a24c7c901623b21f262f88ec87c98be28931f240058003b55
noncomputable def c1578trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2c560002a7df158000a9f2c5f264a2c9f17c9928b200160002a7cb17d9128b27c5f644a2c9f1780768a2000a01da288b1780768a2000b644a2c8002c9928b2
noncomputable def c1578tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2136612012942) c1578trl c1578trr
noncomputable def c1578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2136664754501) c1578tl c1578tr
noncomputable def c1578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xed264ac89324c44983b200018000), (unpackWindows 9 3 5 0x45f10162f8bcb17be2b2c56002c0028000), c1578t⟩
theorem c1578tll_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578tll.values = true := by
  decide +kernel
theorem c1578tlr_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578tlr.values = true := by
  decide +kernel
theorem c1578tl_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23757022253) c1578tll c1578tlr (by decide +kernel) c1578tll_closed c1578tlr_closed
theorem c1578trl_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578trl.values = true := by
  decide +kernel
theorem c1578trr_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578trr.values = true := by
  decide +kernel
theorem c1578tr_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2136612012942) c1578trl c1578trr (by decide +kernel) c1578trl_closed c1578trr_closed
theorem c1578t_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2136664754501) c1578tl c1578tr (by decide +kernel) c1578tl_closed c1578tr_closed
noncomputable def c1578 : VerifiedNonhalting4 := ⟨c1578M,
  GhostNGram.check_neverHalts c1578M c1578S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1578t_closed)⟩
noncomputable def c1579M : Machine 4 := unpackMachine4 14133341497
noncomputable def c1579tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x7642d000089498540004a5261500012930a040000ec828100008930a0400059126157bde001e2f005780078bc2bde001e2f1f1a8000180000000006000ba80001800000001d6500000003281
noncomputable def c1579tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1ef7ca5293d015f294a4f4af7ca5293d7bde894a4f4057a25293d2bde894a4f4002ca5293d7bdf644a4f4057d91293d2bdf644a4f5ef78ec893d015e3b224f4af78ec893d000b644a4f4002a25293d
noncomputable def c1579tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 686590269) c1579tll c1579tlr
noncomputable def c1579trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x578ec87ca000a8949ec8002ca527b27bde01d9e8800280767a22bde01d9e88002d9127b22bde0000e39ef88003b55000a0000e380058003b552bde01d9115ef780764452be2000ed55ef7800038e
noncomputable def c1579trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1ef88000a9f00160002a7caf88000a9f015e000df68af7ca527ca7bdf2949f29ef780037da7bde8949f28057a2527ca2bde8949f28af7d9127ca7bde3b21f28057d9127ca7bdf6449f28057ca527ca
noncomputable def c1579tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 753648043978) c1579trl c1579trr
noncomputable def c1579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23488586821) c1579tl c1579tr
noncomputable def c1579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1da5292252b2243b200018000), (unpackWindows 8 3 5 0x7be257c5ef795ef015e002c0028000), c1579t⟩
theorem c1579tll_closed : every (GhostNGram.checkLocal c1579M c1579S 2) c1579tll.values = true := by
  decide +kernel
theorem c1579tlr_closed : every (GhostNGram.checkLocal c1579M c1579S 2) c1579tlr.values = true := by
  decide +kernel
theorem c1579tl_closed : every (GhostNGram.checkLocal c1579M c1579S 2) c1579tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 686590269) c1579tll c1579tlr (by decide +kernel) c1579tll_closed c1579tlr_closed
theorem c1579trl_closed : every (GhostNGram.checkLocal c1579M c1579S 2) c1579trl.values = true := by
  decide +kernel
theorem c1579trr_closed : every (GhostNGram.checkLocal c1579M c1579S 2) c1579trr.values = true := by
  decide +kernel
theorem c1579tr_closed : every (GhostNGram.checkLocal c1579M c1579S 2) c1579tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 753648043978) c1579trl c1579trr (by decide +kernel) c1579trl_closed c1579trr_closed
theorem c1579t_closed : every (GhostNGram.checkLocal c1579M c1579S 2) c1579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23488586821) c1579tl c1579tr (by decide +kernel) c1579tl_closed c1579tr_closed
noncomputable def c1579 : VerifiedNonhalting4 := ⟨c1579M,
  GhostNGram.check_neverHalts c1579M c1579S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1579t_closed)⟩
noncomputable def c1580M : Machine 4 := unpackMachine4 14133821497
noncomputable def c1580tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c40fc00c7cf000c3c30fcc3ff0
noncomputable def c1580tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcf3e30fcf323334fcd30c8c3e
noncomputable def c1580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1580tl c1580tr
noncomputable def c1580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1580t⟩
theorem c1580tl_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580tl.values = true := by
  decide +kernel
theorem c1580tr_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580tr.values = true := by
  decide +kernel
theorem c1580t_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1580tl c1580tr (by decide +kernel) c1580tl_closed c1580tr_closed
noncomputable def c1580 : VerifiedNonhalting4 := ⟨c1580M,
  GhostNGram.check_neverHalts c1580M c1580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1580t_closed)⟩
noncomputable def c1581M : Machine 4 := unpackMachine4 14134141497
noncomputable def c1581tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x611842d00008c20a04000007842d0001168ca06f59bf087e00000000ca040000f0828102ee8c46ad000045a759402ee3c46ad0000622d180000000006000bb80001800000001d652f5980037e0
noncomputable def c1581tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x177ae1189c7001788b6e7d77a80789c7000b84622880002311696000a01e22880058000b9f000b88b4e38005bf08c5d000a0000e380bba1f84555deb843f1340bb8df84550016000f1740000f11696
noncomputable def c1581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1613431766093) c1581tl c1581tr
noncomputable def c1581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x43f037e308c007846223c47087806fc45afc200018000), (unpackWindows 4 3 5 0x2eebbd40058000), c1581t⟩
theorem c1581tl_closed : every (GhostNGram.checkLocal c1581M c1581S 2) c1581tl.values = true := by
  decide +kernel
theorem c1581tr_closed : every (GhostNGram.checkLocal c1581M c1581S 2) c1581tr.values = true := by
  decide +kernel
theorem c1581t_closed : every (GhostNGram.checkLocal c1581M c1581S 2) c1581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1613431766093) c1581tl c1581tr (by decide +kernel) c1581tl_closed c1581tr_closed
noncomputable def c1581 : VerifiedNonhalting4 := ⟨c1581M,
  GhostNGram.check_neverHalts c1581M c1581S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1581t_closed)⟩
noncomputable def c1582M : Machine 4 := unpackMachine4 14195269497
noncomputable def c1582tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1d6d80000090c0000038930c0000005e24c30035b6000002430055d000003000000000000c018246000003006093400000c00955d00000300
noncomputable def c1582tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x55d00389b4c00f7624df5d0183dd8937d7406093400e26d30d6d87d094f240000224cb5450d6d80e24cf2475b6038933c91d6d87d094f24
noncomputable def c1582tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 185620) c1582tlll c1582tllr
noncomputable def c1582tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x935b0e24df6075b6000032570d6d88937c95c75b6224df257000007d094f540157435e26d31824d7d789b4c01575f5e26d30d6d80000c95c
noncomputable def c1582tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x6d824000388d400008930c5016d8240003846583dd0000d78824d6d78937d81575b5e24df606d824000b561000000000c501
noncomputable def c1582tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 377523567648608) c1582tlrl c1582tlrr
noncomputable def c1582tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 424742426811212) c1582tll c1582tlr
noncomputable def c1582trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x50e24cb0e6d83d37d789d4000500000b0e6098400002c39b60f0035e2750157624df41b400150000e27560954000389d4000f4df5e275
noncomputable def c1582trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x38935600001f5e24cf8d6d87d78933e75b61f5e24cf8d6d80d78933e35b6000e24c99d6d8003893266d82537d094d9d6d80d78933e
noncomputable def c1582trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 23054306062) c1582trll c1582trlr
noncomputable def c1582trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1b6090e24cd7f00054389374bc00155e24dd2f6d83c00e2753c001500001d2f0005537d095d9b609000006036d8240000343d825500001d2f
noncomputable def c1582trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x6d83d37d0765d575b4df5d88b0003d37d0765d575b0035d88b24d6c0003622d575b0000d88b24d6c00d7622c935b4df5d88b
noncomputable def c1582trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 481626327141759) c1582trrl c1582trrr
noncomputable def c1582tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 481624751379286) c1582trl c1582trr
noncomputable def c1582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 424744502939757) c1582tl c1582tr
noncomputable def c1582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 6 0x1f5e20d78800e28937d37d70035d78930e24d37d00000c0000), (unpackWindows 12 3 6 0x1575575b24d6dd6d835b61825500055b60f0003d824d6d8240000), c1582t⟩
theorem c1582tlll_closed : every (GhostNGram.checkLocal c1582M c1582S 2) c1582tlll.values = true := by
  decide +kernel
theorem c1582tllr_closed : every (GhostNGram.checkLocal c1582M c1582S 2) c1582tllr.values = true := by
  decide +kernel
theorem c1582tll_closed : every (GhostNGram.checkLocal c1582M c1582S 2) c1582tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 185620) c1582tlll c1582tllr (by decide +kernel) c1582tlll_closed c1582tllr_closed
theorem c1582tlrl_closed : every (GhostNGram.checkLocal c1582M c1582S 2) c1582tlrl.values = true := by
  decide +kernel
theorem c1582tlrr_closed : every (GhostNGram.checkLocal c1582M c1582S 2) c1582tlrr.values = true := by
  decide +kernel
theorem c1582tlr_closed : every (GhostNGram.checkLocal c1582M c1582S 2) c1582tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 377523567648608) c1582tlrl c1582tlrr (by decide +kernel) c1582tlrl_closed c1582tlrr_closed
theorem c1582tl_closed : every (GhostNGram.checkLocal c1582M c1582S 2) c1582tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 424742426811212) c1582tll c1582tlr (by decide +kernel) c1582tll_closed c1582tlr_closed
theorem c1582trll_closed : every (GhostNGram.checkLocal c1582M c1582S 2) c1582trll.values = true := by
  decide +kernel
theorem c1582trlr_closed : every (GhostNGram.checkLocal c1582M c1582S 2) c1582trlr.values = true := by
  decide +kernel
theorem c1582trl_closed : every (GhostNGram.checkLocal c1582M c1582S 2) c1582trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 23054306062) c1582trll c1582trlr (by decide +kernel) c1582trll_closed c1582trlr_closed
theorem c1582trrl_closed : every (GhostNGram.checkLocal c1582M c1582S 2) c1582trrl.values = true := by
  decide +kernel
theorem c1582trrr_closed : every (GhostNGram.checkLocal c1582M c1582S 2) c1582trrr.values = true := by
  decide +kernel
theorem c1582trr_closed : every (GhostNGram.checkLocal c1582M c1582S 2) c1582trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 481626327141759) c1582trrl c1582trrr (by decide +kernel) c1582trrl_closed c1582trrr_closed
theorem c1582tr_closed : every (GhostNGram.checkLocal c1582M c1582S 2) c1582tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 481624751379286) c1582trl c1582trr (by decide +kernel) c1582trl_closed c1582trr_closed
theorem c1582t_closed : every (GhostNGram.checkLocal c1582M c1582S 2) c1582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 424744502939757) c1582tl c1582tr (by decide +kernel) c1582tl_closed c1582tr_closed
noncomputable def c1582 : VerifiedNonhalting4 := ⟨c1582M,
  GhostNGram.check_neverHalts c1582M c1582S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1582t_closed)⟩
noncomputable def c1583M : Machine 4 := unpackMachine4 14323269497
noncomputable def c1583tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x26f93e62a000069a7794026e03e62a0000474d180000000006000fb800018000003d346000000007794
noncomputable def c1583tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3ef93e555400069a328103ee03e5555f7a9f27cc803ef98eaad0000655d4bc7dea001f3200000003281
noncomputable def c1583tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 67512019636) c1583tll c1583tlr
noncomputable def c1583tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x127caafddf7a800396b7dea7cc65ac0078f4db9f001e7cabb780078000b9f001f1d36e7ef5900f93c6000198e9a98000007a6be000a3d34e380049f31d5d000a0000e3af59000038e000b1d34e3af5964f93c6
noncomputable def c1583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2013281629) c1583tl c1583tr
noncomputable def c1583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xcc7401eb27c80f93e631d347a69f2a3e4e001c0018000), (unpackWindows 5 3 5 0x1f77dea003c0048000), c1583t⟩
theorem c1583tll_closed : every (GhostNGram.checkLocal c1583M c1583S 2) c1583tll.values = true := by
  decide +kernel
theorem c1583tlr_closed : every (GhostNGram.checkLocal c1583M c1583S 2) c1583tlr.values = true := by
  decide +kernel
theorem c1583tl_closed : every (GhostNGram.checkLocal c1583M c1583S 2) c1583tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 67512019636) c1583tll c1583tlr (by decide +kernel) c1583tll_closed c1583tlr_closed
theorem c1583tr_closed : every (GhostNGram.checkLocal c1583M c1583S 2) c1583tr.values = true := by
  decide +kernel
theorem c1583t_closed : every (GhostNGram.checkLocal c1583M c1583S 2) c1583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2013281629) c1583tl c1583tr (by decide +kernel) c1583tl_closed c1583tr_closed
noncomputable def c1583 : VerifiedNonhalting4 := ⟨c1583M,
  GhostNGram.check_neverHalts c1583M c1583S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1583t_closed)⟩
noncomputable def c1584M : Machine 4 := unpackMachine4 14515269497
noncomputable def c1584tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cffc0c3cf0f00f000c3c30fcc3cf0
noncomputable def c1584tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c43f133343fc03f0cfcf3f3ffc
noncomputable def c1584tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1584tll c1584tlr
noncomputable def c1584trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0333f8ffef00cf3eff34c3e0cfbf3e
noncomputable def c1584trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcf3fff0cc3ff0fff3f
noncomputable def c1584tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c1584trl c1584trr
noncomputable def c1584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1584tl c1584tr
noncomputable def c1584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1584t⟩
theorem c1584tll_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584tll.values = true := by
  decide +kernel
theorem c1584tlr_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584tlr.values = true := by
  decide +kernel
theorem c1584tl_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1584tll c1584tlr (by decide +kernel) c1584tll_closed c1584tlr_closed
theorem c1584trl_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584trl.values = true := by
  decide +kernel
theorem c1584trr_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584trr.values = true := by
  decide +kernel
theorem c1584tr_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c1584trl c1584trr (by decide +kernel) c1584trl_closed c1584trr_closed
theorem c1584t_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1584tl c1584tr (by decide +kernel) c1584tl_closed c1584tr_closed
noncomputable def c1584 : VerifiedNonhalting4 := ⟨c1584M,
  GhostNGram.check_neverHalts c1584M c1584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1584t_closed)⟩
noncomputable def c1585M : Machine 4 := unpackMachine4 14579269497
noncomputable def c1585tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3c3cfcf00fc03c3cf000c3c30fcc3ff0
noncomputable def c1585tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf334f0dfc34ccd0fc4c0d0ff3ffc03c7c0d
noncomputable def c1585tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1585tll c1585tlr
noncomputable def c1585trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00ff3e33f8ffef0f833eff3403e30f8f3e
noncomputable def c1585trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0fcf3ff30ffc330fff3f
noncomputable def c1585tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16131) c1585trl c1585trr
noncomputable def c1585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1585tl c1585tr
noncomputable def c1585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1585t⟩
theorem c1585tll_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585tll.values = true := by
  decide +kernel
theorem c1585tlr_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585tlr.values = true := by
  decide +kernel
theorem c1585tl_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1585tll c1585tlr (by decide +kernel) c1585tll_closed c1585tlr_closed
theorem c1585trl_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585trl.values = true := by
  decide +kernel
theorem c1585trr_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585trr.values = true := by
  decide +kernel
theorem c1585tr_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16131) c1585trl c1585trr (by decide +kernel) c1585trl_closed c1585trr_closed
theorem c1585t_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1585tl c1585tr (by decide +kernel) c1585tl_closed c1585tr_closed
noncomputable def c1585 : VerifiedNonhalting4 := ⟨c1585M,
  GhostNGram.check_neverHalts c1585M c1585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1585t_closed)⟩
noncomputable def c1586M : Machine 4 := unpackMachine4 14643269497
noncomputable def c1586tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcffc3c3cfcf00f000c3c30fcc3cf0
noncomputable def c1586tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd3337ccd3f340f1f3f03fcfff03f1
noncomputable def c1586tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1586tll c1586tlr
noncomputable def c1586trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc33ffbc03fc0ff3ef0f833e3cf8cfe
noncomputable def c1586trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f30ffc3f3cfccff
noncomputable def c1586tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16323) c1586trl c1586trr
noncomputable def c1586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1586tl c1586tr
noncomputable def c1586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1586t⟩
theorem c1586tll_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tll.values = true := by
  decide +kernel
theorem c1586tlr_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tlr.values = true := by
  decide +kernel
theorem c1586tl_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1586tll c1586tlr (by decide +kernel) c1586tll_closed c1586tlr_closed
theorem c1586trl_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586trl.values = true := by
  decide +kernel
theorem c1586trr_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586trr.values = true := by
  decide +kernel
theorem c1586tr_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16323) c1586trl c1586trr (by decide +kernel) c1586trl_closed c1586trr_closed
theorem c1586t_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1586tl c1586tr (by decide +kernel) c1586tl_closed c1586tr_closed
noncomputable def c1586 : VerifiedNonhalting4 := ⟨c1586M,
  GhostNGram.check_neverHalts c1586M c1586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1586t_closed)⟩
noncomputable def c1587M : Machine 4 := unpackMachine4 14707269497
noncomputable def c1587tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcffc3c3cfcf00f000c3c30fcc3cf0
noncomputable def c1587tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccdf3340f1f3f03fcfff03f1
noncomputable def c1587tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1587tll c1587tlr
noncomputable def c1587trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc33ffbc03fc0ff3e30f833e3cf8cfe
noncomputable def c1587trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f30ffc3f3cfccff
noncomputable def c1587tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16323) c1587trl c1587trr
noncomputable def c1587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1587tl c1587tr
noncomputable def c1587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1587t⟩
theorem c1587tll_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587tll.values = true := by
  decide +kernel
theorem c1587tlr_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587tlr.values = true := by
  decide +kernel
theorem c1587tl_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1587tll c1587tlr (by decide +kernel) c1587tll_closed c1587tlr_closed
theorem c1587trl_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587trl.values = true := by
  decide +kernel
theorem c1587trr_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587trr.values = true := by
  decide +kernel
theorem c1587tr_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16323) c1587trl c1587trr (by decide +kernel) c1587trl_closed c1587trr_closed
theorem c1587t_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1587tl c1587tr (by decide +kernel) c1587tl_closed c1587tr_closed
noncomputable def c1587 : VerifiedNonhalting4 := ⟨c1587M,
  GhostNGram.check_neverHalts c1587M c1587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1587t_closed)⟩
noncomputable def c1588M : Machine 4 := unpackMachine4 14835269497
noncomputable def c1588tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcffc3c3cfcf00f000c3c30fcc3cf0
noncomputable def c1588tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccdf3340f1f3f03fcfff03f1
noncomputable def c1588tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1588tll c1588tlr
noncomputable def c1588trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33ffbc33fccff3e30f833e3cf8cfe
noncomputable def c1588trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f30ffc3f3cfccff
noncomputable def c1588tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c1588trl c1588trr
noncomputable def c1588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1588tl c1588tr
noncomputable def c1588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1588t⟩
theorem c1588tll_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588tll.values = true := by
  decide +kernel
theorem c1588tlr_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588tlr.values = true := by
  decide +kernel
theorem c1588tl_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1588tll c1588tlr (by decide +kernel) c1588tll_closed c1588tlr_closed
theorem c1588trl_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588trl.values = true := by
  decide +kernel
theorem c1588trr_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588trr.values = true := by
  decide +kernel
theorem c1588tr_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c1588trl c1588trr (by decide +kernel) c1588trl_closed c1588trr_closed
theorem c1588t_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1588tl c1588tr (by decide +kernel) c1588tl_closed c1588tr_closed
noncomputable def c1588 : VerifiedNonhalting4 := ⟨c1588M,
  GhostNGram.check_neverHalts c1588M c1588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1588t_closed)⟩
noncomputable def c1589M : Machine 4 := unpackMachine4 14899269497
noncomputable def c1589tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xfb80d95d403ef18f2ad0000478d5bc03ee01f2ad2ebb8231898baef18c62600fb823cab4baee000226000000097940001c6a5e500000f8d180000000006000fb800018000011e34602ebb8011898
noncomputable def c1589tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x78003e5dbd6608c4d16f59c631345bd660000d1400071a3281bd660000c36f5980113457eef18c63c1fbb82318f002ef18c63c1fbb80118f0001f1e377700bb80118f002ee08c63c00000003281
noncomputable def c1589tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 67583710676) c1589tll c1589tlr
noncomputable def c1589trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1f7a8226cce000001f1af9f7a8006cce000118f1ab8002c78d48e03ee08f1ab80fbc63c6ae000a0001239f75c631e5d03f718c79740fd8231e5d001608c7975f758231e5d001718c79740028f8d48e
noncomputable def c1589trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1f7ac6319f37dea00467cdf7a82319f37dd7189af9df758006be77dd6089af9df7a80039f3001718f2edc005823cbb703f608f2edc0078f8dba7001f18f1bb80078000ba7001f1e36e9c0fdc63cbb7
noncomputable def c1589tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2163260681422) c1589trl c1589trr
noncomputable def c1589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2161845018205) c1589tl c1589tr
noncomputable def c1589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x463c047801f2318823100231e347c6c626044c00180018000), (unpackWindows 7 3 5 0x7ec0fbbef5001efbac0058000), c1589t⟩
theorem c1589tll_closed : every (GhostNGram.checkLocal c1589M c1589S 2) c1589tll.values = true := by
  decide +kernel
theorem c1589tlr_closed : every (GhostNGram.checkLocal c1589M c1589S 2) c1589tlr.values = true := by
  decide +kernel
theorem c1589tl_closed : every (GhostNGram.checkLocal c1589M c1589S 2) c1589tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 67583710676) c1589tll c1589tlr (by decide +kernel) c1589tll_closed c1589tlr_closed
theorem c1589trl_closed : every (GhostNGram.checkLocal c1589M c1589S 2) c1589trl.values = true := by
  decide +kernel
theorem c1589trr_closed : every (GhostNGram.checkLocal c1589M c1589S 2) c1589trr.values = true := by
  decide +kernel
theorem c1589tr_closed : every (GhostNGram.checkLocal c1589M c1589S 2) c1589tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2163260681422) c1589trl c1589trr (by decide +kernel) c1589trl_closed c1589trr_closed
theorem c1589t_closed : every (GhostNGram.checkLocal c1589M c1589S 2) c1589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2161845018205) c1589tl c1589tr (by decide +kernel) c1589tl_closed c1589tr_closed
noncomputable def c1589 : VerifiedNonhalting4 := ⟨c1589M,
  GhostNGram.check_neverHalts c1589M c1589S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1589t_closed)⟩
noncomputable def c1590M : Machine 4 := unpackMachine4 15027269497
noncomputable def c1590tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcffc3c3cfcf00f000c3c30fcc3cf0
noncomputable def c1590tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccdf3340f1f3f03fcfff03f1
noncomputable def c1590tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1590tll c1590tlr
noncomputable def c1590trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33ffbc33fccff3e30f833e3cf8cfe
noncomputable def c1590trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f30ffc3f3cfccff
noncomputable def c1590tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c1590trl c1590trr
noncomputable def c1590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1590tl c1590tr
noncomputable def c1590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1590t⟩
theorem c1590tll_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590tll.values = true := by
  decide +kernel
theorem c1590tlr_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590tlr.values = true := by
  decide +kernel
theorem c1590tl_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1590tll c1590tlr (by decide +kernel) c1590tll_closed c1590tlr_closed
theorem c1590trl_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590trl.values = true := by
  decide +kernel
theorem c1590trr_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590trr.values = true := by
  decide +kernel
theorem c1590tr_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c1590trl c1590trr (by decide +kernel) c1590trl_closed c1590trr_closed
theorem c1590t_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1590tl c1590tr (by decide +kernel) c1590tl_closed c1590tr_closed
noncomputable def c1590 : VerifiedNonhalting4 := ⟨c1590M,
  GhostNGram.check_neverHalts c1590M c1590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1590t_closed)⟩
noncomputable def c1591M : Machine 4 := unpackMachine4 15155269497
noncomputable def c1591tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcffc3c3cfcf00f000c3c30fcc3cf0
noncomputable def c1591tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd0fc4ccdf337ffcf3f03fc3ff00f1
noncomputable def c1591tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1591tll c1591tlr
noncomputable def c1591trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33ffbc33fccff3e30f833e3cf8cfe
noncomputable def c1591trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f30ffc3f3cfccff
noncomputable def c1591tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c1591trl c1591trr
noncomputable def c1591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1591tl c1591tr
noncomputable def c1591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1591t⟩
theorem c1591tll_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591tll.values = true := by
  decide +kernel
theorem c1591tlr_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591tlr.values = true := by
  decide +kernel
theorem c1591tl_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1591tll c1591tlr (by decide +kernel) c1591tll_closed c1591tlr_closed
theorem c1591trl_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591trl.values = true := by
  decide +kernel
theorem c1591trr_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591trr.values = true := by
  decide +kernel
theorem c1591tr_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c1591trl c1591trr (by decide +kernel) c1591trl_closed c1591trr_closed
theorem c1591t_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1591tl c1591tr (by decide +kernel) c1591tl_closed c1591tr_closed
noncomputable def c1591 : VerifiedNonhalting4 := ⟨c1591M,
  GhostNGram.check_neverHalts c1591M c1591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1591t_closed)⟩
noncomputable def c1592M : Machine 4 := unpackMachine4 15219269497
noncomputable def c1592tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcffc3c3cfcf00f000c3c30fcc3cf0
noncomputable def c1592tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccdf3340f1f3f03fcfff03f1
noncomputable def c1592tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1592tll c1592tlr
noncomputable def c1592trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33ffbc33fccff3e30f833e3cf8cfe
noncomputable def c1592trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f30ffc3f3cfccff
noncomputable def c1592tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c1592trl c1592trr
noncomputable def c1592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1592tl c1592tr
noncomputable def c1592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1592t⟩
theorem c1592tll_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tll.values = true := by
  decide +kernel
theorem c1592tlr_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tlr.values = true := by
  decide +kernel
theorem c1592tl_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1592tll c1592tlr (by decide +kernel) c1592tll_closed c1592tlr_closed
theorem c1592trl_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592trl.values = true := by
  decide +kernel
theorem c1592trr_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592trr.values = true := by
  decide +kernel
theorem c1592tr_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c1592trl c1592trr (by decide +kernel) c1592trl_closed c1592trr_closed
theorem c1592t_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1592tl c1592tr (by decide +kernel) c1592tl_closed c1592tr_closed
noncomputable def c1592 : VerifiedNonhalting4 := ⟨c1592M,
  GhostNGram.check_neverHalts c1592M c1592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1592t_closed)⟩
noncomputable def c1593M : Machine 4 := unpackMachine4 15283269497
noncomputable def c1593tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3c3cfcf00fc03c3cf000c3c30fcc3ff0
noncomputable def c1593tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd3337ccd3f340f10ff0ffcfff03f1
noncomputable def c1593tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1593tll c1593tlr
noncomputable def c1593trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333ffbffef0cccfe0cf8f3efcfbcfe
noncomputable def c1593trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcf3fffccc3ff0fff3f
noncomputable def c1593tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1593trl c1593trr
noncomputable def c1593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1593tl c1593tr
noncomputable def c1593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1593t⟩
theorem c1593tll_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tll.values = true := by
  decide +kernel
theorem c1593tlr_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tlr.values = true := by
  decide +kernel
theorem c1593tl_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1593tll c1593tlr (by decide +kernel) c1593tll_closed c1593tlr_closed
theorem c1593trl_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593trl.values = true := by
  decide +kernel
theorem c1593trr_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593trr.values = true := by
  decide +kernel
theorem c1593tr_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1593trl c1593trr (by decide +kernel) c1593trl_closed c1593trr_closed
theorem c1593t_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1593tl c1593tr (by decide +kernel) c1593tl_closed c1593tr_closed
noncomputable def c1593 : VerifiedNonhalting4 := ⟨c1593M,
  GhostNGram.check_neverHalts c1593M c1593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1593t_closed)⟩
noncomputable def c1594M : Machine 4 := unpackMachine4 15347269497
noncomputable def c1594tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcffc3c3cfcf00f000c3c30fcc3cf0
noncomputable def c1594tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccdf3340f1f3f03fcfff03f1
noncomputable def c1594tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1594tll c1594tlr
noncomputable def c1594trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33ffbc33fccff3e30f833e3cf8cfe
noncomputable def c1594trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f30ffc3f3cfccff
noncomputable def c1594tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c1594trl c1594trr
noncomputable def c1594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1594tl c1594tr
noncomputable def c1594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1594t⟩
theorem c1594tll_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594tll.values = true := by
  decide +kernel
theorem c1594tlr_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594tlr.values = true := by
  decide +kernel
theorem c1594tl_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1594tll c1594tlr (by decide +kernel) c1594tll_closed c1594tlr_closed
theorem c1594trl_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594trl.values = true := by
  decide +kernel
theorem c1594trr_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594trr.values = true := by
  decide +kernel
theorem c1594tr_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c1594trl c1594trr (by decide +kernel) c1594trl_closed c1594trr_closed
theorem c1594t_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1594tl c1594tr (by decide +kernel) c1594tl_closed c1594tr_closed
noncomputable def c1594 : VerifiedNonhalting4 := ⟨c1594M,
  GhostNGram.check_neverHalts c1594M c1594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1594t_closed)⟩
noncomputable def c1595M : Machine 4 := unpackMachine4 14132581497
noncomputable def c1595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff0f8c3ff008cfdf3f4c3e03c7cfcf0c40fc00c3c3033f3c3d
noncomputable def c1595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1595t⟩
theorem c1595t_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595t.values = true := by
  decide +kernel
noncomputable def c1595 : VerifiedNonhalting4 := ⟨c1595M,
  GhostNGram.check_neverHalts c1595M c1595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1595t_closed)⟩
noncomputable def c1596M : Machine 4 := unpackMachine4 14131341497
noncomputable def c1596tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9be63badf72af98eeb7dc9be6000df72af980037dc036a000df70000000769400003bc5a52af48000180000000006026f48000180036a00006000002ef1694
noncomputable def c1596tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5d775b59be601dd6f5f378003ba56d5e000ee9400000775b50000000ca040000eeb2819be6bbadf72af9aeeb7dc036abbadf700002eeb281
noncomputable def c1596tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 58668791772) c1596tll c1596tlr
noncomputable def c1596trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x68eebbd5001abbaef55f37aeebbcd6d5ebbaef340068003bd5036b75dd6f5f378eebbcd036a01dd6f66f9dd775bdabe775dd6f5b578eebbcd
noncomputable def c1596trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x68077ac7001b75deb1db5780779af7cdf75de6bdb57dd779af6d5e000123c0068000a9f000a01de2b8002dd778ae7cde000123df3780779af
noncomputable def c1596tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089550) c1596trl c1596trr
noncomputable def c1596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2953193158077) c1596tl c1596tr
noncomputable def c1596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2ebb80775dd63bac0018000), (unpackWindows 7 3 5 0x6d6af9cdf36d5ef9bc0068000), c1596t⟩
theorem c1596tll_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596tll.values = true := by
  decide +kernel
theorem c1596tlr_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596tlr.values = true := by
  decide +kernel
theorem c1596tl_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 58668791772) c1596tll c1596tlr (by decide +kernel) c1596tll_closed c1596tlr_closed
theorem c1596trl_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596trl.values = true := by
  decide +kernel
theorem c1596trr_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596trr.values = true := by
  decide +kernel
theorem c1596tr_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089550) c1596trl c1596trr (by decide +kernel) c1596trl_closed c1596trr_closed
theorem c1596t_closed : every (GhostNGram.checkLocal c1596M c1596S 2) c1596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2953193158077) c1596tl c1596tr (by decide +kernel) c1596tl_closed c1596tr_closed
noncomputable def c1596 : VerifiedNonhalting4 := ⟨c1596M,
  GhostNGram.check_neverHalts c1596M c1596S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1596t_closed)⟩
noncomputable def c1597M : Machine 4 := unpackMachine4 14195349497
noncomputable def c1597tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f133c7cf1fff03fc3ff00f133f3c3c03f3c3000c30300fc3cfc
noncomputable def c1597tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fcc3ff0ffcfffff83fe3ffbc3ef3f4c3e33fbc03
noncomputable def c1597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1597tl c1597tr
noncomputable def c1597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1597t⟩
theorem c1597tl_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597tl.values = true := by
  decide +kernel
theorem c1597tr_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597tr.values = true := by
  decide +kernel
theorem c1597t_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1597tl c1597tr (by decide +kernel) c1597tl_closed c1597tr_closed
noncomputable def c1597 : VerifiedNonhalting4 := ⟨c1597M,
  GhostNGram.check_neverHalts c1597M c1597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1597t_closed)⟩
noncomputable def c1598M : Machine 4 := unpackMachine4 14387349497
noncomputable def c1598tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff0f3fcfcff0f0fc003f300fcfc3f3fff0f3fc0fff003fc000303c0c3f030c3fc3f03c
noncomputable def c1598tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3f730fd3c3f7fff1f3fc4fff10c3f40ff1003c700f13fff3cffc0fff33ffcffff30ff1
noncomputable def c1598tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200700) c1598tll c1598tlr
noncomputable def c1598trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcfffbcffe0fff80ffe3cffbf3fec3ff833fec0ffbc3fe0c0fb3ffd3fff7fffd00ffb33fe
noncomputable def c1598trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffff3fff3fffff3ffccffcf3ff0fffff0ff0c0fff03ff000ffffe0000f0003fc00c33ff
noncomputable def c1598tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65534) c1598trl c1598trr
noncomputable def c1598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c1598tl c1598tr
noncomputable def c1598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1598t⟩
theorem c1598tll_closed : every (GhostNGram.checkLocal c1598M c1598S 2) c1598tll.values = true := by
  decide +kernel
theorem c1598tlr_closed : every (GhostNGram.checkLocal c1598M c1598S 2) c1598tlr.values = true := by
  decide +kernel
theorem c1598tl_closed : every (GhostNGram.checkLocal c1598M c1598S 2) c1598tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200700) c1598tll c1598tlr (by decide +kernel) c1598tll_closed c1598tlr_closed
theorem c1598trl_closed : every (GhostNGram.checkLocal c1598M c1598S 2) c1598trl.values = true := by
  decide +kernel
theorem c1598trr_closed : every (GhostNGram.checkLocal c1598M c1598S 2) c1598trr.values = true := by
  decide +kernel
theorem c1598tr_closed : every (GhostNGram.checkLocal c1598M c1598S 2) c1598tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65534) c1598trl c1598trr (by decide +kernel) c1598trl_closed c1598trr_closed
theorem c1598t_closed : every (GhostNGram.checkLocal c1598M c1598S 2) c1598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c1598tl c1598tr (by decide +kernel) c1598tl_closed c1598tr_closed
noncomputable def c1598 : VerifiedNonhalting4 := ⟨c1598M,
  GhostNGram.check_neverHalts c1598M c1598S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1598t_closed)⟩
noncomputable def c1599M : Machine 4 := unpackMachine4 14515349497
noncomputable def c1599tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f133f7ffc0ff0ffc03c7c3c03f03f000c3c3030f3cfc
noncomputable def c1599tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3ffffef00c3fe30f8cfe3ff8c3f
noncomputable def c1599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1599tl c1599tr
noncomputable def c1599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1599t⟩
theorem c1599tl_closed : every (GhostNGram.checkLocal c1599M c1599S 1) c1599tl.values = true := by
  decide +kernel
theorem c1599tr_closed : every (GhostNGram.checkLocal c1599M c1599S 1) c1599tr.values = true := by
  decide +kernel
theorem c1599t_closed : every (GhostNGram.checkLocal c1599M c1599S 1) c1599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1599tl c1599tr (by decide +kernel) c1599tl_closed c1599tr_closed
noncomputable def c1599 : VerifiedNonhalting4 := ⟨c1599M,
  GhostNGram.check_neverHalts c1599M c1599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1599t_closed)⟩
noncomputable def c1600M : Machine 4 := unpackMachine4 14579349497
noncomputable def c1600tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f4cfd0fc7ffc03c4c3d0ff00fcf3f03f000c3c30f0f0ffc
noncomputable def c1600tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fcc3ff0ffcfffff83fe3ff8cfe30f80fef3fbc03
noncomputable def c1600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1600tl c1600tr
noncomputable def c1600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1600t⟩
theorem c1600tl_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600tl.values = true := by
  decide +kernel
theorem c1600tr_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600tr.values = true := by
  decide +kernel
theorem c1600t_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1600tl c1600tr (by decide +kernel) c1600tl_closed c1600tr_closed
noncomputable def c1600 : VerifiedNonhalting4 := ⟨c1600M,
  GhostNGram.check_neverHalts c1600M c1600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1600t_closed)⟩
noncomputable def c1601M : Machine 4 := unpackMachine4 14643349497
noncomputable def c1601tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f133f7ffc0ff0ffc03c40fc33f03f000c3c30f0f3cfc
noncomputable def c1601tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff30ffc3ff3fcffefff8cfe30fbc3e0ffbc03
noncomputable def c1601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1601tl c1601tr
noncomputable def c1601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1601t⟩
theorem c1601tl_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601tl.values = true := by
  decide +kernel
theorem c1601tr_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601tr.values = true := by
  decide +kernel
theorem c1601t_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1601tl c1601tr (by decide +kernel) c1601tl_closed c1601tr_closed
noncomputable def c1601 : VerifiedNonhalting4 := ⟨c1601M,
  GhostNGram.check_neverHalts c1601M c1601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1601t_closed)⟩
noncomputable def c1602M : Machine 4 := unpackMachine4 14707349497
noncomputable def c1602tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4cfd3ff3ffc03c40fcf3f03f000c3c30f0f03fc
noncomputable def c1602tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3ffffef00c3fe30f8cfe3ff8c3f
noncomputable def c1602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1602tl c1602tr
noncomputable def c1602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1602t⟩
theorem c1602tl_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602tl.values = true := by
  decide +kernel
theorem c1602tr_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602tr.values = true := by
  decide +kernel
theorem c1602t_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1602tl c1602tr (by decide +kernel) c1602tl_closed c1602tr_closed
noncomputable def c1602 : VerifiedNonhalting4 := ⟨c1602M,
  GhostNGram.check_neverHalts c1602M c1602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1602t_closed)⟩
noncomputable def c1603M : Machine 4 := unpackMachine4 14835349497
noncomputable def c1603tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4cfd3ff3ffc03c40fcf3f03f000c3c30f0f03fc
noncomputable def c1603tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3ffffef0cc3fe30f8cfe3ff8c3f
noncomputable def c1603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1603tl c1603tr
noncomputable def c1603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1603t⟩
theorem c1603tl_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603tl.values = true := by
  decide +kernel
theorem c1603tr_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603tr.values = true := by
  decide +kernel
theorem c1603t_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1603tl c1603tr (by decide +kernel) c1603tl_closed c1603tr_closed
noncomputable def c1603 : VerifiedNonhalting4 := ⟨c1603M,
  GhostNGram.check_neverHalts c1603M c1603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1603t_closed)⟩
noncomputable def c1604M : Machine 4 := unpackMachine4 15027349497
noncomputable def c1604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4cfd3ff3ffc03c40fcf3f03f000c3c30f0f03fc
noncomputable def c1604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3ffffef0cc3fe30f8cfe3ff8c3f
noncomputable def c1604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1604tl c1604tr
noncomputable def c1604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1604t⟩
theorem c1604tl_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tl.values = true := by
  decide +kernel
theorem c1604tr_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tr.values = true := by
  decide +kernel
theorem c1604t_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1604tl c1604tr (by decide +kernel) c1604tl_closed c1604tr_closed
noncomputable def c1604 : VerifiedNonhalting4 := ⟨c1604M,
  GhostNGram.check_neverHalts c1604M c1604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1604t_closed)⟩
noncomputable def c1605M : Machine 4 := unpackMachine4 15155349497
noncomputable def c1605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f133f7ffc0ff0ffc03c40fc33f03f000c3c30f0f3cfc
noncomputable def c1605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3ffffef0cc3fe30f8cfe3ff8c3f
noncomputable def c1605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1605tl c1605tr
noncomputable def c1605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1605t⟩
theorem c1605tl_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605tl.values = true := by
  decide +kernel
theorem c1605tr_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605tr.values = true := by
  decide +kernel
theorem c1605t_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1605tl c1605tr (by decide +kernel) c1605tl_closed c1605tr_closed
noncomputable def c1605 : VerifiedNonhalting4 := ⟨c1605M,
  GhostNGram.check_neverHalts c1605M c1605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1605t_closed)⟩
noncomputable def c1606M : Machine 4 := unpackMachine4 15219349497
noncomputable def c1606tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4cfd3ff3ffc03c40fcf3f03f000c3c30f0f03fc
noncomputable def c1606tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3ffffef0cc3fe30f8cfe3ff8c3f
noncomputable def c1606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1606tl c1606tr
noncomputable def c1606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1606t⟩
theorem c1606tl_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606tl.values = true := by
  decide +kernel
theorem c1606tr_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606tr.values = true := by
  decide +kernel
theorem c1606t_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1606tl c1606tr (by decide +kernel) c1606tl_closed c1606tr_closed
noncomputable def c1606 : VerifiedNonhalting4 := ⟨c1606M,
  GhostNGram.check_neverHalts c1606M c1606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1606t_closed)⟩
noncomputable def c1607M : Machine 4 := unpackMachine4 15283349497
noncomputable def c1607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f40f13ff3ffc0fc40fcf3f03f000c3c30f0f03fc
noncomputable def c1607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3ffffef0cc3fe33fbcfe3ff8c3f
noncomputable def c1607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1607tl c1607tr
noncomputable def c1607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1607t⟩
theorem c1607tl_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607tl.values = true := by
  decide +kernel
theorem c1607tr_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607tr.values = true := by
  decide +kernel
theorem c1607t_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1607tl c1607tr (by decide +kernel) c1607tl_closed c1607tr_closed
noncomputable def c1607 : VerifiedNonhalting4 := ⟨c1607M,
  GhostNGram.check_neverHalts c1607M c1607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1607t_closed)⟩
noncomputable def c1608M : Machine 4 := unpackMachine4 15347349497
noncomputable def c1608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4cfd3ff3ffc03c40fcf3f03f000c3c30f0f03fc
noncomputable def c1608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3ffffef0cc3fe30f8cfe3ff8c3f
noncomputable def c1608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1608tl c1608tr
noncomputable def c1608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1608t⟩
theorem c1608tl_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tl.values = true := by
  decide +kernel
theorem c1608tr_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tr.values = true := by
  decide +kernel
theorem c1608t_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1608tl c1608tr (by decide +kernel) c1608tl_closed c1608tr_closed
noncomputable def c1608 : VerifiedNonhalting4 := ⟨c1608M,
  GhostNGram.check_neverHalts c1608M c1608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1608t_closed)⟩
noncomputable def c1609M : Machine 4 := unpackMachine4 14131357497
noncomputable def c1609t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0fcc3e30fc3ff33f7cfc03c40fc00c3c3033f3cfd
noncomputable def c1609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1609t⟩
theorem c1609t_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609t.values = true := by
  decide +kernel
noncomputable def c1609 : VerifiedNonhalting4 := ⟨c1609M,
  GhostNGram.check_neverHalts c1609M c1609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1609t_closed)⟩
noncomputable def c1610M : Machine 4 := unpackMachine4 15924165497
noncomputable def c1610t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff0fbc0230fbc03f0c4cfcf3f3c3c00c0c3c03f00f1
noncomputable def c1610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1610t⟩
theorem c1610t_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610t.values = true := by
  decide +kernel
noncomputable def c1610 : VerifiedNonhalting4 := ⟨c1610M,
  GhostNGram.check_neverHalts c1610M c1610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1610t_closed)⟩
noncomputable def c1611M : Machine 4 := unpackMachine4 15412397497
noncomputable def c1611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3ff008c3e00fc0f13034c3100c00fcf0c7c0d
noncomputable def c1611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1611t⟩
theorem c1611t_closed : every (GhostNGram.checkLocal c1611M c1611S 1) c1611t.values = true := by
  decide +kernel
noncomputable def c1611 : VerifiedNonhalting4 := ⟨c1611M,
  GhostNGram.check_neverHalts c1611M c1611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1611t_closed)⟩
noncomputable def c1612M : Machine 4 := unpackMachine4 15412477497
noncomputable def c1612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30f8c3f03fcc3df0f7c3100c00fc03c7c02
noncomputable def c1612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1612t⟩
theorem c1612t_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612t.values = true := by
  decide +kernel
noncomputable def c1612 : VerifiedNonhalting4 := ⟨c1612M,
  GhostNGram.check_neverHalts c1612M c1612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1612t_closed)⟩
noncomputable def c1613M : Machine 4 := unpackMachine4 15412485497
noncomputable def c1613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ffc0230fbc3ef3f3c3100c00fc33f00f1
noncomputable def c1613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1613t⟩
theorem c1613t_closed : every (GhostNGram.checkLocal c1613M c1613S 1) c1613t.values = true := by
  decide +kernel
noncomputable def c1613 : VerifiedNonhalting4 := ⟨c1613M,
  GhostNGram.check_neverHalts c1613M c1613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1613t_closed)⟩
noncomputable def c1614M : Machine 4 := unpackMachine4 15412989497
noncomputable def c1614tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc00fc0fc33f03fc30f033c3c3000c0c3003c3cf0
noncomputable def c1614tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc7c0d0fc73f13fc7c3103c4ffc0ff33fcfff30f1
noncomputable def c1614tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1614tll c1614tlr
noncomputable def c1614trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f8c3ec0cbc3200fb3cd3f37ccdc334ccd0f37fcd
noncomputable def c1614trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff30fccfff3ff3fe3ffbcfec3f8cfe0ffbffe
noncomputable def c1614tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1614trl c1614trr
noncomputable def c1614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1614tl c1614tr
noncomputable def c1614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1614t⟩
theorem c1614tll_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614tll.values = true := by
  decide +kernel
theorem c1614tlr_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614tlr.values = true := by
  decide +kernel
theorem c1614tl_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1614tll c1614tlr (by decide +kernel) c1614tll_closed c1614tlr_closed
theorem c1614trl_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614trl.values = true := by
  decide +kernel
theorem c1614trr_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614trr.values = true := by
  decide +kernel
theorem c1614tr_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1614trl c1614trr (by decide +kernel) c1614trl_closed c1614trr_closed
theorem c1614t_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1614tl c1614tr (by decide +kernel) c1614tl_closed c1614tr_closed
noncomputable def c1614 : VerifiedNonhalting4 := ⟨c1614M,
  GhostNGram.check_neverHalts c1614M c1614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1614t_closed)⟩
noncomputable def c1615M : Machine 4 := unpackMachine4 15413021497
noncomputable def c1615tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xdb80747150000e8d1c540003b0a281036e0000a04000000328100011a38a04059ba318d0016718c6340000000969400000000602e538000180016747463400598e8e8e0
noncomputable def c1615tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb18d26e80068000ba7000a0001238002d1d89aa000ae8d26e8002c631a4d001a3a3b174002d1d1a4d6dca000e87400051d8535000ae8c6935b728000382
noncomputable def c1615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73615125) c1615tl c1615tr
noncomputable def c1615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x28ec4634746801d2318ba31a3a23a380018000), (unpackWindows 5 3 5 0x1b7001adb940028000), c1615t⟩
theorem c1615tl_closed : every (GhostNGram.checkLocal c1615M c1615S 2) c1615tl.values = true := by
  decide +kernel
theorem c1615tr_closed : every (GhostNGram.checkLocal c1615M c1615S 2) c1615tr.values = true := by
  decide +kernel
theorem c1615t_closed : every (GhostNGram.checkLocal c1615M c1615S 2) c1615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73615125) c1615tl c1615tr (by decide +kernel) c1615tl_closed c1615tr_closed
noncomputable def c1615 : VerifiedNonhalting4 := ⟨c1615M,
  GhostNGram.check_neverHalts c1615M c1615S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1615t_closed)⟩
noncomputable def c1616M : Machine 4 := unpackMachine4 15413029497
noncomputable def c1616tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf13c3c4f0313f3f3fcfcfc0c7f0fc033f000fc000c3f0303c3f03cfc
noncomputable def c1616tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf33ffccfff03ffccf8303f0ccfff03e0ccfbf0323c337f0cd0c0f8f33e
noncomputable def c1616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c1616tl c1616tr
noncomputable def c1616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1616t⟩
theorem c1616tl_closed : every (GhostNGram.checkLocal c1616M c1616S 2) c1616tl.values = true := by
  decide +kernel
theorem c1616tr_closed : every (GhostNGram.checkLocal c1616M c1616S 2) c1616tr.values = true := by
  decide +kernel
theorem c1616t_closed : every (GhostNGram.checkLocal c1616M c1616S 2) c1616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c1616tl c1616tr (by decide +kernel) c1616tl_closed c1616tr_closed
noncomputable def c1616 : VerifiedNonhalting4 := ⟨c1616M,
  GhostNGram.check_neverHalts c1616M c1616S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1616t_closed)⟩
noncomputable def c1617M : Machine 4 := unpackMachine4 15413037497
noncomputable def c1617tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c40f133c4cfc00c3c3003f3cfc
noncomputable def c1617tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cffc3ef337c3230f8c3f
noncomputable def c1617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1617tl c1617tr
noncomputable def c1617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1617t⟩
theorem c1617tl_closed : every (GhostNGram.checkLocal c1617M c1617S 1) c1617tl.values = true := by
  decide +kernel
theorem c1617tr_closed : every (GhostNGram.checkLocal c1617M c1617S 1) c1617tr.values = true := by
  decide +kernel
theorem c1617t_closed : every (GhostNGram.checkLocal c1617M c1617S 1) c1617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1617tl c1617tr (by decide +kernel) c1617tl_closed c1617tr_closed
noncomputable def c1617 : VerifiedNonhalting4 := ⟨c1617M,
  GhostNGram.check_neverHalts c1617M c1617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1617t_closed)⟩
noncomputable def c1618M : Machine 4 := unpackMachine4 15413093497
noncomputable def c1618tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c310ff0ffcfff0cfc00c3c3003f3cfc
noncomputable def c1618tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33ffc32f0f4cfdf3f4c3e
noncomputable def c1618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1618tl c1618tr
noncomputable def c1618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1618t⟩
theorem c1618tl_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618tl.values = true := by
  decide +kernel
theorem c1618tr_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618tr.values = true := by
  decide +kernel
theorem c1618t_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1618tl c1618tr (by decide +kernel) c1618tl_closed c1618tr_closed
noncomputable def c1618 : VerifiedNonhalting4 := ⟨c1618M,
  GhostNGram.check_neverHalts c1618M c1618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1618t_closed)⟩
noncomputable def c1619M : Machine 4 := unpackMachine4 15413101497
noncomputable def c1619tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f43f1f0f4cfd0ff3c3100c3c3003f00f1
noncomputable def c1619tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3ff8c3f33fcc3e3ff7ffdf0c8cfe
noncomputable def c1619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1619tl c1619tr
noncomputable def c1619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1619t⟩
theorem c1619tl_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619tl.values = true := by
  decide +kernel
theorem c1619tr_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619tr.values = true := by
  decide +kernel
theorem c1619t_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1619tl c1619tr (by decide +kernel) c1619tl_closed c1619tr_closed
noncomputable def c1619 : VerifiedNonhalting4 := ⟨c1619M,
  GhostNGram.check_neverHalts c1619M c1619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1619t_closed)⟩
noncomputable def c1620M : Machine 4 := unpackMachine4 15413109497
noncomputable def c1620tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f43f1f0c40f1f0f43fc3ff03f000c3c3003f3ffc
noncomputable def c1620tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff30fccfff3fc3fe3ff8cfef0c8c3ef3fbffe
noncomputable def c1620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1620tl c1620tr
noncomputable def c1620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1620t⟩
theorem c1620tl_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620tl.values = true := by
  decide +kernel
theorem c1620tr_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620tr.values = true := by
  decide +kernel
theorem c1620t_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1620tl c1620tr (by decide +kernel) c1620tl_closed c1620tr_closed
noncomputable def c1620 : VerifiedNonhalting4 := ⟨c1620M,
  GhostNGram.check_neverHalts c1620M c1620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1620t_closed)⟩
noncomputable def c1621M : Machine 4 := unpackMachine4 15413117497
noncomputable def c1621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffcc3ff0c8c3e0ffc0f133f40fc00c3c30f0c7cfd
noncomputable def c1621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1621t⟩
theorem c1621t_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621t.values = true := by
  decide +kernel
noncomputable def c1621 : VerifiedNonhalting4 := ⟨c1621M,
  GhostNGram.check_neverHalts c1621M c1621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1621t_closed)⟩
noncomputable def c1622M : Machine 4 := unpackMachine4 15925445497
noncomputable def c1622t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f30fbc3ef00fc3103c4cfc00c00fcf3f3c32
noncomputable def c1622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1622t⟩
theorem c1622t_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622t.values = true := by
  decide +kernel
noncomputable def c1622 : VerifiedNonhalting4 := ⟨c1622M,
  GhostNGram.check_neverHalts c1622M c1622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1622t_closed)⟩
noncomputable def c1623M : Machine 4 := unpackMachine4 15413997497
noncomputable def c1623tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03c4cf1f3c7cfc00c00fc33f3c31
noncomputable def c1623tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ff0c8c3ef0fbc3f
noncomputable def c1623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1623tl c1623tr
noncomputable def c1623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1623t⟩
theorem c1623tl_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623tl.values = true := by
  decide +kernel
theorem c1623tr_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623tr.values = true := by
  decide +kernel
theorem c1623t_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1623tl c1623tr (by decide +kernel) c1623tl_closed c1623tr_closed
noncomputable def c1623 : VerifiedNonhalting4 := ⟨c1623M,
  GhostNGram.check_neverHalts c1623M c1623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1623t_closed)⟩
noncomputable def c1624M : Machine 4 := unpackMachine4 15414077497
noncomputable def c1624t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff30f8c3f0ffccfdf3f7c3100c00fc03c7c32
noncomputable def c1624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1624t⟩
theorem c1624t_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624t.values = true := by
  decide +kernel
noncomputable def c1624 : VerifiedNonhalting4 := ⟨c1624M,
  GhostNGram.check_neverHalts c1624M c1624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1624t_closed)⟩
noncomputable def c1625M : Machine 4 := unpackMachine4 15414093497
noncomputable def c1625tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf133c4ffcfff3c3133f3cfc00c303003f03fc
noncomputable def c1625tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3ff0fccfff0f8cfef037c3230fbcfe
noncomputable def c1625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1625tl c1625tr
noncomputable def c1625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1625t⟩
theorem c1625tl_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625tl.values = true := by
  decide +kernel
theorem c1625tr_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625tr.values = true := by
  decide +kernel
theorem c1625t_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1625tl c1625tr (by decide +kernel) c1625tl_closed c1625tr_closed
noncomputable def c1625 : VerifiedNonhalting4 := ⟨c1625M,
  GhostNGram.check_neverHalts c1625M c1625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1625t_closed)⟩
noncomputable def c1626M : Machine 4 := unpackMachine4 15414157497
noncomputable def c1626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffcfe30f8cfe30ffc0df0c40f13ff003003f03fcfff3c32
noncomputable def c1626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1626t⟩
theorem c1626t_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626t.values = true := by
  decide +kernel
noncomputable def c1626 : VerifiedNonhalting4 := ⟨c1626M,
  GhostNGram.check_neverHalts c1626M c1626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1626t_closed)⟩
noncomputable def c1627M : Machine 4 := unpackMachine4 15414237497
noncomputable def c1627t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff30fccff33fbc3230fbcfe03c7ffcf0c43fc00c00fc3ff3c3d
noncomputable def c1627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1627t⟩
theorem c1627t_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627t.values = true := by
  decide +kernel
noncomputable def c1627 : VerifiedNonhalting4 := ⟨c1627M,
  GhostNGram.check_neverHalts c1627M c1627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1627t_closed)⟩
noncomputable def c1628M : Machine 4 := unpackMachine4 15414309497
noncomputable def c1628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff30fcc3ef0fbc3ff037c3103c4cfc00c00fcf3f3c32
noncomputable def c1628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1628t⟩
theorem c1628t_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628t.values = true := by
  decide +kernel
noncomputable def c1628 : VerifiedNonhalting4 := ⟨c1628M,
  GhostNGram.check_neverHalts c1628M c1628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1628t_closed)⟩
noncomputable def c1629M : Machine 4 := unpackMachine4 15414389497
noncomputable def c1629t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff30fccff33fbc3230fbcfe03c7ffcf0c43fc00c00fc3ff3c3d
noncomputable def c1629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1629t⟩
theorem c1629t_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629t.values = true := by
  decide +kernel
noncomputable def c1629 : VerifiedNonhalting4 := ⟨c1629M,
  GhostNGram.check_neverHalts c1629M c1629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1629t_closed)⟩
noncomputable def c1630M : Machine 4 := unpackMachine4 17204165497
noncomputable def c1630t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3ef00c0f100c0c3c03f3c02
noncomputable def c1630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1630t⟩
theorem c1630t_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630t.values = true := by
  decide +kernel
noncomputable def c1630 : VerifiedNonhalting4 := ⟨c1630M,
  GhostNGram.check_neverHalts c1630M c1630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1630t_closed)⟩
noncomputable def c1631M : Machine 4 := unpackMachine4 17844165497
noncomputable def c1631tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c43fc3ff3ffc03f0cfc00c0c3cf0f3cfc
noncomputable def c1631tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33ffcfe30fbc3e33fbc33
noncomputable def c1631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1631tl c1631tr
noncomputable def c1631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1631t⟩
theorem c1631tl_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631tl.values = true := by
  decide +kernel
theorem c1631tr_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631tr.values = true := by
  decide +kernel
theorem c1631t_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1631tl c1631tr (by decide +kernel) c1631tl_closed c1631tr_closed
noncomputable def c1631 : VerifiedNonhalting4 := ⟨c1631M,
  GhostNGram.check_neverHalts c1631M c1631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1631t_closed)⟩
noncomputable def c1632M : Machine 4 := unpackMachine4 16692477497
noncomputable def c1632t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3e30fcc3d00c00fc03c7c02
noncomputable def c1632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1632t⟩
theorem c1632t_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632t.values = true := by
  decide +kernel
noncomputable def c1632 : VerifiedNonhalting4 := ⟨c1632M,
  GhostNGram.check_neverHalts c1632M c1632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1632t_closed)⟩
noncomputable def c1633M : Machine 4 := unpackMachine4 16692485497
noncomputable def c1633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30f8c3f03c403003f3c02
noncomputable def c1633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1633t⟩
theorem c1633t_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633t.values = true := by
  decide +kernel
noncomputable def c1633 : VerifiedNonhalting4 := ⟨c1633M,
  GhostNGram.check_neverHalts c1633M c1633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1633t_closed)⟩
noncomputable def c1634M : Machine 4 := unpackMachine4 16692989497
noncomputable def c1634tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc3fc3ff003f3cf000c3c3033c03f0
noncomputable def c1634tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd3337ccd0f340f10ff0ffcfff03f1
noncomputable def c1634tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1634tll c1634tlr
noncomputable def c1634trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fec3f8cfef3fbc3ef0cb03e30f80fe
noncomputable def c1634trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f3ffbffe30fccff
noncomputable def c1634tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c1634trl c1634trr
noncomputable def c1634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1634tl c1634tr
noncomputable def c1634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1634t⟩
theorem c1634tll_closed : every (GhostNGram.checkLocal c1634M c1634S 1) c1634tll.values = true := by
  decide +kernel
theorem c1634tlr_closed : every (GhostNGram.checkLocal c1634M c1634S 1) c1634tlr.values = true := by
  decide +kernel
theorem c1634tl_closed : every (GhostNGram.checkLocal c1634M c1634S 1) c1634tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1634tll c1634tlr (by decide +kernel) c1634tll_closed c1634tlr_closed
theorem c1634trl_closed : every (GhostNGram.checkLocal c1634M c1634S 1) c1634trl.values = true := by
  decide +kernel
theorem c1634trr_closed : every (GhostNGram.checkLocal c1634M c1634S 1) c1634trr.values = true := by
  decide +kernel
theorem c1634tr_closed : every (GhostNGram.checkLocal c1634M c1634S 1) c1634tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c1634trl c1634trr (by decide +kernel) c1634trl_closed c1634trr_closed
theorem c1634t_closed : every (GhostNGram.checkLocal c1634M c1634S 1) c1634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1634tl c1634tr (by decide +kernel) c1634tl_closed c1634tr_closed
noncomputable def c1634 : VerifiedNonhalting4 := ⟨c1634M,
  GhostNGram.check_neverHalts c1634M c1634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1634t_closed)⟩
noncomputable def c1635M : Machine 4 := unpackMachine4 16693021497
noncomputable def c1635tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f0fc3c3f3303fcc3ff303f0c3fc30000c0f030fc0c0f330
noncomputable def c1635tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0d00c340031030c400f13ffc3fff0ff3c0f3f0fcfc000fc
noncomputable def c1635tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64752) c1635tll c1635tlr
noncomputable def c1635trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffcd0c0c833cd3cf343fcd3c3343ccd03c343f0d0c334fccd
noncomputable def c1635trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0fc303e0f0f8303f3ccc83f320f0c8fc320ccc8ff32
noncomputable def c1635tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c1635trl c1635trr
noncomputable def c1635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c1635tl c1635tr
noncomputable def c1635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1635t⟩
theorem c1635tll_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635tll.values = true := by
  decide +kernel
theorem c1635tlr_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635tlr.values = true := by
  decide +kernel
theorem c1635tl_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64752) c1635tll c1635tlr (by decide +kernel) c1635tll_closed c1635tlr_closed
theorem c1635trl_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635trl.values = true := by
  decide +kernel
theorem c1635trr_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635trr.values = true := by
  decide +kernel
theorem c1635tr_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c1635trl c1635trr (by decide +kernel) c1635trl_closed c1635trr_closed
theorem c1635t_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c1635tl c1635tr (by decide +kernel) c1635tl_closed c1635tr_closed
noncomputable def c1635 : VerifiedNonhalting4 := ⟨c1635M,
  GhostNGram.check_neverHalts c1635M c1635S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1635t_closed)⟩
noncomputable def c1636M : Machine 4 := unpackMachine4 16693093497
noncomputable def c1636tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc00c3c3003f3cfc
noncomputable def c1636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffc3ef3f7c3230f8c3f
noncomputable def c1636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1636tl c1636tr
noncomputable def c1636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1636t⟩
theorem c1636tl_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636tl.values = true := by
  decide +kernel
theorem c1636tr_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636tr.values = true := by
  decide +kernel
theorem c1636t_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1636tl c1636tr (by decide +kernel) c1636tl_closed c1636tr_closed
noncomputable def c1636 : VerifiedNonhalting4 := ⟨c1636M,
  GhostNGram.check_neverHalts c1636M c1636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1636t_closed)⟩
noncomputable def c1637M : Machine 4 := unpackMachine4 16693101497
noncomputable def c1637tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff4ffd33f40f10fc7cfd3ff3cfc0ff00fc00c3c3033f3ffc
noncomputable def c1637tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff30ffc3ff3ffcfe3ffbc3ef0c8c3e33fbffe
noncomputable def c1637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1637tl c1637tr
noncomputable def c1637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1637t⟩
theorem c1637tl_closed : every (GhostNGram.checkLocal c1637M c1637S 1) c1637tl.values = true := by
  decide +kernel
theorem c1637tr_closed : every (GhostNGram.checkLocal c1637M c1637S 1) c1637tr.values = true := by
  decide +kernel
theorem c1637t_closed : every (GhostNGram.checkLocal c1637M c1637S 1) c1637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1637tl c1637tr (by decide +kernel) c1637tl_closed c1637tr_closed
noncomputable def c1637 : VerifiedNonhalting4 := ⟨c1637M,
  GhostNGram.check_neverHalts c1637M c1637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1637t_closed)⟩
noncomputable def c1638M : Machine 4 := unpackMachine4 16693109497
noncomputable def c1638tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f40f13ff3ffc0fc4cfcf3f03f000c3c3003f03fc
noncomputable def c1638tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff30ffc3ff3fc3fe3ff8cfe30fbc3ef3fbffe
noncomputable def c1638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1638tl c1638tr
noncomputable def c1638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1638t⟩
theorem c1638tl_closed : every (GhostNGram.checkLocal c1638M c1638S 1) c1638tl.values = true := by
  decide +kernel
theorem c1638tr_closed : every (GhostNGram.checkLocal c1638M c1638S 1) c1638tr.values = true := by
  decide +kernel
theorem c1638t_closed : every (GhostNGram.checkLocal c1638M c1638S 1) c1638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1638tl c1638tr (by decide +kernel) c1638tl_closed c1638tr_closed
noncomputable def c1638 : VerifiedNonhalting4 := ⟨c1638M,
  GhostNGram.check_neverHalts c1638M c1638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1638t_closed)⟩
noncomputable def c1639M : Machine 4 := unpackMachine4 16693117497
noncomputable def c1639tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f4ffcfff00f133f3cfc00c3c3003f03fc
noncomputable def c1639tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff3f8c3f30fbc3e33fbc3f
noncomputable def c1639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1639tl c1639tr
noncomputable def c1639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1639t⟩
theorem c1639tl_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639tl.values = true := by
  decide +kernel
theorem c1639tr_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639tr.values = true := by
  decide +kernel
theorem c1639t_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1639tl c1639tr (by decide +kernel) c1639tl_closed c1639tr_closed
noncomputable def c1639 : VerifiedNonhalting4 := ⟨c1639M,
  GhostNGram.check_neverHalts c1639M c1639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1639t_closed)⟩
noncomputable def c1640M : Machine 4 := unpackMachine4 17205445497
noncomputable def c1640t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fcc3ef0fbc03f3f00f100c00fc33f3c32
noncomputable def c1640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1640t⟩
theorem c1640t_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640t.values = true := by
  decide +kernel
noncomputable def c1640 : VerifiedNonhalting4 := ⟨c1640M,
  GhostNGram.check_neverHalts c1640M c1640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1640t_closed)⟩
noncomputable def c1641M : Machine 4 := unpackMachine4 17845445497
noncomputable def c1641tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323ff3ffc03c7cfc00c00fc33f03fc
noncomputable def c1641tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffc33f0f8cfef3f8c3f
noncomputable def c1641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1641tl c1641tr
noncomputable def c1641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1641t⟩
theorem c1641tl_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641tl.values = true := by
  decide +kernel
theorem c1641tr_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641tr.values = true := by
  decide +kernel
theorem c1641t_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1641tl c1641tr (by decide +kernel) c1641tl_closed c1641tr_closed
noncomputable def c1641 : VerifiedNonhalting4 := ⟨c1641M,
  GhostNGram.check_neverHalts c1641M c1641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1641t_closed)⟩
noncomputable def c1642M : Machine 4 := unpackMachine4 16694077497
noncomputable def c1642tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfdf0cbffc03c4cfdf3f03fc00c00fc33f0ffc
noncomputable def c1642tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff30ffc3ff0f8cfef3f8cff
noncomputable def c1642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1642tl c1642tr
noncomputable def c1642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1642t⟩
theorem c1642tl_closed : every (GhostNGram.checkLocal c1642M c1642S 1) c1642tl.values = true := by
  decide +kernel
theorem c1642tr_closed : every (GhostNGram.checkLocal c1642M c1642S 1) c1642tr.values = true := by
  decide +kernel
theorem c1642t_closed : every (GhostNGram.checkLocal c1642M c1642S 1) c1642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1642tl c1642tr (by decide +kernel) c1642tl_closed c1642tr_closed
noncomputable def c1642 : VerifiedNonhalting4 := ⟨c1642M,
  GhostNGram.check_neverHalts c1642M c1642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1642t_closed)⟩
noncomputable def c1643M : Machine 4 := unpackMachine4 16694085497
noncomputable def c1643tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ffcfff3cfc00c00fc33f03fc
noncomputable def c1643tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffcfe30fbc3e33f8c3f
noncomputable def c1643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1643tl c1643tr
noncomputable def c1643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1643t⟩
theorem c1643tl_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643tl.values = true := by
  decide +kernel
theorem c1643tr_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643tr.values = true := by
  decide +kernel
theorem c1643t_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1643tl c1643tr (by decide +kernel) c1643tl_closed c1643tr_closed
noncomputable def c1643 : VerifiedNonhalting4 := ⟨c1643M,
  GhostNGram.check_neverHalts c1643M c1643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1643t_closed)⟩
noncomputable def c1644M : Machine 4 := unpackMachine4 18164485497
noncomputable def c1644tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30020ff00f10fc4cfc00c00f003f3cfc
noncomputable def c1644tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff00cc3ff0ffc3ef00803e30f8cfe
noncomputable def c1644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1644tl c1644tr
noncomputable def c1644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1644t⟩
theorem c1644tl_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644tl.values = true := by
  decide +kernel
theorem c1644tr_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644tr.values = true := by
  decide +kernel
theorem c1644t_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1644tl c1644tr (by decide +kernel) c1644tl_closed c1644tr_closed
noncomputable def c1644 : VerifiedNonhalting4 := ⟨c1644M,
  GhostNGram.check_neverHalts c1644M c1644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1644t_closed)⟩
noncomputable def c1645M : Machine 4 := unpackMachine4 18166085497
noncomputable def c1645tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f3c80f10fc70320ff0ffc00c03f003f3ffc
noncomputable def c1645tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcfffffbc0333f83fe3ff8c3f
noncomputable def c1645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1645tl c1645tr
noncomputable def c1645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1645t⟩
theorem c1645tl_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645tl.values = true := by
  decide +kernel
theorem c1645tr_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645tr.values = true := by
  decide +kernel
theorem c1645t_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1645tl c1645tr (by decide +kernel) c1645tl_closed c1645tr_closed
noncomputable def c1645 : VerifiedNonhalting4 := ⟨c1645M,
  GhostNGram.check_neverHalts c1645M c1645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1645t_closed)⟩
noncomputable def c1646M : Machine 4 := unpackMachine4 18419269497
noncomputable def c1646tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d0ff00f10fc4cfc00c00f003f3cfc
noncomputable def c1646tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3ff0fccfe00f8c3ef0fbc03
noncomputable def c1646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1646tl c1646tr
noncomputable def c1646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1646t⟩
theorem c1646tl_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646tl.values = true := by
  decide +kernel
theorem c1646tr_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646tr.values = true := by
  decide +kernel
theorem c1646t_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1646tl c1646tr (by decide +kernel) c1646tl_closed c1646tr_closed
noncomputable def c1646 : VerifiedNonhalting4 := ⟨c1646M,
  GhostNGram.check_neverHalts c1646M c1646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1646t_closed)⟩
noncomputable def c1647M : Machine 4 := unpackMachine4 18419349497
noncomputable def c1647tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d30f80f10fc4c3d0ff0ffc00c03f003f3ffc
noncomputable def c1647tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff00cc3f33fbcfe3ffbc3f
noncomputable def c1647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1647tl c1647tr
noncomputable def c1647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1647t⟩
theorem c1647tl_closed : every (GhostNGram.checkLocal c1647M c1647S 1) c1647tl.values = true := by
  decide +kernel
theorem c1647tr_closed : every (GhostNGram.checkLocal c1647M c1647S 1) c1647tr.values = true := by
  decide +kernel
theorem c1647t_closed : every (GhostNGram.checkLocal c1647M c1647S 1) c1647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1647tl c1647tr (by decide +kernel) c1647tl_closed c1647tr_closed
noncomputable def c1647 : VerifiedNonhalting4 := ⟨c1647M,
  GhostNGram.check_neverHalts c1647M c1647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1647t_closed)⟩
noncomputable def c1648M : Machine 4 := unpackMachine4 18419357497
noncomputable def c1648t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fcc3d00c00fc03c4c3e
noncomputable def c1648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1648t⟩
theorem c1648t_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648t.values = true := by
  decide +kernel
noncomputable def c1648 : VerifiedNonhalting4 := ⟨c1648M,
  GhostNGram.check_neverHalts c1648M c1648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1648t_closed)⟩
noncomputable def c1649M : Machine 4 := unpackMachine4 18483205497
noncomputable def c1649t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf00cc3f03c403003f0c3e
noncomputable def c1649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1649t⟩
theorem c1649t_closed : every (GhostNGram.checkLocal c1649M c1649S 1) c1649t.values = true := by
  decide +kernel
noncomputable def c1649 : VerifiedNonhalting4 := ⟨c1649M,
  GhostNGram.check_neverHalts c1649M c1649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1649t_closed)⟩
noncomputable def c1650M : Machine 4 := unpackMachine4 18675269497
noncomputable def c1650tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcffc3c3cfcf00f000c3c30fcc3cf0
noncomputable def c1650tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccdf3340f1f3f03fcfff03f1
noncomputable def c1650tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1650tll c1650tlr
noncomputable def c1650trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33ffbc33fccff3e30f833e3cf8cfe
noncomputable def c1650trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f30ffc3f3cfccff
noncomputable def c1650tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c1650trl c1650trr
noncomputable def c1650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1650tl c1650tr
noncomputable def c1650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1650t⟩
theorem c1650tll_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650tll.values = true := by
  decide +kernel
theorem c1650tlr_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650tlr.values = true := by
  decide +kernel
theorem c1650tl_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1650tll c1650tlr (by decide +kernel) c1650tll_closed c1650tlr_closed
theorem c1650trl_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650trl.values = true := by
  decide +kernel
theorem c1650trr_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650trr.values = true := by
  decide +kernel
theorem c1650tr_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c1650trl c1650trr (by decide +kernel) c1650trl_closed c1650trr_closed
theorem c1650t_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1650tl c1650tr (by decide +kernel) c1650tl_closed c1650tr_closed
noncomputable def c1650 : VerifiedNonhalting4 := ⟨c1650M,
  GhostNGram.check_neverHalts c1650M c1650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1650t_closed)⟩
noncomputable def c1651M : Machine 4 := unpackMachine4 18675349497
noncomputable def c1651tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f7ffc03c43f103f03fc00c3c300fc0ffc
noncomputable def c1651tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcfffffbc3333f83fe3ff8c3f
noncomputable def c1651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1651tl c1651tr
noncomputable def c1651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1651t⟩
theorem c1651tl_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651tl.values = true := by
  decide +kernel
theorem c1651tr_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651tr.values = true := by
  decide +kernel
theorem c1651t_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1651tl c1651tr (by decide +kernel) c1651tl_closed c1651tr_closed
noncomputable def c1651 : VerifiedNonhalting4 := ⟨c1651M,
  GhostNGram.check_neverHalts c1651M c1651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1651t_closed)⟩
noncomputable def c1652M : Machine 4 := unpackMachine4 18740485497
noncomputable def c1652t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f30fbc3ef0cfc3103c4cfc00c00fcf3f3c02
noncomputable def c1652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1652t⟩
theorem c1652t_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652t.values = true := by
  decide +kernel
noncomputable def c1652 : VerifiedNonhalting4 := ⟨c1652M,
  GhostNGram.check_neverHalts c1652M c1652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1652t_closed)⟩
noncomputable def c1653M : Machine 4 := unpackMachine4 18742085497
noncomputable def c1653t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffc3333fbcfe30ffc32f0c40f13ff003003f03fcfff0c3e
noncomputable def c1653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1653t⟩
theorem c1653t_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653t.values = true := by
  decide +kernel
noncomputable def c1653 : VerifiedNonhalting4 := ⟨c1653M,
  GhostNGram.check_neverHalts c1653M c1653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1653t_closed)⟩
noncomputable def c1654M : Machine 4 := unpackMachine4 18804485497
noncomputable def c1654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fcc3ef0fbc33f3f00f100c00fc33f3c02
noncomputable def c1654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1654t⟩
theorem c1654t_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654t.values = true := by
  decide +kernel
noncomputable def c1654 : VerifiedNonhalting4 := ⟨c1654M,
  GhostNGram.check_neverHalts c1654M c1654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1654t_closed)⟩
noncomputable def c1655M : Machine 4 := unpackMachine4 18806085497
noncomputable def c1655t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccfff0cccfef3f8c3ff0cbffc03c43fc00c00fc3ff0c3e
noncomputable def c1655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1655t⟩
theorem c1655t_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655t.values = true := by
  decide +kernel
noncomputable def c1655 : VerifiedNonhalting4 := ⟨c1655M,
  GhostNGram.check_neverHalts c1655M c1655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1655t_closed)⟩
noncomputable def c1656M : Machine 4 := unpackMachine4 19059269497
noncomputable def c1656tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3e30f833e3f34ccdf337fcd03c7cfc0ff00fc00c00f033f03f1
noncomputable def c1656tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fcf3ffcffcff30ffcf3ffcfc3333f8ffefccfc3f
noncomputable def c1656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1656tl c1656tr
noncomputable def c1656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1656t⟩
theorem c1656tl_closed : every (GhostNGram.checkLocal c1656M c1656S 1) c1656tl.values = true := by
  decide +kernel
theorem c1656tr_closed : every (GhostNGram.checkLocal c1656M c1656S 1) c1656tr.values = true := by
  decide +kernel
theorem c1656t_closed : every (GhostNGram.checkLocal c1656M c1656S 1) c1656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1656tl c1656tr (by decide +kernel) c1656tl_closed c1656tr_closed
noncomputable def c1656 : VerifiedNonhalting4 := ⟨c1656M,
  GhostNGram.check_neverHalts c1656M c1656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1656t_closed)⟩
noncomputable def c1657M : Machine 4 := unpackMachine4 19059349497
noncomputable def c1657tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd30f80f10fc4cfd0ff0ffc00c03f003f3ffc
noncomputable def c1657tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0ccc3f0ff8ffefffbc3f
noncomputable def c1657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1657tl c1657tr
noncomputable def c1657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1657t⟩
theorem c1657tl_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657tl.values = true := by
  decide +kernel
theorem c1657tr_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657tr.values = true := by
  decide +kernel
theorem c1657t_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1657tl c1657tr (by decide +kernel) c1657tl_closed c1657tr_closed
noncomputable def c1657 : VerifiedNonhalting4 := ⟨c1657M,
  GhostNGram.check_neverHalts c1657M c1657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1657t_closed)⟩
noncomputable def c1658M : Machine 4 := unpackMachine4 19123205497
noncomputable def c1658t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff30ffcfef0cfc3f30fbffc03c43fc00c00fc3ff0cfe
noncomputable def c1658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1658t⟩
theorem c1658t_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658t.values = true := by
  decide +kernel
noncomputable def c1658 : VerifiedNonhalting4 := ⟨c1658M,
  GhostNGram.check_neverHalts c1658M c1658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1658t_closed)⟩
noncomputable def c1659M : Machine 4 := unpackMachine4 21939277497
noncomputable def c1659t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f30f830303c403003f00cd
noncomputable def c1659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1659t⟩
theorem c1659t_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659t.values = true := by
  decide +kernel
noncomputable def c1659 : VerifiedNonhalting4 := ⟨c1659M,
  GhostNGram.check_neverHalts c1659M c1659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1659t_closed)⟩
noncomputable def c1660M : Machine 4 := unpackMachine4 22579277497
noncomputable def c1660tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f80cd33340f100c00fc33f0cf1
noncomputable def c1660tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3f3cfbf3e0ccfc3f
noncomputable def c1660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1660tl c1660tr
noncomputable def c1660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1660t⟩
theorem c1660tl_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660tl.values = true := by
  decide +kernel
theorem c1660tr_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660tr.values = true := by
  decide +kernel
theorem c1660t_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1660tl c1660tr (by decide +kernel) c1660tl_closed c1660tr_closed
noncomputable def c1660 : VerifiedNonhalting4 := ⟨c1660M,
  GhostNGram.check_neverHalts c1660M c1660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1660t_closed)⟩
noncomputable def c1661M : Machine 4 := unpackMachine4 21811509497
noncomputable def c1661t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f08c3e03c403003f00fd
noncomputable def c1661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1661t⟩
theorem c1661t_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661t.values = true := by
  decide +kernel
noncomputable def c1661 : VerifiedNonhalting4 := ⟨c1661M,
  GhostNGram.check_neverHalts c1661M c1661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1661t_closed)⟩
noncomputable def c1662M : Machine 4 := unpackMachine4 21813109497
noncomputable def c1662tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfd0ff40f10fc40fd33f03fc00c03f003f0ffc
noncomputable def c1662tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff0ff8ffe0fc8c3e33f8c3f
noncomputable def c1662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1662tl c1662tr
noncomputable def c1662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1662t⟩
theorem c1662tl_closed : every (GhostNGram.checkLocal c1662M c1662S 1) c1662tl.values = true := by
  decide +kernel
theorem c1662tr_closed : every (GhostNGram.checkLocal c1662M c1662S 1) c1662tr.values = true := by
  decide +kernel
theorem c1662t_closed : every (GhostNGram.checkLocal c1662M c1662S 1) c1662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1662tl c1662tr (by decide +kernel) c1662tl_closed c1662tr_closed
noncomputable def c1662 : VerifiedNonhalting4 := ⟨c1662M,
  GhostNGram.check_neverHalts c1662M c1662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1662t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part179

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part179
noncomputable def c1663M : Machine 4 := unpackMachine4 24499229497
noncomputable def c1663tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf83f103343cd03f03fc00c00f00fc00f1
noncomputable def c1663tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0ff33fc3ff3ff83c303f8cfe0ff8c3f
noncomputable def c1663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1663tl c1663tr
noncomputable def c1663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1663t⟩
theorem c1663tl_closed : every (GhostNGram.checkLocal c1663M c1663S 1) c1663tl.values = true := by
  decide +kernel
theorem c1663tr_closed : every (GhostNGram.checkLocal c1663M c1663S 1) c1663tr.values = true := by
  decide +kernel
theorem c1663t_closed : every (GhostNGram.checkLocal c1663M c1663S 1) c1663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1663tl c1663tr (by decide +kernel) c1663tl_closed c1663tr_closed
noncomputable def c1663 : VerifiedNonhalting4 := ⟨c1663M,
  GhostNGram.check_neverHalts c1663M c1663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1663t_closed)⟩
noncomputable def c1664M : Machine 4 := unpackMachine4 24499277497
noncomputable def c1664t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0c0c3c330fc0cd00c00fc03c4c3e
noncomputable def c1664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1664t⟩
theorem c1664t_closed : every (GhostNGram.checkLocal c1664M c1664S 1) c1664t.values = true := by
  decide +kernel
noncomputable def c1664 : VerifiedNonhalting4 := ⟨c1664M,
  GhostNGram.check_neverHalts c1664M c1664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1664t_closed)⟩
noncomputable def c1665M : Machine 4 := unpackMachine4 24499309497
noncomputable def c1665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c330fc0fd00c00fc03c4c3e
noncomputable def c1665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1665t⟩
theorem c1665t_closed : every (GhostNGram.checkLocal c1665M c1665S 1) c1665t.values = true := by
  decide +kernel
noncomputable def c1665 : VerifiedNonhalting4 := ⟨c1665M,
  GhostNGram.check_neverHalts c1665M c1665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1665t_closed)⟩
noncomputable def c1666M : Machine 4 := unpackMachine4 24499317497
noncomputable def c1666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c330fc0fd00c00fc03c4c3e
noncomputable def c1666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1666t⟩
theorem c1666t_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666t.values = true := by
  decide +kernel
noncomputable def c1666 : VerifiedNonhalting4 := ⟨c1666M,
  GhostNGram.check_neverHalts c1666M c1666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1666t_closed)⟩
noncomputable def c1667M : Machine 4 := unpackMachine4 24820965497
noncomputable def c1667tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0c0fc30cfc83ff20c0f8fffc03cc4f0fc000c000fc3cff000f1
noncomputable def c1667tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffff3ff03ffc3ffffc3fc33fffc0fc00ff3c3fcf3ff
noncomputable def c1667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12351) c1667tl c1667tr
noncomputable def c1667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1667t⟩
theorem c1667tl_closed : every (GhostNGram.checkLocal c1667M c1667S 2) c1667tl.values = true := by
  decide +kernel
theorem c1667tr_closed : every (GhostNGram.checkLocal c1667M c1667S 2) c1667tr.values = true := by
  decide +kernel
theorem c1667t_closed : every (GhostNGram.checkLocal c1667M c1667S 2) c1667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12351) c1667tl c1667tr (by decide +kernel) c1667tl_closed c1667tr_closed
noncomputable def c1667 : VerifiedNonhalting4 := ⟨c1667M,
  GhostNGram.check_neverHalts c1667M c1667S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1667t_closed)⟩
noncomputable def c1668M : Machine 4 := unpackMachine4 24821285497
noncomputable def c1668tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f8cf23fc8c3e3ff033100c00fc33f00f1
noncomputable def c1668tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fffff83c330fccff
noncomputable def c1668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1668tl c1668tr
noncomputable def c1668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1668t⟩
theorem c1668tl_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668tl.values = true := by
  decide +kernel
theorem c1668tr_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668tr.values = true := by
  decide +kernel
theorem c1668t_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1668tl c1668tr (by decide +kernel) c1668tl_closed c1668tr_closed
noncomputable def c1668 : VerifiedNonhalting4 := ⟨c1668M,
  GhostNGram.check_neverHalts c1668M c1668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1668t_closed)⟩
noncomputable def c1669M : Machine 4 := unpackMachine4 24821445497
noncomputable def c1669t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fc0fff3fc3c33fc8c3e03c403003f033133c8c3f
noncomputable def c1669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1669t⟩
theorem c1669t_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669t.values = true := by
  decide +kernel
noncomputable def c1669 : VerifiedNonhalting4 := ⟨c1669M,
  GhostNGram.check_neverHalts c1669M c1669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1669t_closed)⟩
noncomputable def c1670M : Machine 4 := unpackMachine4 24883525497
noncomputable def c1670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff30fcffe0f0c0ff30f83f10c083fc00c00fc03c4cfe
noncomputable def c1670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1670t⟩
theorem c1670t_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670t.values = true := by
  decide +kernel
noncomputable def c1670 : VerifiedNonhalting4 := ⟨c1670M,
  GhostNGram.check_neverHalts c1670M c1670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1670t_closed)⟩
noncomputable def c1671M : Machine 4 := unpackMachine4 24885125497
noncomputable def c1671tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f8ff10cc8c3e3ff00f100c00fc33f0cf1
noncomputable def c1671tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fffff83c330fccff
noncomputable def c1671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1671tl c1671tr
noncomputable def c1671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1671t⟩
theorem c1671tl_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671tl.values = true := by
  decide +kernel
theorem c1671tr_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671tr.values = true := by
  decide +kernel
theorem c1671t_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1671tl c1671tr (by decide +kernel) c1671tl_closed c1671tr_closed
noncomputable def c1671 : VerifiedNonhalting4 := ⟨c1671M,
  GhostNGram.check_neverHalts c1671M c1671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1671t_closed)⟩
noncomputable def c1672M : Machine 4 := unpackMachine4 24885285497
noncomputable def c1672tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f8cf23fc8c3e3ff00f100c00fc33f0332
noncomputable def c1672tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fffff83c330fccff
noncomputable def c1672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1672tl c1672tr
noncomputable def c1672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1672t⟩
theorem c1672tl_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672tl.values = true := by
  decide +kernel
theorem c1672tr_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672tr.values = true := by
  decide +kernel
theorem c1672t_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1672tl c1672tr (by decide +kernel) c1672tl_closed c1672tr_closed
noncomputable def c1672 : VerifiedNonhalting4 := ⟨c1672M,
  GhostNGram.check_neverHalts c1672M c1672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1672t_closed)⟩
noncomputable def c1673M : Machine 4 := unpackMachine4 25075205497
noncomputable def c1673t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcff0fcc0f130f8cfc00c00fc3ff0c3f
noncomputable def c1673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1673t⟩
theorem c1673t_closed : every (GhostNGram.checkLocal c1673M c1673S 1) c1673t.values = true := by
  decide +kernel
noncomputable def c1673 : VerifiedNonhalting4 := ⟨c1673M,
  GhostNGram.check_neverHalts c1673M c1673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1673t_closed)⟩
noncomputable def c1674M : Machine 4 := unpackMachine4 25139229497
noncomputable def c1674tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3703e0fc4ccd0f340fc0ff03f000c0cf03fc00f1
noncomputable def c1674tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff30fc0ff33ff3fe3ff8cfe03fb0fe0ff83f3
noncomputable def c1674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1674tl c1674tr
noncomputable def c1674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1674t⟩
theorem c1674tl_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674tl.values = true := by
  decide +kernel
theorem c1674tr_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674tr.values = true := by
  decide +kernel
theorem c1674t_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1674tl c1674tr (by decide +kernel) c1674tl_closed c1674tr_closed
noncomputable def c1674 : VerifiedNonhalting4 := ⟨c1674M,
  GhostNGram.check_neverHalts c1674M c1674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1674t_closed)⟩
noncomputable def c1675M : Machine 4 := unpackMachine4 25139309497
noncomputable def c1675tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f8ffd30fbc3e3ff00f100c00fc33f0cfd
noncomputable def c1675tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0fccc3ff0fccff
noncomputable def c1675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c1675tl c1675tr
noncomputable def c1675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1675t⟩
theorem c1675tl_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675tl.values = true := by
  decide +kernel
theorem c1675tr_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675tr.values = true := by
  decide +kernel
theorem c1675t_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c1675tl c1675tr (by decide +kernel) c1675tl_closed c1675tr_closed
noncomputable def c1675 : VerifiedNonhalting4 := ⟨c1675M,
  GhostNGram.check_neverHalts c1675M c1675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1675t_closed)⟩
noncomputable def c1676M : Machine 4 := unpackMachine4 25139317497
noncomputable def c1676t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcff0fccffd30f80f100c00fc33f4c3f
noncomputable def c1676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1676t⟩
theorem c1676t_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676t.values = true := by
  decide +kernel
noncomputable def c1676 : VerifiedNonhalting4 := ⟨c1676M,
  GhostNGram.check_neverHalts c1676M c1676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1676t_closed)⟩
noncomputable def c1677M : Machine 4 := unpackMachine4 25524965497
noncomputable def c1677t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fc0fff3fc3f30fc8c3e3ff003003f0cfc03c4c3f
noncomputable def c1677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1677t⟩
theorem c1677t_closed : every (GhostNGram.checkLocal c1677M c1677S 1) c1677t.values = true := by
  decide +kernel
noncomputable def c1677 : VerifiedNonhalting4 := ⟨c1677M,
  GhostNGram.check_neverHalts c1677M c1677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1677t_closed)⟩
noncomputable def c1678M : Machine 4 := unpackMachine4 1331557577
noncomputable def c1678t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf0f08c3e03c403003f00cd
noncomputable def c1678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1678t⟩
theorem c1678t_closed : every (GhostNGram.checkLocal c1678M c1678S 1) c1678t.values = true := by
  decide +kernel
noncomputable def c1678 : VerifiedNonhalting4 := ⟨c1678M,
  GhostNGram.check_neverHalts c1678M c1678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1678t_closed)⟩
noncomputable def c1679M : Machine 4 := unpackMachine4 2611557577
noncomputable def c1679t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f08c3e0f0b0cd300b3c2c3c703103c70fc00c00fc00c40cd
noncomputable def c1679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1679t⟩
theorem c1679t_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679t.values = true := by
  decide +kernel
noncomputable def c1679 : VerifiedNonhalting4 := ⟨c1679M,
  GhostNGram.check_neverHalts c1679M c1679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1679t_closed)⟩
noncomputable def c1680M : Machine 4 := unpackMachine4 3891557577
noncomputable def c1680t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc230f83c20008c02cf080cd03c70f100c403003f30fcc0c70cd
noncomputable def c1680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1680t⟩
theorem c1680t_closed : every (GhostNGram.checkLocal c1680M c1680S 1) c1680t.values = true := by
  decide +kernel
noncomputable def c1680 : VerifiedNonhalting4 := ⟨c1680M,
  GhostNGram.check_neverHalts c1680M c1680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1680t_closed)⟩
noncomputable def c1681M : Machine 4 := unpackMachine4 7731557577
noncomputable def c1681t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf0f08c3e03c403003f00cd
noncomputable def c1681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1681t⟩
theorem c1681t_closed : every (GhostNGram.checkLocal c1681M c1681S 1) c1681t.values = true := by
  decide +kernel
noncomputable def c1681 : VerifiedNonhalting4 := ⟨c1681M,
  GhostNGram.check_neverHalts c1681M c1681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1681t_closed)⟩
noncomputable def c1682M : Machine 4 := unpackMachine4 9011557577
noncomputable def c1682t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f08c3e0f0b0cd300b3c2c3c703103c70fc00c00fc00c40cd
noncomputable def c1682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1682t⟩
theorem c1682t_closed : every (GhostNGram.checkLocal c1682M c1682S 1) c1682t.values = true := by
  decide +kernel
noncomputable def c1682 : VerifiedNonhalting4 := ⟨c1682M,
  GhostNGram.check_neverHalts c1682M c1682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1682t_closed)⟩
noncomputable def c1683M : Machine 4 := unpackMachine4 10291557577
noncomputable def c1683tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340f1c3c403100c00fcc3f3031
noncomputable def c1683tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc230f83c2000b002300b3c2
noncomputable def c1683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1683tl c1683tr
noncomputable def c1683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1683t⟩
theorem c1683tl_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683tl.values = true := by
  decide +kernel
theorem c1683tr_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683tr.values = true := by
  decide +kernel
theorem c1683t_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1683tl c1683tr (by decide +kernel) c1683tl_closed c1683tr_closed
noncomputable def c1683 : VerifiedNonhalting4 := ⟨c1683M,
  GhostNGram.check_neverHalts c1683M c1683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1683t_closed)⟩
noncomputable def c1684M : Machine 4 := unpackMachine4 14131557577
noncomputable def c1684t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c230f80f100c0c3003f00cd
noncomputable def c1684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1684t⟩
theorem c1684t_closed : every (GhostNGram.checkLocal c1684M c1684S 1) c1684t.values = true := by
  decide +kernel
noncomputable def c1684 : VerifiedNonhalting4 := ⟨c1684M,
  GhostNGram.check_neverHalts c1684M c1684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1684t_closed)⟩
noncomputable def c1685M : Machine 4 := unpackMachine4 15411557577
noncomputable def c1685tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340f1c3c703100c00fcc3f0c31
noncomputable def c1685tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc230fb3c2300bc020f08fc2
noncomputable def c1685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1685tl c1685tr
noncomputable def c1685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1685t⟩
theorem c1685tl_closed : every (GhostNGram.checkLocal c1685M c1685S 1) c1685tl.values = true := by
  decide +kernel
theorem c1685tr_closed : every (GhostNGram.checkLocal c1685M c1685S 1) c1685tr.values = true := by
  decide +kernel
theorem c1685t_closed : every (GhostNGram.checkLocal c1685M c1685S 1) c1685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1685tl c1685tr (by decide +kernel) c1685tl_closed c1685tr_closed
noncomputable def c1685 : VerifiedNonhalting4 := ⟨c1685M,
  GhostNGram.check_neverHalts c1685M c1685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1685t_closed)⟩
noncomputable def c1686M : Machine 4 := unpackMachine4 16691557577
noncomputable def c1686t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f803fcf08c020f08fc203340f1c3c70fc00c00fcc0c70cd
noncomputable def c1686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1686t⟩
theorem c1686t_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686t.values = true := by
  decide +kernel
noncomputable def c1686 : VerifiedNonhalting4 := ⟨c1686M,
  GhostNGram.check_neverHalts c1686M c1686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1686t_closed)⟩
noncomputable def c1687M : Machine 4 := unpackMachine4 20531557577
noncomputable def c1687t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc03f03fccfe0f08c3e3ff80cd03c43f103f003003c03f00ff03cd
noncomputable def c1687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1687t⟩
theorem c1687t_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687t.values = true := by
  decide +kernel
noncomputable def c1687 : VerifiedNonhalting4 := ⟨c1687M,
  GhostNGram.check_neverHalts c1687M c1687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1687t_closed)⟩
noncomputable def c1688M : Machine 4 := unpackMachine4 21811557577
noncomputable def c1688t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f0f08c3e03c403003f00cd
noncomputable def c1688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1688t⟩
theorem c1688t_closed : every (GhostNGram.checkLocal c1688M c1688S 1) c1688t.values = true := by
  decide +kernel
noncomputable def c1688 : VerifiedNonhalting4 := ⟨c1688M,
  GhostNGram.check_neverHalts c1688M c1688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1688t_closed)⟩
noncomputable def c1689M : Machine 4 := unpackMachine4 179597577
noncomputable def c1689t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3030f08c3e03c403003f00cd
noncomputable def c1689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1689t⟩
theorem c1689t_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689t.values = true := by
  decide +kernel
noncomputable def c1689 : VerifiedNonhalting4 := ⟨c1689M,
  GhostNGram.check_neverHalts c1689M c1689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1689t_closed)⟩
noncomputable def c1690M : Machine 4 := unpackMachine4 243597577
noncomputable def c1690tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd000b0f100340cd00c703100c00fcc3f00f1
noncomputable def c1690tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0c003c00c303cf08fc2030b0c20f08c3e
noncomputable def c1690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1690tl c1690tr
noncomputable def c1690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1690t⟩
theorem c1690tl_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690tl.values = true := by
  decide +kernel
theorem c1690tr_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690tr.values = true := by
  decide +kernel
theorem c1690t_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1690tl c1690tr (by decide +kernel) c1690tl_closed c1690tr_closed
noncomputable def c1690 : VerifiedNonhalting4 := ⟨c1690M,
  GhostNGram.check_neverHalts c1690M c1690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1690t_closed)⟩
noncomputable def c1691M : Machine 4 := unpackMachine4 499597577
noncomputable def c1691tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1030c4cc3130cc40031000c000fc303f0c031
noncomputable def c1691tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc008c0cd0c008cc0d00034c00d0303400cd
noncomputable def c1691tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c1691tll c1691tlr
noncomputable def c1691trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f833c2ccf0b30c2cf0083302ccc0803c2
noncomputable def c1691trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc0c03030cc0c30030f0fb3c3e0000f3003
noncomputable def c1691tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208958) c1691trl c1691trr
noncomputable def c1691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15362) c1691tl c1691tr
noncomputable def c1691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0xcc3300), c1691t⟩
theorem c1691tll_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691tll.values = true := by
  decide +kernel
theorem c1691tlr_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691tlr.values = true := by
  decide +kernel
theorem c1691tl_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c1691tll c1691tlr (by decide +kernel) c1691tll_closed c1691tlr_closed
theorem c1691trl_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691trl.values = true := by
  decide +kernel
theorem c1691trr_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691trr.values = true := by
  decide +kernel
theorem c1691tr_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208958) c1691trl c1691trr (by decide +kernel) c1691trl_closed c1691trr_closed
theorem c1691t_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15362) c1691tl c1691tr (by decide +kernel) c1691tl_closed c1691tr_closed
noncomputable def c1691 : VerifiedNonhalting4 := ⟨c1691M,
  GhostNGram.check_neverHalts c1691M c1691S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1691t_closed)⟩
noncomputable def c1692M : Machine 4 := unpackMachine4 563597577
noncomputable def c1692tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff0ffc03f30fc0ff03f0cfc30f000c00f033c0ff0
noncomputable def c1692tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330d03373f13fc700d03c70f1c0c4331ccc43f1
noncomputable def c1692tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1692tll c1692tlr
noncomputable def c1692trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfb03e0f0b3c23f08c023c080020f373cdc008cc2
noncomputable def c1692trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0fffe300c3030ffb3fe3cf8cfef3f8ffe
noncomputable def c1692tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1692trl c1692trr
noncomputable def c1692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1692tl c1692tr
noncomputable def c1692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1692t⟩
theorem c1692tll_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692tll.values = true := by
  decide +kernel
theorem c1692tlr_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692tlr.values = true := by
  decide +kernel
theorem c1692tl_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1692tll c1692tlr (by decide +kernel) c1692tll_closed c1692tlr_closed
theorem c1692trl_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692trl.values = true := by
  decide +kernel
theorem c1692trr_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692trr.values = true := by
  decide +kernel
theorem c1692tr_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1692trl c1692trr (by decide +kernel) c1692trl_closed c1692trr_closed
theorem c1692t_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1692tl c1692tr (by decide +kernel) c1692tl_closed c1692tr_closed
noncomputable def c1692 : VerifiedNonhalting4 := ⟨c1692M,
  GhostNGram.check_neverHalts c1692M c1692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1692t_closed)⟩
noncomputable def c1693M : Machine 4 := unpackMachine4 819597577
noncomputable def c1693tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc40f133c43f133f03fc00c03f003f0ffc
noncomputable def c1693tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc3fe3ffbffef0f8cfe0f343c230fbcfe
noncomputable def c1693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1693tl c1693tr
noncomputable def c1693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1693t⟩
theorem c1693tl_closed : every (GhostNGram.checkLocal c1693M c1693S 1) c1693tl.values = true := by
  decide +kernel
theorem c1693tr_closed : every (GhostNGram.checkLocal c1693M c1693S 1) c1693tr.values = true := by
  decide +kernel
theorem c1693t_closed : every (GhostNGram.checkLocal c1693M c1693S 1) c1693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1693tl c1693tr (by decide +kernel) c1693tl_closed c1693tr_closed
noncomputable def c1693 : VerifiedNonhalting4 := ⟨c1693M,
  GhostNGram.check_neverHalts c1693M c1693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1693t_closed)⟩
noncomputable def c1694M : Machine 4 := unpackMachine4 883597577
noncomputable def c1694tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf008cc203370cd30080f1c3c70fc00c00fcc0c700d
noncomputable def c1694tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf33fccfc330ccf333ff08c3e0f0b3c23f08c33
noncomputable def c1694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c1694tl c1694tr
noncomputable def c1694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1694t⟩
theorem c1694tl_closed : every (GhostNGram.checkLocal c1694M c1694S 1) c1694tl.values = true := by
  decide +kernel
theorem c1694tr_closed : every (GhostNGram.checkLocal c1694M c1694S 1) c1694tr.values = true := by
  decide +kernel
theorem c1694t_closed : every (GhostNGram.checkLocal c1694M c1694S 1) c1694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c1694tl c1694tr (by decide +kernel) c1694tl_closed c1694tr_closed
noncomputable def c1694 : VerifiedNonhalting4 := ⟨c1694M,
  GhostNGram.check_neverHalts c1694M c1694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1694t_closed)⟩
noncomputable def c1695M : Machine 4 := unpackMachine4 2611637577
noncomputable def c1695t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f8c0fcf08c020f08fc203f40f1c3c70fc00c00fcc0c70fd
noncomputable def c1695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1695t⟩
theorem c1695t_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695t.values = true := by
  decide +kernel
noncomputable def c1695 : VerifiedNonhalting4 := ⟨c1695M,
  GhostNGram.check_neverHalts c1695M c1695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1695t_closed)⟩
noncomputable def c1696M : Machine 4 := unpackMachine4 3891637577
noncomputable def c1696t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303cfc230f83c2c008c02cf080fd03c70f100c403003f30fcc0c70fd
noncomputable def c1696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1696t⟩
theorem c1696t_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696t.values = true := by
  decide +kernel
noncomputable def c1696 : VerifiedNonhalting4 := ⟨c1696M,
  GhostNGram.check_neverHalts c1696M c1696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1696t_closed)⟩
noncomputable def c1697M : Machine 4 := unpackMachine4 10291637577
noncomputable def c1697tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c20fc40fd0ff43fc00c00f003f00f1
noncomputable def c1697tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333ccfe30f833e3cf8ffe
noncomputable def c1697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1697tl c1697tr
noncomputable def c1697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1697t⟩
theorem c1697tl_closed : every (GhostNGram.checkLocal c1697M c1697S 1) c1697tl.values = true := by
  decide +kernel
theorem c1697tr_closed : every (GhostNGram.checkLocal c1697M c1697S 1) c1697tr.values = true := by
  decide +kernel
theorem c1697t_closed : every (GhostNGram.checkLocal c1697M c1697S 1) c1697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1697tl c1697tr (by decide +kernel) c1697tl_closed c1697tr_closed
noncomputable def c1697 : VerifiedNonhalting4 := ⟨c1697M,
  GhostNGram.check_neverHalts c1697M c1697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1697t_closed)⟩
noncomputable def c1698M : Machine 4 := unpackMachine4 14131637577
noncomputable def c1698t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ffcfd0f08c3e03c40fd00c3c3003f0cfd
noncomputable def c1698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1698t⟩
theorem c1698t_closed : every (GhostNGram.checkLocal c1698M c1698S 1) c1698t.values = true := by
  decide +kernel
noncomputable def c1698 : VerifiedNonhalting4 := ⟨c1698M,
  GhostNGram.check_neverHalts c1698M c1698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1698t_closed)⟩
noncomputable def c1699M : Machine 4 := unpackMachine4 15411637577
noncomputable def c1699tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40f1c3c703100c00fcc3f3c31
noncomputable def c1699tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fffc230fb3c2300bc020f08fc2
noncomputable def c1699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1699tl c1699tr
noncomputable def c1699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1699t⟩
theorem c1699tl_closed : every (GhostNGram.checkLocal c1699M c1699S 1) c1699tl.values = true := by
  decide +kernel
theorem c1699tr_closed : every (GhostNGram.checkLocal c1699M c1699S 1) c1699tr.values = true := by
  decide +kernel
theorem c1699t_closed : every (GhostNGram.checkLocal c1699M c1699S 1) c1699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1699tl c1699tr (by decide +kernel) c1699tl_closed c1699tr_closed
noncomputable def c1699 : VerifiedNonhalting4 := ⟨c1699M,
  GhostNGram.check_neverHalts c1699M c1699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1699t_closed)⟩
noncomputable def c1700M : Machine 4 := unpackMachine4 16691637577
noncomputable def c1700t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fffc230fb3c2f0083c23f0b0fdc3c40fdc0c403003f30fc03c4c02
noncomputable def c1700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1700t⟩
theorem c1700t_closed : every (GhostNGram.checkLocal c1700M c1700S 1) c1700t.values = true := by
  decide +kernel
noncomputable def c1700 : VerifiedNonhalting4 := ⟨c1700M,
  GhostNGram.check_neverHalts c1700M c1700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1700t_closed)⟩
noncomputable def c1701M : Machine 4 := unpackMachine4 20531637577
noncomputable def c1701t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f08c3e03c403003f00fd
noncomputable def c1701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1701t⟩
theorem c1701t_closed : every (GhostNGram.checkLocal c1701M c1701S 1) c1701t.values = true := by
  decide +kernel
noncomputable def c1701 : VerifiedNonhalting4 := ⟨c1701M,
  GhostNGram.check_neverHalts c1701M c1701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1701t_closed)⟩
noncomputable def c1702M : Machine 4 := unpackMachine4 21811637577
noncomputable def c1702t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f08c3e03c403003f00fd
noncomputable def c1702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1702t⟩
theorem c1702t_closed : every (GhostNGram.checkLocal c1702M c1702S 1) c1702t.values = true := by
  decide +kernel
noncomputable def c1702 : VerifiedNonhalting4 := ⟨c1702M,
  GhostNGram.check_neverHalts c1702M c1702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1702t_closed)⟩
noncomputable def c1703M : Machine 4 := unpackMachine4 23091637577
noncomputable def c1703tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff43f103f43fc00c03f003f00f1
noncomputable def c1703tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fc3fe30f80fe33f8ffe
noncomputable def c1703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1703tl c1703tr
noncomputable def c1703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1703t⟩
theorem c1703tl_closed : every (GhostNGram.checkLocal c1703M c1703S 1) c1703tl.values = true := by
  decide +kernel
theorem c1703tr_closed : every (GhostNGram.checkLocal c1703M c1703S 1) c1703tr.values = true := by
  decide +kernel
theorem c1703t_closed : every (GhostNGram.checkLocal c1703M c1703S 1) c1703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1703tl c1703tr (by decide +kernel) c1703tl_closed c1703tr_closed
noncomputable def c1703 : VerifiedNonhalting4 := ⟨c1703M,
  GhostNGram.check_neverHalts c1703M c1703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1703t_closed)⟩
noncomputable def c1704M : Machine 4 := unpackMachine4 499677577
noncomputable def c1704tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff733d03f70fd03c703d00c00fc0cc433d
noncomputable def c1704tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3030ccc30f0cc3e33083c23f08f3e
noncomputable def c1704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1704tl c1704tr
noncomputable def c1704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1704t⟩
theorem c1704tl_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704tl.values = true := by
  decide +kernel
theorem c1704tr_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704tr.values = true := by
  decide +kernel
theorem c1704t_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1704tl c1704tr (by decide +kernel) c1704tl_closed c1704tr_closed
noncomputable def c1704 : VerifiedNonhalting4 := ⟨c1704M,
  GhostNGram.check_neverHalts c1704M c1704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1704t_closed)⟩
noncomputable def c1705M : Machine 4 := unpackMachine4 563677577
noncomputable def c1705t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0f0cc3e0c083c233f83f103f43fc00c00fc03c43fd
noncomputable def c1705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1705t⟩
theorem c1705t_closed : every (GhostNGram.checkLocal c1705M c1705S 1) c1705t.values = true := by
  decide +kernel
noncomputable def c1705 : VerifiedNonhalting4 := ⟨c1705M,
  GhostNGram.check_neverHalts c1705M c1705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1705t_closed)⟩
noncomputable def c1706M : Machine 4 := unpackMachine4 2611853577
noncomputable def c1706t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0f08c3e03c403003f000d
noncomputable def c1706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1706t⟩
theorem c1706t_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706t.values = true := by
  decide +kernel
noncomputable def c1706 : VerifiedNonhalting4 := ⟨c1706M,
  GhostNGram.check_neverHalts c1706M c1706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1706t_closed)⟩
noncomputable def c1707M : Machine 4 := unpackMachine4 2611893577
noncomputable def c1707t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0f08c3e03c403003f000d
noncomputable def c1707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1707t⟩
theorem c1707t_closed : every (GhostNGram.checkLocal c1707M c1707S 1) c1707t.values = true := by
  decide +kernel
noncomputable def c1707 : VerifiedNonhalting4 := ⟨c1707M,
  GhostNGram.check_neverHalts c1707M c1707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1707t_closed)⟩
noncomputable def c1708M : Machine 4 := unpackMachine4 2611933577
noncomputable def c1708tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc43fc3ff00f130f00fc00c0c300fc0cfc
noncomputable def c1708tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c3fe3ff80cf30f80fe03f43fd0f08cfe
noncomputable def c1708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1708tl c1708tr
noncomputable def c1708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1708t⟩
theorem c1708tl_closed : every (GhostNGram.checkLocal c1708M c1708S 1) c1708tl.values = true := by
  decide +kernel
theorem c1708tr_closed : every (GhostNGram.checkLocal c1708M c1708S 1) c1708tr.values = true := by
  decide +kernel
theorem c1708t_closed : every (GhostNGram.checkLocal c1708M c1708S 1) c1708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1708tl c1708tr (by decide +kernel) c1708tl_closed c1708tr_closed
noncomputable def c1708 : VerifiedNonhalting4 := ⟨c1708M,
  GhostNGram.check_neverHalts c1708M c1708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1708t_closed)⟩
noncomputable def c1709M : Machine 4 := unpackMachine4 2611973577
noncomputable def c1709t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cffe033cc3e0ff43c233f803d03c43f103f003003c03f00ff00fd
noncomputable def c1709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1709t⟩
theorem c1709t_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709t.values = true := by
  decide +kernel
noncomputable def c1709 : VerifiedNonhalting4 := ⟨c1709M,
  GhostNGram.check_neverHalts c1709M c1709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1709t_closed)⟩
noncomputable def c1710M : Machine 4 := unpackMachine4 2611981577
noncomputable def c1710t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0f08c3e03c403003f003d
noncomputable def c1710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1710t⟩
theorem c1710t_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710t.values = true := by
  decide +kernel
noncomputable def c1710 : VerifiedNonhalting4 := ⟨c1710M,
  GhostNGram.check_neverHalts c1710M c1710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1710t_closed)⟩
noncomputable def c1711M : Machine 4 := unpackMachine4 3891845577
noncomputable def c1711t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cffe033ccfe30f80fe0ff83c203c43f103f003003c03f00ff003e
noncomputable def c1711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1711t⟩
theorem c1711t_closed : every (GhostNGram.checkLocal c1711M c1711S 1) c1711t.values = true := by
  decide +kernel
noncomputable def c1711 : VerifiedNonhalting4 := ⟨c1711M,
  GhostNGram.check_neverHalts c1711M c1711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1711t_closed)⟩
noncomputable def c1712M : Machine 4 := unpackMachine4 5299845577
noncomputable def c1712t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33c00f033c0033f08c3ec00c3c2c3c4c0200c403003f30fc03c73c2
noncomputable def c1712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1712t⟩
theorem c1712t_closed : every (GhostNGram.checkLocal c1712M c1712S 1) c1712t.values = true := by
  decide +kernel
noncomputable def c1712 : VerifiedNonhalting4 := ⟨c1712M,
  GhostNGram.check_neverHalts c1712M c1712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1712t_closed)⟩
noncomputable def c1713M : Machine 4 := unpackMachine4 5939845577
noncomputable def c1713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0b0f1f008c3100c00fcc3f00f1
noncomputable def c1713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33c00f033c0333f0bfc230fb033
noncomputable def c1713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1713tl c1713tr
noncomputable def c1713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1713t⟩
theorem c1713tl_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713tl.values = true := by
  decide +kernel
theorem c1713tr_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713tr.values = true := by
  decide +kernel
theorem c1713t_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1713tl c1713tr (by decide +kernel) c1713tl_closed c1713tr_closed
noncomputable def c1713 : VerifiedNonhalting4 := ⟨c1713M,
  GhostNGram.check_neverHalts c1713M c1713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1713t_closed)⟩
noncomputable def c1714M : Machine 4 := unpackMachine4 6003845577
noncomputable def c1714t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cf003c0cf00ccfc230fb0330f0b0f1300b0fc00c00fc03c73c2
noncomputable def c1714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1714t⟩
theorem c1714t_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714t.values = true := by
  decide +kernel
noncomputable def c1714 : VerifiedNonhalting4 := ⟨c1714M,
  GhostNGram.check_neverHalts c1714M c1714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1714t_closed)⟩
noncomputable def c1715M : Machine 4 := unpackMachine4 9075845577
noncomputable def c1715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c73313cc7f3130c7c3100c00fcc3f0331
noncomputable def c1715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33cc3ec00f00fcf08fc2330bcc20f0bfc2
noncomputable def c1715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1715tl c1715tr
noncomputable def c1715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1715t⟩
theorem c1715tl_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715tl.values = true := by
  decide +kernel
theorem c1715tr_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715tr.values = true := by
  decide +kernel
theorem c1715t_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1715tl c1715tr (by decide +kernel) c1715tl_closed c1715tr_closed
noncomputable def c1715 : VerifiedNonhalting4 := ⟨c1715M,
  GhostNGram.check_neverHalts c1715M c1715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1715t_closed)⟩
noncomputable def c1716M : Machine 4 := unpackMachine4 9139845577
noncomputable def c1716tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f1ccc4f31fcc4c31f0c70fc00c00fc00c4331
noncomputable def c1716tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf30fb003c03f3c23f0bcc2f008cc20f0bfc2
noncomputable def c1716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1716tl c1716tr
noncomputable def c1716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1716t⟩
theorem c1716tl_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716tl.values = true := by
  decide +kernel
theorem c1716tr_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716tr.values = true := by
  decide +kernel
theorem c1716t_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1716tl c1716tr (by decide +kernel) c1716tl_closed c1716tr_closed
noncomputable def c1716 : VerifiedNonhalting4 := ⟨c1716M,
  GhostNGram.check_neverHalts c1716M c1716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1716t_closed)⟩
noncomputable def c1717M : Machine 4 := unpackMachine4 9203845577
noncomputable def c1717tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c40023cc7f3103c7c310cc70fc00c00fc30c7331
noncomputable def c1717tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf000f003c03cfc2ff083c2330bcc2cf08c3e
noncomputable def c1717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1717tl c1717tr
noncomputable def c1717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1717t⟩
theorem c1717tl_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717tl.values = true := by
  decide +kernel
theorem c1717tr_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717tr.values = true := by
  decide +kernel
theorem c1717t_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1717tl c1717tr (by decide +kernel) c1717tl_closed c1717tr_closed
noncomputable def c1717 : VerifiedNonhalting4 := ⟨c1717M,
  GhostNGram.check_neverHalts c1717M c1717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1717t_closed)⟩
noncomputable def c1718M : Machine 4 := unpackMachine4 9779845577
noncomputable def c1718tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c73313cc7f3130c7c3100c00fcc3f0331
noncomputable def c1718tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33cc3ec0cf00fcf08fc2330bcc20f0bfc2
noncomputable def c1718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1718tl c1718tr
noncomputable def c1718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1718t⟩
theorem c1718tl_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718tl.values = true := by
  decide +kernel
theorem c1718tr_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718tr.values = true := by
  decide +kernel
theorem c1718t_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1718tl c1718tr (by decide +kernel) c1718tl_closed c1718tr_closed
noncomputable def c1718 : VerifiedNonhalting4 := ⟨c1718M,
  GhostNGram.check_neverHalts c1718M c1718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1718t_closed)⟩
noncomputable def c1719M : Machine 4 := unpackMachine4 9843845577
noncomputable def c1719tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c4c023cc7f3103c7c310cc70fc00c00fc30c7331
noncomputable def c1719tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33cc3ec0cf00fcf08fc2330bcc20f0bfc2
noncomputable def c1719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1719tl c1719tr
noncomputable def c1719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1719t⟩
theorem c1719tl_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719tl.values = true := by
  decide +kernel
theorem c1719tr_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719tr.values = true := by
  decide +kernel
theorem c1719t_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1719tl c1719tr (by decide +kernel) c1719tl_closed c1719tr_closed
noncomputable def c1719 : VerifiedNonhalting4 := ⟨c1719M,
  GhostNGram.check_neverHalts c1719M c1719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1719t_closed)⟩
noncomputable def c1720M : Machine 4 := unpackMachine4 9907845577
noncomputable def c1720tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c7c023cc7f3103c7c310cc70fc00c00fc30c7331
noncomputable def c1720tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf30cfc33c03ffc230fb3c2f3083c23f0b033
noncomputable def c1720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1720tl c1720tr
noncomputable def c1720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1720t⟩
theorem c1720tl_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720tl.values = true := by
  decide +kernel
theorem c1720tr_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720tr.values = true := by
  decide +kernel
theorem c1720t_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1720tl c1720tr (by decide +kernel) c1720tl_closed c1720tr_closed
noncomputable def c1720 : VerifiedNonhalting4 := ⟨c1720M,
  GhostNGram.check_neverHalts c1720M c1720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1720t_closed)⟩
noncomputable def c1721M : Machine 4 := unpackMachine4 10099845577
noncomputable def c1721tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c03f003f3cfc
noncomputable def c1721tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4cf1f3c7f31f0c43313cc40f1
noncomputable def c1721tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1721tll c1721tlr
noncomputable def c1721trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f8c3ef0f8fc2330bcc20f0bfc2
noncomputable def c1721trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3f00f3ffbffec0cc0cf
noncomputable def c1721tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1721trl c1721trr
noncomputable def c1721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1721tl c1721tr
noncomputable def c1721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1721t⟩
theorem c1721tll_closed : every (GhostNGram.checkLocal c1721M c1721S 1) c1721tll.values = true := by
  decide +kernel
theorem c1721tlr_closed : every (GhostNGram.checkLocal c1721M c1721S 1) c1721tlr.values = true := by
  decide +kernel
theorem c1721tl_closed : every (GhostNGram.checkLocal c1721M c1721S 1) c1721tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1721tll c1721tlr (by decide +kernel) c1721tll_closed c1721tlr_closed
theorem c1721trl_closed : every (GhostNGram.checkLocal c1721M c1721S 1) c1721trl.values = true := by
  decide +kernel
theorem c1721trr_closed : every (GhostNGram.checkLocal c1721M c1721S 1) c1721trr.values = true := by
  decide +kernel
theorem c1721tr_closed : every (GhostNGram.checkLocal c1721M c1721S 1) c1721tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1721trl c1721trr (by decide +kernel) c1721trl_closed c1721trr_closed
theorem c1721t_closed : every (GhostNGram.checkLocal c1721M c1721S 1) c1721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1721tl c1721tr (by decide +kernel) c1721tl_closed c1721tr_closed
noncomputable def c1721 : VerifiedNonhalting4 := ⟨c1721M,
  GhostNGram.check_neverHalts c1721M c1721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1721t_closed)⟩
noncomputable def c1722M : Machine 4 := unpackMachine4 10995845577
noncomputable def c1722tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc08ffc03c43f103f0cfc00c03f030f03fc
noncomputable def c1722tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf03cc3f3033c3fe30f80fe33f8ffe
noncomputable def c1722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1722tl c1722tr
noncomputable def c1722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1722t⟩
theorem c1722tl_closed : every (GhostNGram.checkLocal c1722M c1722S 1) c1722tl.values = true := by
  decide +kernel
theorem c1722tr_closed : every (GhostNGram.checkLocal c1722M c1722S 1) c1722tr.values = true := by
  decide +kernel
theorem c1722t_closed : every (GhostNGram.checkLocal c1722M c1722S 1) c1722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1722tl c1722tr (by decide +kernel) c1722tl_closed c1722tr_closed
noncomputable def c1722 : VerifiedNonhalting4 := ⟨c1722M,
  GhostNGram.check_neverHalts c1722M c1722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1722t_closed)⟩
noncomputable def c1723M : Machine 4 := unpackMachine4 11123845577
noncomputable def c1723t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc3e03cc30200c00fc03c43c2
noncomputable def c1723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1723t⟩
theorem c1723t_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723t.values = true := by
  decide +kernel
noncomputable def c1723 : VerifiedNonhalting4 := ⟨c1723M,
  GhostNGram.check_neverHalts c1723M c1723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1723t_closed)⟩
noncomputable def c1724M : Machine 4 := unpackMachine4 11187845577
noncomputable def c1724tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e0cf83020f0803e0ff00f100c00f003f03f1
noncomputable def c1724tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0cf333c3cf0fccc0f33f8ffe03ccf0f
noncomputable def c1724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1724tl c1724tr
noncomputable def c1724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1724t⟩
theorem c1724tl_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724tl.values = true := by
  decide +kernel
theorem c1724tr_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724tr.values = true := by
  decide +kernel
theorem c1724t_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1724tl c1724tr (by decide +kernel) c1724tl_closed c1724tr_closed
noncomputable def c1724 : VerifiedNonhalting4 := ⟨c1724M,
  GhostNGram.check_neverHalts c1724M c1724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1724t_closed)⟩
noncomputable def c1725M : Machine 4 := unpackMachine4 11699845577
noncomputable def c1725t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30f830303c403003f03c2
noncomputable def c1725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1725t⟩
theorem c1725t_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725t.values = true := by
  decide +kernel
noncomputable def c1725 : VerifiedNonhalting4 := ⟨c1725M,
  GhostNGram.check_neverHalts c1725M c1725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1725t_closed)⟩
noncomputable def c1726M : Machine 4 := unpackMachine4 12339845577
noncomputable def c1726tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc40f133c43f133f03fc00c03f003f0ffc
noncomputable def c1726tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fffe0ccc0cff3f83fe30fbc3e33f8ffe
noncomputable def c1726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1726tl c1726tr
noncomputable def c1726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1726t⟩
theorem c1726tl_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726tl.values = true := by
  decide +kernel
theorem c1726tr_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726tr.values = true := by
  decide +kernel
theorem c1726t_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1726tl c1726tr (by decide +kernel) c1726tl_closed c1726tr_closed
noncomputable def c1726 : VerifiedNonhalting4 := ⟨c1726M,
  GhostNGram.check_neverHalts c1726M c1726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1726t_closed)⟩
noncomputable def c1727M : Machine 4 := unpackMachine4 12403845577
noncomputable def c1727tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf08fc2330bcc20f0b0f1300b0fc00c00fc03c7c02
noncomputable def c1727tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33cf33fccf00ff0cc33330fb03330cf333
noncomputable def c1727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c1727tl c1727tr
noncomputable def c1727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1727t⟩
theorem c1727tl_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727tl.values = true := by
  decide +kernel
theorem c1727tr_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727tr.values = true := by
  decide +kernel
theorem c1727t_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c1727tl c1727tr (by decide +kernel) c1727tl_closed c1727tr_closed
noncomputable def c1727 : VerifiedNonhalting4 := ⟨c1727M,
  GhostNGram.check_neverHalts c1727M c1727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1727t_closed)⟩
noncomputable def c1728M : Machine 4 := unpackMachine4 14131845577
noncomputable def c1728tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c43fc3ff00fc00c03f030f0cfc
noncomputable def c1728tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcffe03fccfe0f08c3e03f83fe
noncomputable def c1728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1728tl c1728tr
noncomputable def c1728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1728t⟩
theorem c1728tl_closed : every (GhostNGram.checkLocal c1728M c1728S 1) c1728tl.values = true := by
  decide +kernel
theorem c1728tr_closed : every (GhostNGram.checkLocal c1728M c1728S 1) c1728tr.values = true := by
  decide +kernel
theorem c1728t_closed : every (GhostNGram.checkLocal c1728M c1728S 1) c1728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1728tl c1728tr (by decide +kernel) c1728tl_closed c1728tr_closed
noncomputable def c1728 : VerifiedNonhalting4 := ⟨c1728M,
  GhostNGram.check_neverHalts c1728M c1728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1728t_closed)⟩
noncomputable def c1729M : Machine 4 := unpackMachine4 15411909577
noncomputable def c1729tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd0fc4c0d3c343fc00c00f003f00f1
noncomputable def c1729tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33f8ffe03fc33e0f0803e30f8f3e
noncomputable def c1729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1729tl c1729tr
noncomputable def c1729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1729t⟩
theorem c1729tl_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729tl.values = true := by
  decide +kernel
theorem c1729tr_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729tr.values = true := by
  decide +kernel
theorem c1729t_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1729tl c1729tr (by decide +kernel) c1729tl_closed c1729tr_closed
noncomputable def c1729 : VerifiedNonhalting4 := ⟨c1729M,
  GhostNGram.check_neverHalts c1729M c1729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1729t_closed)⟩
noncomputable def c1730M : Machine 4 := unpackMachine4 15411933577
noncomputable def c1730tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c43fcfff00fc00c3c30f0f3cfc
noncomputable def c1730tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcffe03fcc3e33f4ffd0f08cfe
noncomputable def c1730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1730tl c1730tr
noncomputable def c1730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1730t⟩
theorem c1730tl_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730tl.values = true := by
  decide +kernel
theorem c1730tr_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730tr.values = true := by
  decide +kernel
theorem c1730t_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1730tl c1730tr (by decide +kernel) c1730tl_closed c1730tr_closed
noncomputable def c1730 : VerifiedNonhalting4 := ⟨c1730M,
  GhostNGram.check_neverHalts c1730M c1730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1730t_closed)⟩
noncomputable def c1731M : Machine 4 := unpackMachine4 15411973577
noncomputable def c1731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f08c3e03c403003f0c3d
noncomputable def c1731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1731t⟩
theorem c1731t_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731t.values = true := by
  decide +kernel
noncomputable def c1731 : VerifiedNonhalting4 := ⟨c1731M,
  GhostNGram.check_neverHalts c1731M c1731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1731t_closed)⟩
noncomputable def c1732M : Machine 4 := unpackMachine4 15411981577
noncomputable def c1732t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcffe03fcc3e3ff43c233f8cfd30f40fd03c403003f03fc0fc43fd
noncomputable def c1732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1732t⟩
theorem c1732t_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732t.values = true := by
  decide +kernel
noncomputable def c1732 : VerifiedNonhalting4 := ⟨c1732M,
  GhostNGram.check_neverHalts c1732M c1732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1732t_closed)⟩
noncomputable def c1733M : Machine 4 := unpackMachine4 15411989577
noncomputable def c1733tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43f130f43fc00c03f003f00f1
noncomputable def c1733tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcffe03fccfe0f08c3e03f83fe
noncomputable def c1733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1733tl c1733tr
noncomputable def c1733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1733t⟩
theorem c1733tl_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733tl.values = true := by
  decide +kernel
theorem c1733tr_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733tr.values = true := by
  decide +kernel
theorem c1733t_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1733tl c1733tr (by decide +kernel) c1733tl_closed c1733tr_closed
noncomputable def c1733 : VerifiedNonhalting4 := ⟨c1733M,
  GhostNGram.check_neverHalts c1733M c1733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1733t_closed)⟩
noncomputable def c1734M : Machine 4 := unpackMachine4 15411997577
noncomputable def c1734t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f08c3e03c403003f0c3d
noncomputable def c1734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1734t⟩
theorem c1734t_closed : every (GhostNGram.checkLocal c1734M c1734S 1) c1734t.values = true := by
  decide +kernel
noncomputable def c1734 : VerifiedNonhalting4 := ⟨c1734M,
  GhostNGram.check_neverHalts c1734M c1734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1734t_closed)⟩
noncomputable def c1735M : Machine 4 := unpackMachine4 16691845577
noncomputable def c1735t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30f80ff03c403003f03c2
noncomputable def c1735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1735t⟩
theorem c1735t_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735t.values = true := by
  decide +kernel
noncomputable def c1735 : VerifiedNonhalting4 := ⟨c1735M,
  GhostNGram.check_neverHalts c1735M c1735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1735t_closed)⟩
noncomputable def c1736M : Machine 4 := unpackMachine4 18035845577
noncomputable def c1736tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc43c233c7ffc03c7cf10ff0cfcf3f03f000c303003f0ffc
noncomputable def c1736tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff30ffffef00c3fef0f8cfe3ffbc3f
noncomputable def c1736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1736tl c1736tr
noncomputable def c1736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1736t⟩
theorem c1736tl_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736tl.values = true := by
  decide +kernel
theorem c1736tr_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736tr.values = true := by
  decide +kernel
theorem c1736t_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1736tl c1736tr (by decide +kernel) c1736tl_closed c1736tr_closed
noncomputable def c1736 : VerifiedNonhalting4 := ⟨c1736M,
  GhostNGram.check_neverHalts c1736M c1736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1736t_closed)⟩
noncomputable def c1737M : Machine 4 := unpackMachine4 18099845577
noncomputable def c1737tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c203c70f1300803100c00fcc3f3031
noncomputable def c1737tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3f03ff0033f0bfc230fbc03
noncomputable def c1737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1737tl c1737tr
noncomputable def c1737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1737t⟩
theorem c1737tl_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737tl.values = true := by
  decide +kernel
theorem c1737tr_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737tr.values = true := by
  decide +kernel
theorem c1737t_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1737tl c1737tr (by decide +kernel) c1737tl_closed c1737tr_closed
noncomputable def c1737 : VerifiedNonhalting4 := ⟨c1737M,
  GhostNGram.check_neverHalts c1737M c1737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1737t_closed)⟩
noncomputable def c1738M : Machine 4 := unpackMachine4 18163845577
noncomputable def c1738tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf08002c0080f100c00fcc3f30f1
noncomputable def c1738tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3f03fc0033f0bfc230fbc03
noncomputable def c1738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1738tl c1738tr
noncomputable def c1738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1738t⟩
theorem c1738tl_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738tl.values = true := by
  decide +kernel
theorem c1738tr_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738tr.values = true := by
  decide +kernel
theorem c1738t_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1738tl c1738tr (by decide +kernel) c1738tl_closed c1738tr_closed
noncomputable def c1738 : VerifiedNonhalting4 := ⟨c1738M,
  GhostNGram.check_neverHalts c1738M c1738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1738t_closed)⟩
noncomputable def c1739M : Machine 4 := unpackMachine4 18355845577
noncomputable def c1739tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3e03f83f1fff00f10f080fc0ff0c3c00c03f0f0f0ffc
noncomputable def c1739tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0fffc0330fcffef3f83fefffbc3f
noncomputable def c1739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1739tl c1739tr
noncomputable def c1739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1739t⟩
theorem c1739tl_closed : every (GhostNGram.checkLocal c1739M c1739S 1) c1739tl.values = true := by
  decide +kernel
theorem c1739tr_closed : every (GhostNGram.checkLocal c1739M c1739S 1) c1739tr.values = true := by
  decide +kernel
theorem c1739t_closed : every (GhostNGram.checkLocal c1739M c1739S 1) c1739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1739tl c1739tr (by decide +kernel) c1739tl_closed c1739tr_closed
noncomputable def c1739 : VerifiedNonhalting4 := ⟨c1739M,
  GhostNGram.check_neverHalts c1739M c1739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1739t_closed)⟩
noncomputable def c1740M : Machine 4 := unpackMachine4 18483845577
noncomputable def c1740t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fc3c200c00fc03c4c3e
noncomputable def c1740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1740t⟩
theorem c1740t_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740t.values = true := by
  decide +kernel
noncomputable def c1740 : VerifiedNonhalting4 := ⟨c1740M,
  GhostNGram.check_neverHalts c1740M c1740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1740t_closed)⟩
noncomputable def c1741M : Machine 4 := unpackMachine4 18739845577
noncomputable def c1741tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c203c70f1f008c3100c00fcc3f3c31
noncomputable def c1741tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3f03ff0333f0bfc230fbc33
noncomputable def c1741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1741tl c1741tr
noncomputable def c1741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1741t⟩
theorem c1741tl_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741tl.values = true := by
  decide +kernel
theorem c1741tr_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741tr.values = true := by
  decide +kernel
theorem c1741t_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1741tl c1741tr (by decide +kernel) c1741tl_closed c1741tr_closed
noncomputable def c1741 : VerifiedNonhalting4 := ⟨c1741M,
  GhostNGram.check_neverHalts c1741M c1741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1741t_closed)⟩
noncomputable def c1742M : Machine 4 := unpackMachine4 18803845577
noncomputable def c1742tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf08c02f0080f100c00fcc3f30f1
noncomputable def c1742tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3f03ff0333f0bfc230fbc33
noncomputable def c1742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1742tl c1742tr
noncomputable def c1742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1742t⟩
theorem c1742tl_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742tl.values = true := by
  decide +kernel
theorem c1742tr_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742tr.values = true := by
  decide +kernel
theorem c1742t_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1742tl c1742tr (by decide +kernel) c1742tl_closed c1742tr_closed
noncomputable def c1742 : VerifiedNonhalting4 := ⟨c1742M,
  GhostNGram.check_neverHalts c1742M c1742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1742t_closed)⟩
noncomputable def c1743M : Machine 4 := unpackMachine4 18995845577
noncomputable def c1743tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf08c3efff00f10fc7cfc0ff00fc00c03f033f0ffc
noncomputable def c1743tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0ffffe0ff8ffef0cc0ff
noncomputable def c1743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1743tl c1743tr
noncomputable def c1743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1743t⟩
theorem c1743tl_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743tl.values = true := by
  decide +kernel
theorem c1743tr_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743tr.values = true := by
  decide +kernel
theorem c1743t_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1743tl c1743tr (by decide +kernel) c1743tl_closed c1743tr_closed
noncomputable def c1743 : VerifiedNonhalting4 := ⟨c1743M,
  GhostNGram.check_neverHalts c1743M c1743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1743t_closed)⟩
noncomputable def c1744M : Machine 4 := unpackMachine4 19123845577
noncomputable def c1744tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fbcfe0fc43c230f8ffcfff00fc00c03f00ff00f1
noncomputable def c1744tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3f3ffbffef0cc0ff
noncomputable def c1744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1744tl c1744tr
noncomputable def c1744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1744t⟩
theorem c1744tl_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744tl.values = true := by
  decide +kernel
theorem c1744tr_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744tr.values = true := by
  decide +kernel
theorem c1744t_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1744tl c1744tr (by decide +kernel) c1744tl_closed c1744tr_closed
noncomputable def c1744 : VerifiedNonhalting4 := ⟨c1744M,
  GhostNGram.check_neverHalts c1744M c1744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1744t_closed)⟩
noncomputable def c1745M : Machine 4 := unpackMachine4 756357577
noncomputable def c1745tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4ffc0cc40f103f0cfc00c03f030f03fc
noncomputable def c1745tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3fe3ff80f330f80fe33083c23f08cfe
noncomputable def c1745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1745tl c1745tr
noncomputable def c1745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1745t⟩
theorem c1745tl_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745tl.values = true := by
  decide +kernel
theorem c1745tr_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745tr.values = true := by
  decide +kernel
theorem c1745t_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1745tl c1745tr (by decide +kernel) c1745tl_closed c1745tr_closed
noncomputable def c1745 : VerifiedNonhalting4 := ⟨c1745M,
  GhostNGram.check_neverHalts c1745M c1745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1745t_closed)⟩
noncomputable def c1746M : Machine 4 := unpackMachine4 116437577
noncomputable def c1746t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330cfc33f08cc20f08c3e03c73fc0cc40fc00c303cc3f033d
noncomputable def c1746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1746t⟩
theorem c1746t_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746t.values = true := by
  decide +kernel
noncomputable def c1746 : VerifiedNonhalting4 := ⟨c1746M,
  GhostNGram.check_neverHalts c1746M c1746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1746t_closed)⟩
noncomputable def c1747M : Machine 4 := unpackMachine4 756437577
noncomputable def c1747tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7ffc0cc7cfc00c3c3c03f03fc
noncomputable def c1747tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccffe33ccc3e33083c23f08cfe
noncomputable def c1747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1747tl c1747tr
noncomputable def c1747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1747t⟩
theorem c1747tl_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747tl.values = true := by
  decide +kernel
theorem c1747tr_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747tr.values = true := by
  decide +kernel
theorem c1747t_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1747tl c1747tr (by decide +kernel) c1747tl_closed c1747tr_closed
noncomputable def c1747 : VerifiedNonhalting4 := ⟨c1747M,
  GhostNGram.check_neverHalts c1747M c1747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1747t_closed)⟩
noncomputable def c1748M : Machine 4 := unpackMachine4 884437577
noncomputable def c1748tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33d330833103c43f133f03fc00c03f003f0ffc
noncomputable def c1748tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccffefff8cf333fbcfe3f08c3ef0f83fe
noncomputable def c1748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1748tl c1748tr
noncomputable def c1748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1748t⟩
theorem c1748tl_closed : every (GhostNGram.checkLocal c1748M c1748S 1) c1748tl.values = true := by
  decide +kernel
theorem c1748tr_closed : every (GhostNGram.checkLocal c1748M c1748S 1) c1748tr.values = true := by
  decide +kernel
theorem c1748t_closed : every (GhostNGram.checkLocal c1748M c1748S 1) c1748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1748tl c1748tr (by decide +kernel) c1748tl_closed c1748tr_closed
noncomputable def c1748 : VerifiedNonhalting4 := ⟨c1748M,
  GhostNGram.check_neverHalts c1748M c1748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1748t_closed)⟩
noncomputable def c1749M : Machine 4 := unpackMachine4 180645577
noncomputable def c1749t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cc3e33f8ffe03c43f100c00fc0ff03c2
noncomputable def c1749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1749t⟩
theorem c1749t_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749t.values = true := by
  decide +kernel
noncomputable def c1749 : VerifiedNonhalting4 := ⟨c1749M,
  GhostNGram.check_neverHalts c1749M c1749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1749t_closed)⟩
noncomputable def c1750M : Machine 4 := unpackMachine4 14388645577
noncomputable def c1750tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc403c203ff03ffc003c400fc0c3f00ff0000c003f00c0f033fc
noncomputable def c1750tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffc0fff00f0c0fc3003fc0ffe0fff803fe0c0f800fe0cff80f03
noncomputable def c1750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4034) c1750tl c1750tr
noncomputable def c1750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c1750t⟩
theorem c1750tl_closed : every (GhostNGram.checkLocal c1750M c1750S 2) c1750tl.values = true := by
  decide +kernel
theorem c1750tr_closed : every (GhostNGram.checkLocal c1750M c1750S 2) c1750tr.values = true := by
  decide +kernel
theorem c1750t_closed : every (GhostNGram.checkLocal c1750M c1750S 2) c1750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4034) c1750tl c1750tr (by decide +kernel) c1750tl_closed c1750tr_closed
noncomputable def c1750 : VerifiedNonhalting4 := ⟨c1750M,
  GhostNGram.check_neverHalts c1750M c1750S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1750t_closed)⟩
noncomputable def c1751M : Machine 4 := unpackMachine4 15860645577
noncomputable def c1751tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310ff0ffcfff0cfc00c03f003f3cfc
noncomputable def c1751tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c020fc7ff130080f1f0c4f31fcc7cf1
noncomputable def c1751tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1751tll c1751tlr
noncomputable def c1751trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfef0f8f3efcfbfc2fc0bcc20f08c3e
noncomputable def c1751trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f30ffc3f3cfc3030ff8ffefff803f
noncomputable def c1751tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1751trl c1751trr
noncomputable def c1751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1751tl c1751tr
noncomputable def c1751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1751t⟩
theorem c1751tll_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751tll.values = true := by
  decide +kernel
theorem c1751tlr_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751tlr.values = true := by
  decide +kernel
theorem c1751tl_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1751tll c1751tlr (by decide +kernel) c1751tll_closed c1751tlr_closed
theorem c1751trl_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751trl.values = true := by
  decide +kernel
theorem c1751trr_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751trr.values = true := by
  decide +kernel
theorem c1751tr_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1751trl c1751trr (by decide +kernel) c1751trl_closed c1751trr_closed
theorem c1751t_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1751tl c1751tr (by decide +kernel) c1751tl_closed c1751tr_closed
noncomputable def c1751 : VerifiedNonhalting4 := ⟨c1751M,
  GhostNGram.check_neverHalts c1751M c1751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1751t_closed)⟩
noncomputable def c1752M : Machine 4 := unpackMachine4 820645577
noncomputable def c1752tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13ff00f133c4cfc00c03f003f03fc
noncomputable def c1752tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3330ff8ffefff8cfe0f08c3ef0fbcfe
noncomputable def c1752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1752tl c1752tr
noncomputable def c1752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1752t⟩
theorem c1752tl_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752tl.values = true := by
  decide +kernel
theorem c1752tr_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752tr.values = true := by
  decide +kernel
theorem c1752t_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1752tl c1752tr (by decide +kernel) c1752tl_closed c1752tr_closed
noncomputable def c1752 : VerifiedNonhalting4 := ⟨c1752M,
  GhostNGram.check_neverHalts c1752M c1752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1752t_closed)⟩
noncomputable def c1753M : Machine 4 := unpackMachine4 16244645577
noncomputable def c1753tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff133080f133c43f133f03fc00c03f003f0ffc
noncomputable def c1753tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcffefff833333fbcfe3f08c3ef0f83fe
noncomputable def c1753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1753tl c1753tr
noncomputable def c1753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1753t⟩
theorem c1753tl_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753tl.values = true := by
  decide +kernel
theorem c1753tr_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753tr.values = true := by
  decide +kernel
theorem c1753t_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1753tl c1753tr (by decide +kernel) c1753tl_closed c1753tr_closed
noncomputable def c1753 : VerifiedNonhalting4 := ⟨c1753M,
  GhostNGram.check_neverHalts c1753M c1753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1753t_closed)⟩
noncomputable def c1754M : Machine 4 := unpackMachine4 18804645577
noncomputable def c1754tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c23f080f10fc4cc233f03fc00c03f003f0ffc
noncomputable def c1754tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc33333ccff30ff8ffef0f8cfef3fbffe
noncomputable def c1754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1754tl c1754tr
noncomputable def c1754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1754t⟩
theorem c1754tl_closed : every (GhostNGram.checkLocal c1754M c1754S 1) c1754tl.values = true := by
  decide +kernel
theorem c1754tr_closed : every (GhostNGram.checkLocal c1754M c1754S 1) c1754tr.values = true := by
  decide +kernel
theorem c1754t_closed : every (GhostNGram.checkLocal c1754M c1754S 1) c1754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1754tl c1754tr (by decide +kernel) c1754tl_closed c1754tr_closed
noncomputable def c1754 : VerifiedNonhalting4 := ⟨c1754M,
  GhostNGram.check_neverHalts c1754M c1754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1754t_closed)⟩
noncomputable def c1755M : Machine 4 := unpackMachine4 2228645577
noncomputable def c1755tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f303c03f30fcc3c03f000c303003c33f0
noncomputable def c1755tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc7cf10fc4ff1fff00f10ff33fc3ff0cf1
noncomputable def c1755tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1755tll c1755tlr
noncomputable def c1755trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff8cfef3f83feff08c3ef3083c23f0bc3e
noncomputable def c1755trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33fc0f0ccccf33fcc30f
noncomputable def c1755tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c1755trl c1755trr
noncomputable def c1755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1755tl c1755tr
noncomputable def c1755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1755t⟩
theorem c1755tll_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755tll.values = true := by
  decide +kernel
theorem c1755tlr_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755tlr.values = true := by
  decide +kernel
theorem c1755tl_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1755tll c1755tlr (by decide +kernel) c1755tll_closed c1755tlr_closed
theorem c1755trl_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755trl.values = true := by
  decide +kernel
theorem c1755trr_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755trr.values = true := by
  decide +kernel
theorem c1755tr_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c1755trl c1755trr (by decide +kernel) c1755trl_closed c1755trr_closed
theorem c1755t_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1755tl c1755tr (by decide +kernel) c1755tl_closed c1755tr_closed
noncomputable def c1755 : VerifiedNonhalting4 := ⟨c1755M,
  GhostNGram.check_neverHalts c1755M c1755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1755t_closed)⟩
noncomputable def c1756M : Machine 4 := unpackMachine4 8628645577
noncomputable def c1756tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f80f10fc43c23cf00fc00c03f030f03fc
noncomputable def c1756tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccf0ccccf303f8cfe3ff8ff3
noncomputable def c1756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1756tl c1756tr
noncomputable def c1756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1756t⟩
theorem c1756tl_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756tl.values = true := by
  decide +kernel
theorem c1756tr_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756tr.values = true := by
  decide +kernel
theorem c1756t_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1756tl c1756tr (by decide +kernel) c1756tl_closed c1756tr_closed
noncomputable def c1756 : VerifiedNonhalting4 := ⟨c1756M,
  GhostNGram.check_neverHalts c1756M c1756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1756t_closed)⟩
noncomputable def c1757M : Machine 4 := unpackMachine4 11188645577
noncomputable def c1757t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f33ccff3fc3cc3e3cf80f100c00fc0f08333
noncomputable def c1757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1757t⟩
theorem c1757t_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757t.values = true := by
  decide +kernel
noncomputable def c1757 : VerifiedNonhalting4 := ⟨c1757M,
  GhostNGram.check_neverHalts c1757M c1757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1757t_closed)⟩
noncomputable def c1758M : Machine 4 := unpackMachine4 15028645577
noncomputable def c1758tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff100f0bfffc03ff03ffc003c7f0fc0cff3f03c000c00ff0003f3f3fc
noncomputable def c1758tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3ff3fffc3ff303ccc33f33c3fc0ffe0fff833fe0c0f8f0fe3cff8fffe
noncomputable def c1758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4034) c1758tl c1758tr
noncomputable def c1758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1758t⟩
theorem c1758tl_closed : every (GhostNGram.checkLocal c1758M c1758S 2) c1758tl.values = true := by
  decide +kernel
theorem c1758tr_closed : every (GhostNGram.checkLocal c1758M c1758S 2) c1758tr.values = true := by
  decide +kernel
theorem c1758t_closed : every (GhostNGram.checkLocal c1758M c1758S 2) c1758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4034) c1758tl c1758tr (by decide +kernel) c1758tl_closed c1758tr_closed
noncomputable def c1758 : VerifiedNonhalting4 := ⟨c1758M,
  GhostNGram.check_neverHalts c1758M c1758S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1758t_closed)⟩
noncomputable def c1759M : Machine 4 := unpackMachine4 17588645577
noncomputable def c1759tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c230f83f1fff00f1f00bcfc0ff00fc00c03f033f0ffc
noncomputable def c1759tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff3fccc3ff0ffffe0ccc3fe33fbcfe3ff8cf3
noncomputable def c1759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1759tl c1759tr
noncomputable def c1759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1759t⟩
theorem c1759tl_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759tl.values = true := by
  decide +kernel
theorem c1759tr_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759tr.values = true := by
  decide +kernel
theorem c1759t_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1759tl c1759tr (by decide +kernel) c1759tl_closed c1759tr_closed
noncomputable def c1759 : VerifiedNonhalting4 := ⟨c1759M,
  GhostNGram.check_neverHalts c1759M c1759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1759t_closed)⟩
noncomputable def c1760M : Machine 4 := unpackMachine4 21428645577
noncomputable def c1760tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c23ff00f10fc4cfc00c03f003f03fc
noncomputable def c1760tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3fcfc3ff3fc33333f83fe3ff8cf3
noncomputable def c1760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1760tl c1760tr
noncomputable def c1760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1760t⟩
theorem c1760tl_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760tl.values = true := by
  decide +kernel
theorem c1760tr_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760tr.values = true := by
  decide +kernel
theorem c1760t_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1760tl c1760tr (by decide +kernel) c1760tl_closed c1760tr_closed
noncomputable def c1760 : VerifiedNonhalting4 := ⟨c1760M,
  GhostNGram.check_neverHalts c1760M c1760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1760t_closed)⟩
noncomputable def c1761M : Machine 4 := unpackMachine4 23988645577
noncomputable def c1761t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3fcc33333cfc3f33f83c230f83fc00c00fc03c4ffe
noncomputable def c1761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1761t⟩
theorem c1761t_closed : every (GhostNGram.checkLocal c1761M c1761S 1) c1761t.values = true := by
  decide +kernel
noncomputable def c1761 : VerifiedNonhalting4 := ⟨c1761M,
  GhostNGram.check_neverHalts c1761M c1761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1761t_closed)⟩
noncomputable def c1762M : Machine 4 := unpackMachine4 1333157577
noncomputable def c1762t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ec03cff20fcb3f2ffcb0f133370fc00c00fc03c7ccd
noncomputable def c1762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1762t⟩
theorem c1762t_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762t.values = true := by
  decide +kernel
noncomputable def c1762 : VerifiedNonhalting4 := ⟨c1762M,
  GhostNGram.check_neverHalts c1762M c1762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1762t_closed)⟩
noncomputable def c1763M : Machine 4 := unpackMachine4 2613157577
noncomputable def c1763tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340f1c3c403100c00fcc3f3c31
noncomputable def c1763tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fff230fb3f230cbc320fc8ff2
noncomputable def c1763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1763tl c1763tr
noncomputable def c1763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1763t⟩
theorem c1763tl_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763tl.values = true := by
  decide +kernel
theorem c1763tr_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763tr.values = true := by
  decide +kernel
theorem c1763t_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1763tl c1763tr (by decide +kernel) c1763tl_closed c1763tr_closed
noncomputable def c1763 : VerifiedNonhalting4 := ⟨c1763M,
  GhostNGram.check_neverHalts c1763M c1763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1763t_closed)⟩
noncomputable def c1764M : Machine 4 := unpackMachine4 3893157577
noncomputable def c1764tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340f1c3c4c3100c00fcc3f3c31
noncomputable def c1764tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fff230fb3f200cbc320fc8ff2
noncomputable def c1764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1764tl c1764tr
noncomputable def c1764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1764t⟩
theorem c1764tl_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764tl.values = true := by
  decide +kernel
theorem c1764tr_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764tr.values = true := by
  decide +kernel
theorem c1764t_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1764tl c1764tr (by decide +kernel) c1764tl_closed c1764tr_closed
noncomputable def c1764 : VerifiedNonhalting4 := ⟨c1764M,
  GhostNGram.check_neverHalts c1764M c1764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1764t_closed)⟩
noncomputable def c1765M : Machine 4 := unpackMachine4 7733157577
noncomputable def c1765t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c3f230f800f03c40cd00c0c3003f0ccd
noncomputable def c1765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1765t⟩
theorem c1765t_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765t.values = true := by
  decide +kernel
noncomputable def c1765 : VerifiedNonhalting4 := ⟨c1765M,
  GhostNGram.check_neverHalts c1765M c1765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1765t_closed)⟩
noncomputable def c1766M : Machine 4 := unpackMachine4 9013157577
noncomputable def c1766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03fc320fc8c3ef0c40f100c00fc30c4ccd
noncomputable def c1766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1766t⟩
theorem c1766t_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766t.values = true := by
  decide +kernel
noncomputable def c1766 : VerifiedNonhalting4 := ⟨c1766M,
  GhostNGram.check_neverHalts c1766M c1766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1766t_closed)⟩
noncomputable def c1767M : Machine 4 := unpackMachine4 10293157577
noncomputable def c1767t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03fc320fc8c3e03c4ccd00c00fcf0c4c32
noncomputable def c1767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1767t⟩
theorem c1767t_closed : every (GhostNGram.checkLocal c1767M c1767S 1) c1767t.values = true := by
  decide +kernel
noncomputable def c1767 : VerifiedNonhalting4 := ⟨c1767M,
  GhostNGram.check_neverHalts c1767M c1767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1767t_closed)⟩
noncomputable def c1768M : Machine 4 := unpackMachine4 14133157577
noncomputable def c1768tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370f103370fc00c0c3003f00f1
noncomputable def c1768tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc3e00fcff2f3343f2cfcbff2
noncomputable def c1768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1768tl c1768tr
noncomputable def c1768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1768t⟩
theorem c1768tl_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768tl.values = true := by
  decide +kernel
theorem c1768tr_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768tr.values = true := by
  decide +kernel
theorem c1768t_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1768tl c1768tr (by decide +kernel) c1768tl_closed c1768tr_closed
noncomputable def c1768 : VerifiedNonhalting4 := ⟨c1768M,
  GhostNGram.check_neverHalts c1768M c1768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1768t_closed)⟩
noncomputable def c1769M : Machine 4 := unpackMachine4 15413157577
noncomputable def c1769t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ffff230fb3f2f0c83f23fc8ccd03c70f130c403003f30fcf0c7ccd
noncomputable def c1769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1769t⟩
theorem c1769t_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769t.values = true := by
  decide +kernel
noncomputable def c1769 : VerifiedNonhalting4 := ⟨c1769M,
  GhostNGram.check_neverHalts c1769M c1769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1769t_closed)⟩
noncomputable def c1770M : Machine 4 := unpackMachine4 16693157577
noncomputable def c1770t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ffff230fb3f2f0c83f23fcbccdc3c4ccdf0c403003f30fc03c4c32
noncomputable def c1770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1770t⟩
theorem c1770t_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770t.values = true := by
  decide +kernel
noncomputable def c1770 : VerifiedNonhalting4 := ⟨c1770M,
  GhostNGram.check_neverHalts c1770M c1770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1770t_closed)⟩
noncomputable def c1771M : Machine 4 := unpackMachine4 20533157577
noncomputable def c1771tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf340f10fc4ccd3fc00fc00c0cf00fc03fc
noncomputable def c1771tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffcffe0fc8c3e33fb03f
noncomputable def c1771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1771tl c1771tr
noncomputable def c1771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1771t⟩
theorem c1771tl_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tl.values = true := by
  decide +kernel
theorem c1771tr_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tr.values = true := by
  decide +kernel
theorem c1771t_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1771tl c1771tr (by decide +kernel) c1771tl_closed c1771tr_closed
noncomputable def c1771 : VerifiedNonhalting4 := ⟨c1771M,
  GhostNGram.check_neverHalts c1771M c1771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1771t_closed)⟩
noncomputable def c1772M : Machine 4 := unpackMachine4 21813157577
noncomputable def c1772tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff133340f133c43f133f03fc00c03f003f0ffc
noncomputable def c1772tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcffcffefffb03f33fbcfe0fc8c3ef0f83fe
noncomputable def c1772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1772tl c1772tr
noncomputable def c1772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1772t⟩
theorem c1772tl_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772tl.values = true := by
  decide +kernel
theorem c1772tr_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772tr.values = true := by
  decide +kernel
theorem c1772t_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1772tl c1772tr (by decide +kernel) c1772tl_closed c1772tr_closed
noncomputable def c1772 : VerifiedNonhalting4 := ⟨c1772M,
  GhostNGram.check_neverHalts c1772M c1772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1772t_closed)⟩
noncomputable def c1773M : Machine 4 := unpackMachine4 2613197577
noncomputable def c1773t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30f0fc8c3e03c403003f0ccd
noncomputable def c1773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1773t⟩
theorem c1773t_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773t.values = true := by
  decide +kernel
noncomputable def c1773 : VerifiedNonhalting4 := ⟨c1773M,
  GhostNGram.check_neverHalts c1773M c1773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1773t_closed)⟩
noncomputable def c1774M : Machine 4 := unpackMachine4 3893197577
noncomputable def c1774t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c30f0fcbc3203c8c3e33340f13034c3100c00fcf0c4032
noncomputable def c1774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1774t⟩
theorem c1774t_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774t.values = true := by
  decide +kernel
noncomputable def c1774 : VerifiedNonhalting4 := ⟨c1774M,
  GhostNGram.check_neverHalts c1774M c1774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1774t_closed)⟩
noncomputable def c1775M : Machine 4 := unpackMachine4 9013197577
noncomputable def c1775tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cd0cf34f3f1003c4f0f13ffc40ffc3fff0f0fc000c000fc3cff00c31
noncomputable def c1775tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f03c3c3ffe0cffbf3feffff8303efc0f803f20ccc83f3203fcbf0fe
noncomputable def c1775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1775tl c1775tr
noncomputable def c1775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c1775t⟩
theorem c1775tl_closed : every (GhostNGram.checkLocal c1775M c1775S 2) c1775tl.values = true := by
  decide +kernel
theorem c1775tr_closed : every (GhostNGram.checkLocal c1775M c1775S 2) c1775tr.values = true := by
  decide +kernel
theorem c1775t_closed : every (GhostNGram.checkLocal c1775M c1775S 2) c1775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1775tl c1775tr (by decide +kernel) c1775tl_closed c1775tr_closed
noncomputable def c1775 : VerifiedNonhalting4 := ⟨c1775M,
  GhostNGram.check_neverHalts c1775M c1775S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1775t_closed)⟩
noncomputable def c1776M : Machine 4 := unpackMachine4 10293197577
noncomputable def c1776tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc31f0c43fc3ff3ffc03f0cfc00c00f00fc3cfc
noncomputable def c1776tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f37f0d3337ccd0fc7ff1fcc40f1f3c7c0d
noncomputable def c1776tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1776tll c1776tlr
noncomputable def c1776trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf803e30fbc3ef3c83f200cbc32fccbff2
noncomputable def c1776trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0f3ffbffe33fbcfe0ff8c0f
noncomputable def c1776tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1776trl c1776trr
noncomputable def c1776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1776tl c1776tr
noncomputable def c1776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1776t⟩
theorem c1776tll_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776tll.values = true := by
  decide +kernel
theorem c1776tlr_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776tlr.values = true := by
  decide +kernel
theorem c1776tl_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1776tll c1776tlr (by decide +kernel) c1776tll_closed c1776tlr_closed
theorem c1776trl_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776trl.values = true := by
  decide +kernel
theorem c1776trr_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776trr.values = true := by
  decide +kernel
theorem c1776tr_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1776trl c1776trr (by decide +kernel) c1776trl_closed c1776trr_closed
theorem c1776t_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1776tl c1776tr (by decide +kernel) c1776tl_closed c1776tr_closed
noncomputable def c1776 : VerifiedNonhalting4 := ⟨c1776M,
  GhostNGram.check_neverHalts c1776M c1776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1776t_closed)⟩
noncomputable def c1777M : Machine 4 := unpackMachine4 15413197577
noncomputable def c1777tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc40f133c43f133f03fc00c03f003f0ffc
noncomputable def c1777tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc3fe3ffbffef0f8cfe3f343f230fbcfe
noncomputable def c1777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1777tl c1777tr
noncomputable def c1777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1777t⟩
theorem c1777tl_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777tl.values = true := by
  decide +kernel
theorem c1777tr_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777tr.values = true := by
  decide +kernel
theorem c1777t_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1777tl c1777tr (by decide +kernel) c1777tl_closed c1777tr_closed
noncomputable def c1777 : VerifiedNonhalting4 := ⟨c1777M,
  GhostNGram.check_neverHalts c1777M c1777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1777t_closed)⟩
noncomputable def c1778M : Machine 4 := unpackMachine4 16693197577
noncomputable def c1778t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f0cfcc3e33c83f230ffc0d3337c3100c00fc03c7c32
noncomputable def c1778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1778t⟩
theorem c1778t_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778t.values = true := by
  decide +kernel
noncomputable def c1778 : VerifiedNonhalting4 := ⟨c1778M,
  GhostNGram.check_neverHalts c1778M c1778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1778t_closed)⟩
noncomputable def c1779M : Machine 4 := unpackMachine4 1333237577
noncomputable def c1779tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1da0025f71b9680097dc3b6919c5730eda25f15cccb6897c57332da46715cc3b6800256f000025f199c000119c66732da000018000000000600eda000018000000025e532da00095bc
noncomputable def c1779tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf19c5b340768003bd1000e0025af4edcc6716adcb7319c5ab4003a5f16cd3b7297c5ab4edc80096adcb720025ab5b96c6719e46e5a97c6790076c6719e40000000ca072dca5f16ad
noncomputable def c1779tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31849388516) c1779tll c1779tlr
noncomputable def c1779trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf38ce2d8edcce338b63b72f8ce2db2dc812f8b6000ef8ce2db2dcbe338b6000e04be2d8edb800048ecb6e00012380004e33382000004bce080003e33382000a0001238edc812f8b6
noncomputable def c1779trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1db38ce91db96ce33a4701daf8ce91c076812fa476e5a04be91db96be33a4701da000289c076ce2bcd26e5b38af348076be2bcd201da04af349b96812bcd26e5af8af349b968000a27
noncomputable def c1779tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3495245854902) c1779trl c1779trr
noncomputable def c1779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1895825423313) c1779tl c1779tr
noncomputable def c1779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x138cdf19c6714be204bc0048000), (unpackWindows 6 3 5 0x32dc9db96e5a03b40038000), c1779t⟩
theorem c1779tll_closed : every (GhostNGram.checkLocal c1779M c1779S 2) c1779tll.values = true := by
  decide +kernel
theorem c1779tlr_closed : every (GhostNGram.checkLocal c1779M c1779S 2) c1779tlr.values = true := by
  decide +kernel
theorem c1779tl_closed : every (GhostNGram.checkLocal c1779M c1779S 2) c1779tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31849388516) c1779tll c1779tlr (by decide +kernel) c1779tll_closed c1779tlr_closed
theorem c1779trl_closed : every (GhostNGram.checkLocal c1779M c1779S 2) c1779trl.values = true := by
  decide +kernel
theorem c1779trr_closed : every (GhostNGram.checkLocal c1779M c1779S 2) c1779trr.values = true := by
  decide +kernel
theorem c1779tr_closed : every (GhostNGram.checkLocal c1779M c1779S 2) c1779tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3495245854902) c1779trl c1779trr (by decide +kernel) c1779trl_closed c1779trr_closed
theorem c1779t_closed : every (GhostNGram.checkLocal c1779M c1779S 2) c1779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1895825423313) c1779tl c1779tr (by decide +kernel) c1779tl_closed c1779tr_closed
noncomputable def c1779 : VerifiedNonhalting4 := ⟨c1779M,
  GhostNGram.check_neverHalts c1779M c1779S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1779t_closed)⟩
noncomputable def c1780M : Machine 4 := unpackMachine4 2613237577
noncomputable def c1780tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f1c3c703100c00fcc3f3c31
noncomputable def c1780tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fff230fb3f230cbc320fc8ff2
noncomputable def c1780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1780tl c1780tr
noncomputable def c1780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1780t⟩
theorem c1780tl_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780tl.values = true := by
  decide +kernel
theorem c1780tr_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780tr.values = true := by
  decide +kernel
theorem c1780t_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1780tl c1780tr (by decide +kernel) c1780tl_closed c1780tr_closed
noncomputable def c1780 : VerifiedNonhalting4 := ⟨c1780M,
  GhostNGram.check_neverHalts c1780M c1780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1780t_closed)⟩
noncomputable def c1781M : Machine 4 := unpackMachine4 3893237577
noncomputable def c1781tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f1c3c4c3100c00fcc3f3c31
noncomputable def c1781tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fff230fb3f2c0cbc320fc8ff2
noncomputable def c1781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1781tl c1781tr
noncomputable def c1781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1781t⟩
theorem c1781tl_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781tl.values = true := by
  decide +kernel
theorem c1781tr_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781tr.values = true := by
  decide +kernel
theorem c1781t_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1781tl c1781tr (by decide +kernel) c1781tl_closed c1781tr_closed
noncomputable def c1781 : VerifiedNonhalting4 := ⟨c1781M,
  GhostNGram.check_neverHalts c1781M c1781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1781t_closed)⟩
noncomputable def c1782M : Machine 4 := unpackMachine4 7733237577
noncomputable def c1782tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff40f10fc4cfd3cf00fc00c03f030f03fc
noncomputable def c1782tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33ccfe30f8f3e03f8ffe
noncomputable def c1782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1782tl c1782tr
noncomputable def c1782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1782t⟩
theorem c1782tl_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782tl.values = true := by
  decide +kernel
theorem c1782tr_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782tr.values = true := by
  decide +kernel
theorem c1782t_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1782tl c1782tr (by decide +kernel) c1782tl_closed c1782tr_closed
noncomputable def c1782 : VerifiedNonhalting4 := ⟨c1782M,
  GhostNGram.check_neverHalts c1782M c1782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1782t_closed)⟩
noncomputable def c1783M : Machine 4 := unpackMachine4 10293237577
noncomputable def c1783t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f0fc8c3e03c403003f0cfd
noncomputable def c1783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1783t⟩
theorem c1783t_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783t.values = true := by
  decide +kernel
noncomputable def c1783 : VerifiedNonhalting4 := ⟨c1783M,
  GhostNGram.check_neverHalts c1783M c1783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1783t_closed)⟩
noncomputable def c1784M : Machine 4 := unpackMachine4 14133237577
noncomputable def c1784t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff3f43f230f80f100c3c3003f0cfd
noncomputable def c1784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1784t⟩
theorem c1784t_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784t.values = true := by
  decide +kernel
noncomputable def c1784 : VerifiedNonhalting4 := ⟨c1784M,
  GhostNGram.check_neverHalts c1784M c1784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1784t_closed)⟩
noncomputable def c1785M : Machine 4 := unpackMachine4 15413237577
noncomputable def c1785t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff0c83f230f80f100c00fcf0c4cfd
noncomputable def c1785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1785t⟩
theorem c1785t_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785t.values = true := by
  decide +kernel
noncomputable def c1785 : VerifiedNonhalting4 := ⟨c1785M,
  GhostNGram.check_neverHalts c1785M c1785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1785t_closed)⟩
noncomputable def c1786M : Machine 4 := unpackMachine4 16693237577
noncomputable def c1786t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff0c83f230f80f100c00fcf0c4cfd
noncomputable def c1786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1786t⟩
theorem c1786t_closed : every (GhostNGram.checkLocal c1786M c1786S 1) c1786t.values = true := by
  decide +kernel
noncomputable def c1786 : VerifiedNonhalting4 := ⟨c1786M,
  GhostNGram.check_neverHalts c1786M c1786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1786t_closed)⟩
noncomputable def c1787M : Machine 4 := unpackMachine4 20533237577
noncomputable def c1787tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3ff00f10fc4cfc00c03f003f03fc
noncomputable def c1787tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fc3fe0fc8c3e33f8ffe
noncomputable def c1787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1787tl c1787tr
noncomputable def c1787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1787t⟩
theorem c1787tl_closed : every (GhostNGram.checkLocal c1787M c1787S 1) c1787tl.values = true := by
  decide +kernel
theorem c1787tr_closed : every (GhostNGram.checkLocal c1787M c1787S 1) c1787tr.values = true := by
  decide +kernel
theorem c1787t_closed : every (GhostNGram.checkLocal c1787M c1787S 1) c1787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1787tl c1787tr (by decide +kernel) c1787tl_closed c1787tr_closed
noncomputable def c1787 : VerifiedNonhalting4 := ⟨c1787M,
  GhostNGram.check_neverHalts c1787M c1787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1787t_closed)⟩
noncomputable def c1788M : Machine 4 := unpackMachine4 21813237577
noncomputable def c1788t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f0fc8c3e03c403003f0cfd
noncomputable def c1788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1788t⟩
theorem c1788t_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788t.values = true := by
  decide +kernel
noncomputable def c1788 : VerifiedNonhalting4 := ⟨c1788M,
  GhostNGram.check_neverHalts c1788M c1788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1788t_closed)⟩
noncomputable def c1789M : Machine 4 := unpackMachine4 23093237577
noncomputable def c1789t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcffe30f8cfef0fccfd3ff43fc00c00fc03c43f2
noncomputable def c1789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1789t⟩
theorem c1789t_closed : every (GhostNGram.checkLocal c1789M c1789S 1) c1789t.values = true := by
  decide +kernel
noncomputable def c1789 : VerifiedNonhalting4 := ⟨c1789M,
  GhostNGram.check_neverHalts c1789M c1789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1789t_closed)⟩
noncomputable def c1790M : Machine 4 := unpackMachine4 10293277577
noncomputable def c1790tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff133f40f133c43f133f03fc00c03f003f0ffc
noncomputable def c1790tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c3fe3ffbffef0f8cfe0cc83f230fbcfe
noncomputable def c1790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1790tl c1790tr
noncomputable def c1790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1790t⟩
theorem c1790tl_closed : every (GhostNGram.checkLocal c1790M c1790S 1) c1790tl.values = true := by
  decide +kernel
theorem c1790tr_closed : every (GhostNGram.checkLocal c1790M c1790S 1) c1790tr.values = true := by
  decide +kernel
theorem c1790t_closed : every (GhostNGram.checkLocal c1790M c1790S 1) c1790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1790tl c1790tr (by decide +kernel) c1790tl_closed c1790tr_closed
noncomputable def c1790 : VerifiedNonhalting4 := ⟨c1790M,
  GhostNGram.check_neverHalts c1790M c1790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1790t_closed)⟩
noncomputable def c1791M : Machine 4 := unpackMachine4 1333445577
noncomputable def c1791tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc4cf1f3c7ffccff0ffc03c7cfcc3f0cfcc0f0030c0c03f003f03fc
noncomputable def c1791tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcff03cffefff8ccf33f8c3ef0f8ff2f3c83f2ffc83fe
noncomputable def c1791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1791tl c1791tr
noncomputable def c1791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1791t⟩
theorem c1791tl_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791tl.values = true := by
  decide +kernel
theorem c1791tr_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791tr.values = true := by
  decide +kernel
theorem c1791t_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1791tl c1791tr (by decide +kernel) c1791tl_closed c1791tr_closed
noncomputable def c1791 : VerifiedNonhalting4 := ⟨c1791M,
  GhostNGram.check_neverHalts c1791M c1791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1791t_closed)⟩
noncomputable def c1792M : Machine 4 := unpackMachine4 2613453577
noncomputable def c1792t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fff2cfc8ff230fb0f1c0370fc00c00fc03c43f2
noncomputable def c1792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1792t⟩
theorem c1792t_closed : every (GhostNGram.checkLocal c1792M c1792S 1) c1792t.values = true := by
  decide +kernel
noncomputable def c1792 : VerifiedNonhalting4 := ⟨c1792M,
  GhostNGram.check_neverHalts c1792M c1792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1792t_closed)⟩
noncomputable def c1793M : Machine 4 := unpackMachine4 2613493577
noncomputable def c1793t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf8ccf03343f230f80f1c03433000c0c3003f330d
noncomputable def c1793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1793t⟩
theorem c1793t_closed : every (GhostNGram.checkLocal c1793M c1793S 1) c1793t.values = true := by
  decide +kernel
noncomputable def c1793 : VerifiedNonhalting4 := ⟨c1793M,
  GhostNGram.check_neverHalts c1793M c1793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1793t_closed)⟩
noncomputable def c1794M : Machine 4 := unpackMachine4 2613533577
noncomputable def c1794tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfcf3f0c3c03f30fccfc0ff000c0c300fc3ff0
noncomputable def c1794tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f73f13fc7ff103c70f1cff0ffcfff03f1
noncomputable def c1794tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1794tll c1794tlr
noncomputable def c1794trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e03fb3f23fcbff23ff7ffdc3f43fdcff43f2
noncomputable def c1794trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcfcff8ffe33fbcfe0ffbffe
noncomputable def c1794tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1794trl c1794trr
noncomputable def c1794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1794tl c1794tr
noncomputable def c1794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1794t⟩
theorem c1794tll_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794tll.values = true := by
  decide +kernel
theorem c1794tlr_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794tlr.values = true := by
  decide +kernel
theorem c1794tl_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1794tll c1794tlr (by decide +kernel) c1794tll_closed c1794tlr_closed
theorem c1794trl_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794trl.values = true := by
  decide +kernel
theorem c1794trr_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794trr.values = true := by
  decide +kernel
theorem c1794tr_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1794trl c1794trr (by decide +kernel) c1794trl_closed c1794trr_closed
theorem c1794t_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1794tl c1794tr (by decide +kernel) c1794tl_closed c1794tr_closed
noncomputable def c1794 : VerifiedNonhalting4 := ⟨c1794M,
  GhostNGram.check_neverHalts c1794M c1794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1794t_closed)⟩
noncomputable def c1795M : Machine 4 := unpackMachine4 2613573577
noncomputable def c1795tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d0ff00f10fc4ff000c0cf00fc00fc
noncomputable def c1795tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cffe333cc3e0ff73fd0fc8cfe
noncomputable def c1795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1795tl c1795tr
noncomputable def c1795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1795t⟩
theorem c1795tl_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795tl.values = true := by
  decide +kernel
theorem c1795tr_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795tr.values = true := by
  decide +kernel
theorem c1795t_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1795tl c1795tr (by decide +kernel) c1795tl_closed c1795tr_closed
noncomputable def c1795 : VerifiedNonhalting4 := ⟨c1795M,
  GhostNGram.check_neverHalts c1795M c1795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1795t_closed)⟩
noncomputable def c1796M : Machine 4 := unpackMachine4 2613581577
noncomputable def c1796tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1c0f40f133c43f133f03fc00c03f003f0ffc
noncomputable def c1796tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3c3fe3ffbffef0f8cfecff43f230fbcfe
noncomputable def c1796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1796tl c1796tr
noncomputable def c1796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1796t⟩
theorem c1796tl_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796tl.values = true := by
  decide +kernel
theorem c1796tr_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796tr.values = true := by
  decide +kernel
theorem c1796t_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1796tl c1796tr (by decide +kernel) c1796tl_closed c1796tr_closed
noncomputable def c1796 : VerifiedNonhalting4 := ⟨c1796M,
  GhostNGram.check_neverHalts c1796M c1796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1796t_closed)⟩
noncomputable def c1797M : Machine 4 := unpackMachine4 3893453577
noncomputable def c1797t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0fcb03e30f80f100c0cf003f03cd
noncomputable def c1797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1797t⟩
theorem c1797t_closed : every (GhostNGram.checkLocal c1797M c1797S 1) c1797t.values = true := by
  decide +kernel
noncomputable def c1797 : VerifiedNonhalting4 := ⟨c1797M,
  GhostNGram.check_neverHalts c1797M c1797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1797t_closed)⟩
noncomputable def c1798M : Machine 4 := unpackMachine4 3893469577
noncomputable def c1798tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc80f10fc43cd3fc00fc00c0cf00fc03fc
noncomputable def c1798tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcfcff8ffe333ccfe30f80fec3f83fe
noncomputable def c1798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1798tl c1798tr
noncomputable def c1798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1798t⟩
theorem c1798tl_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798tl.values = true := by
  decide +kernel
theorem c1798tr_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798tr.values = true := by
  decide +kernel
theorem c1798t_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1798tl c1798tr (by decide +kernel) c1798tl_closed c1798tr_closed
noncomputable def c1798 : VerifiedNonhalting4 := ⟨c1798M,
  GhostNGram.check_neverHalts c1798M c1798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1798t_closed)⟩
noncomputable def c1799M : Machine 4 := unpackMachine4 3893477577
noncomputable def c1799tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc803e03c43f10f34ff003f0cf000c00f00fc03fc
noncomputable def c1799tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3cffe033cccf33f83fe30f80fec3fb3fe
noncomputable def c1799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1799tl c1799tr
noncomputable def c1799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1799t⟩
theorem c1799tl_closed : every (GhostNGram.checkLocal c1799M c1799S 1) c1799tl.values = true := by
  decide +kernel
theorem c1799tr_closed : every (GhostNGram.checkLocal c1799M c1799S 1) c1799tr.values = true := by
  decide +kernel
theorem c1799t_closed : every (GhostNGram.checkLocal c1799M c1799S 1) c1799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1799tl c1799tr (by decide +kernel) c1799tl_closed c1799tr_closed
noncomputable def c1799 : VerifiedNonhalting4 := ⟨c1799M,
  GhostNGram.check_neverHalts c1799M c1799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1799t_closed)⟩
noncomputable def c1800M : Machine 4 := unpackMachine4 3893493577
noncomputable def c1800t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3f3fe333cf3e30fb33ec3f83f203c43cd3fc00300cc0cf003f303e
noncomputable def c1800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1800t⟩
theorem c1800t_closed : every (GhostNGram.checkLocal c1800M c1800S 1) c1800t.values = true := by
  decide +kernel
noncomputable def c1800 : VerifiedNonhalting4 := ⟨c1800M,
  GhostNGram.check_neverHalts c1800M c1800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1800t_closed)⟩
noncomputable def c1801M : Machine 4 := unpackMachine4 3893533577
noncomputable def c1801tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc43fc3ff00f13fc00fc00c0cf00fc0cfc
noncomputable def c1801tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3f3fe3ff8ccfc3f8cfe0fcb03e30f83fe
noncomputable def c1801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1801tl c1801tr
noncomputable def c1801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1801t⟩
theorem c1801tl_closed : every (GhostNGram.checkLocal c1801M c1801S 1) c1801tl.values = true := by
  decide +kernel
theorem c1801tr_closed : every (GhostNGram.checkLocal c1801M c1801S 1) c1801tr.values = true := by
  decide +kernel
theorem c1801t_closed : every (GhostNGram.checkLocal c1801M c1801S 1) c1801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1801tl c1801tr (by decide +kernel) c1801tl_closed c1801tr_closed
noncomputable def c1801 : VerifiedNonhalting4 := ⟨c1801M,
  GhostNGram.check_neverHalts c1801M c1801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1801t_closed)⟩
noncomputable def c1802M : Machine 4 := unpackMachine4 3893549577
noncomputable def c1802t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cffe333ccfe30fb0fecff83f203c43fd03f003033c0ff00ff303e
noncomputable def c1802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1802t⟩
theorem c1802t_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802t.values = true := by
  decide +kernel
noncomputable def c1802 : VerifiedNonhalting4 := ⟨c1802M,
  GhostNGram.check_neverHalts c1802M c1802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1802t_closed)⟩
noncomputable def c1803M : Machine 4 := unpackMachine4 3893557577
noncomputable def c1803t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0fcb03e30f80f100c0cf003f03fd
noncomputable def c1803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1803t⟩
theorem c1803t_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803t.values = true := by
  decide +kernel
noncomputable def c1803 : VerifiedNonhalting4 := ⟨c1803M,
  GhostNGram.check_neverHalts c1803M c1803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1803t_closed)⟩
noncomputable def c1804M : Machine 4 := unpackMachine4 3893573577
noncomputable def c1804tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0ff00f10fc4ff000c0cf00fc00fc
noncomputable def c1804tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cffe333ccfec0f8c3ec3fb3fe
noncomputable def c1804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1804tl c1804tr
noncomputable def c1804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1804t⟩
theorem c1804tl_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804tl.values = true := by
  decide +kernel
theorem c1804tr_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804tr.values = true := by
  decide +kernel
theorem c1804t_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1804tl c1804tr (by decide +kernel) c1804tl_closed c1804tr_closed
noncomputable def c1804 : VerifiedNonhalting4 := ⟨c1804M,
  GhostNGram.check_neverHalts c1804M c1804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1804t_closed)⟩
noncomputable def c1805M : Machine 4 := unpackMachine4 3893581577
noncomputable def c1805tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40f10fc40fc00c0cf03fc03fc
noncomputable def c1805tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cffe333ccfec0f8c3ec3fb3fe
noncomputable def c1805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1805tl c1805tr
noncomputable def c1805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1805t⟩
theorem c1805tl_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805tl.values = true := by
  decide +kernel
theorem c1805tr_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805tr.values = true := by
  decide +kernel
theorem c1805t_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1805tl c1805tr (by decide +kernel) c1805tl_closed c1805tr_closed
noncomputable def c1805 : VerifiedNonhalting4 := ⟨c1805M,
  GhostNGram.check_neverHalts c1805M c1805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1805t_closed)⟩
noncomputable def c1806M : Machine 4 := unpackMachine4 3893589577
noncomputable def c1806t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3f0fec0f8c3ecff80f10ff4ff000c0cf003f03f2
noncomputable def c1806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1806t⟩
theorem c1806t_closed : every (GhostNGram.checkLocal c1806M c1806S 1) c1806t.values = true := by
  decide +kernel
noncomputable def c1806 : VerifiedNonhalting4 := ⟨c1806M,
  GhostNGram.check_neverHalts c1806M c1806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1806t_closed)⟩
noncomputable def c1807M : Machine 4 := unpackMachine4 5237445577
noncomputable def c1807t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf000fff230fb00fcfcb0f10fcb0fc00c00fc03c4ff2
noncomputable def c1807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1807t⟩
theorem c1807t_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807t.values = true := by
  decide +kernel
noncomputable def c1807 : VerifiedNonhalting4 := ⟨c1807M,
  GhostNGram.check_neverHalts c1807M c1807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1807t_closed)⟩
noncomputable def c1808M : Machine 4 := unpackMachine4 5301445577
noncomputable def c1808tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203c70f130c803100c00fcc3f3031
noncomputable def c1808tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333c0033fcbff230fbc03
noncomputable def c1808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1808tl c1808tr
noncomputable def c1808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1808t⟩
theorem c1808tl_closed : every (GhostNGram.checkLocal c1808M c1808S 1) c1808tl.values = true := by
  decide +kernel
theorem c1808tr_closed : every (GhostNGram.checkLocal c1808M c1808S 1) c1808tr.values = true := by
  decide +kernel
theorem c1808t_closed : every (GhostNGram.checkLocal c1808M c1808S 1) c1808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1808tl c1808tr (by decide +kernel) c1808tl_closed c1808tr_closed
noncomputable def c1808 : VerifiedNonhalting4 := ⟨c1808M,
  GhostNGram.check_neverHalts c1808M c1808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1808t_closed)⟩
noncomputable def c1809M : Machine 4 := unpackMachine4 5365445577
noncomputable def c1809tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8032c0c80f100c00fcc3f30f1
noncomputable def c1809tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333c0033fcbff230f8c03
noncomputable def c1809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1809tl c1809tr
noncomputable def c1809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1809t⟩
theorem c1809tl_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809tl.values = true := by
  decide +kernel
theorem c1809tr_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809tr.values = true := by
  decide +kernel
theorem c1809t_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1809tl c1809tr (by decide +kernel) c1809tl_closed c1809tr_closed
noncomputable def c1809 : VerifiedNonhalting4 := ⟨c1809M,
  GhostNGram.check_neverHalts c1809M c1809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1809t_closed)⟩
noncomputable def c1810M : Machine 4 := unpackMachine4 5557445577
noncomputable def c1810tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x25260014bc801d8b7c6f225262df1bc896d8b7c6f200003e2b794000000006000002df11800000002de500760008bc8
noncomputable def c1810tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf88ca0592d828b7e40000000ca0592dbe2b7e4000e042df90003be2b7e464a4f8adf91929028b7e4
noncomputable def c1810tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2591475977160) c1810tlll c1810tllr
noncomputable def c1810tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2adf158e000005bce08000456f382000a00016399290297cb1000ef8df2c59293e37cb164b6f8df2c592d8297cb1
noncomputable def c1810tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1f2002177a4c9516fdcadb2545bf72b6c9456fdca000115be278ec9456fdca932515bf728ec9516fdca
noncomputable def c1810tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 35059870) c1810tlrl c1810tlrr
noncomputable def c1810tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 940670129) c1810tll c1810tlr
noncomputable def c1810trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x24c9516f8ee932515be3bb6c9456f8ee3b2545be3ba5bc80145de94b2b7c577a5bcadf15de94b20051778ec9456f8ee
noncomputable def c1810trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x949800524be5262df192f96d8b7c64be526000892f3b24000100e4c90000a2301d800024bc0762df192f
noncomputable def c1810trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3764892661998) c1810trll c1810trlr
noncomputable def c1810trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x24c9216f94764a40a2d8fd92d828b63f3b2485be51d9293e2b63f000e002d8fd929010b63f000ef8ad8fd92dbe2b63f
noncomputable def c1810trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdb24000294f6c9516f9479324000294cec9516f9473b2515be51e4c9456f947db2515be51e4c9516f947
noncomputable def c1810trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3764842330439) c1810trrl c1810trrr
noncomputable def c1810tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2591475976495) c1810trl c1810trr
noncomputable def c1810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33468388830) c1810tl c1810tr
noncomputable def c1810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x516f8d16f8ade85bc145be2b0216002c0040000), (unpackWindows 10 3 5 0x192db252db252648ec94b6c949803b00038000), c1810t⟩
theorem c1810tlll_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810tlll.values = true := by
  decide +kernel
theorem c1810tllr_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810tllr.values = true := by
  decide +kernel
theorem c1810tll_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2591475977160) c1810tlll c1810tllr (by decide +kernel) c1810tlll_closed c1810tllr_closed
theorem c1810tlrl_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810tlrl.values = true := by
  decide +kernel
theorem c1810tlrr_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810tlrr.values = true := by
  decide +kernel
theorem c1810tlr_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 35059870) c1810tlrl c1810tlrr (by decide +kernel) c1810tlrl_closed c1810tlrr_closed
theorem c1810tl_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 940670129) c1810tll c1810tlr (by decide +kernel) c1810tll_closed c1810tlr_closed
theorem c1810trll_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810trll.values = true := by
  decide +kernel
theorem c1810trlr_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810trlr.values = true := by
  decide +kernel
theorem c1810trl_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3764892661998) c1810trll c1810trlr (by decide +kernel) c1810trll_closed c1810trlr_closed
theorem c1810trrl_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810trrl.values = true := by
  decide +kernel
theorem c1810trrr_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810trrr.values = true := by
  decide +kernel
theorem c1810trr_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3764842330439) c1810trrl c1810trrr (by decide +kernel) c1810trrl_closed c1810trrr_closed
theorem c1810tr_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2591475976495) c1810trl c1810trr (by decide +kernel) c1810trl_closed c1810trr_closed
theorem c1810t_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33468388830) c1810tl c1810tr (by decide +kernel) c1810tl_closed c1810tr_closed
noncomputable def c1810 : VerifiedNonhalting4 := ⟨c1810M,
  GhostNGram.check_neverHalts c1810M c1810S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1810t_closed)⟩
noncomputable def c1811M : Machine 4 := unpackMachine4 5941445577
noncomputable def c1811tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203c70f1f0c8c3100c00fcc3f3c31
noncomputable def c1811tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333c0333fcbff230fbc33
noncomputable def c1811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1811tl c1811tr
noncomputable def c1811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1811t⟩
theorem c1811tl_closed : every (GhostNGram.checkLocal c1811M c1811S 1) c1811tl.values = true := by
  decide +kernel
theorem c1811tr_closed : every (GhostNGram.checkLocal c1811M c1811S 1) c1811tr.values = true := by
  decide +kernel
theorem c1811t_closed : every (GhostNGram.checkLocal c1811M c1811S 1) c1811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1811tl c1811tr (by decide +kernel) c1811tl_closed c1811tr_closed
noncomputable def c1811 : VerifiedNonhalting4 := ⟨c1811M,
  GhostNGram.check_neverHalts c1811M c1811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1811t_closed)⟩
noncomputable def c1812M : Machine 4 := unpackMachine4 6005445577
noncomputable def c1812tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8c32f0c80f100c00fcc3f30f1
noncomputable def c1812tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333c0333fcbff230fbc33
noncomputable def c1812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1812tl c1812tr
noncomputable def c1812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1812t⟩
theorem c1812tl_closed : every (GhostNGram.checkLocal c1812M c1812S 1) c1812tl.values = true := by
  decide +kernel
theorem c1812tr_closed : every (GhostNGram.checkLocal c1812M c1812S 1) c1812tr.values = true := by
  decide +kernel
theorem c1812t_closed : every (GhostNGram.checkLocal c1812M c1812S 1) c1812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1812tl c1812tr (by decide +kernel) c1812tl_closed c1812tr_closed
noncomputable def c1812 : VerifiedNonhalting4 := ⟨c1812M,
  GhostNGram.check_neverHalts c1812M c1812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1812t_closed)⟩
noncomputable def c1813M : Machine 4 := unpackMachine4 6197445577
noncomputable def c1813tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x96d804adf937b6012b7e4949804adf90003812b7e401d804adf90fb6012b7e493240026f400760009bc83b240026f40000000b794000000006000002df11800000f8ade536c90009bd0
noncomputable def c1813tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x256f89e000e95bf6c8002800058e000005bce08000456f382000ab7c5638fb60137cc996d804df3240760137cc90000f88ca040038137cb1949804df3277b60137cc9
noncomputable def c1813tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1813tll c1813tlr
noncomputable def c1813trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xdb24000289c076000092f64a8000120f6cc80095de3b24000120e4c90000a273b32002577b7bda56fdb201f20025778fbda56fdb201f695bf6ca52da56fdb296f695bf6ca4cc80095de
noncomputable def c1813trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3be2b63f3b2495be51e5bd812b63f94b604ad8fcfbd812b63fdef604ad8fc003800b63f64a404ad8ff7b6000992f3ed800264be5b6000992f01d8b7c64bc07d812b63f
noncomputable def c1813tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2552821225775) c1813trl c1813trr
noncomputable def c1813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1729032027570) c1813tl c1813tr
noncomputable def c1813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xb7c52b7be2b0256002c0048000), (unpackWindows 16 3 5 0xdef72decfbdca5b01f6c94b6c949923b25bdb25b61f6c949803b00038000), c1813t⟩
theorem c1813tll_closed : every (GhostNGram.checkLocal c1813M c1813S 2) c1813tll.values = true := by
  decide +kernel
theorem c1813tlr_closed : every (GhostNGram.checkLocal c1813M c1813S 2) c1813tlr.values = true := by
  decide +kernel
theorem c1813tl_closed : every (GhostNGram.checkLocal c1813M c1813S 2) c1813tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1813tll c1813tlr (by decide +kernel) c1813tll_closed c1813tlr_closed
theorem c1813trl_closed : every (GhostNGram.checkLocal c1813M c1813S 2) c1813trl.values = true := by
  decide +kernel
theorem c1813trr_closed : every (GhostNGram.checkLocal c1813M c1813S 2) c1813trr.values = true := by
  decide +kernel
theorem c1813tr_closed : every (GhostNGram.checkLocal c1813M c1813S 2) c1813tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2552821225775) c1813trl c1813trr (by decide +kernel) c1813trl_closed c1813trr_closed
theorem c1813t_closed : every (GhostNGram.checkLocal c1813M c1813S 2) c1813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1729032027570) c1813tl c1813tr (by decide +kernel) c1813tl_closed c1813tr_closed
noncomputable def c1813 : VerifiedNonhalting4 := ⟨c1813M,
  GhostNGram.check_neverHalts c1813M c1813S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1813t_closed)⟩
noncomputable def c1814M : Machine 4 := unpackMachine4 6261445577
noncomputable def c1814t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf00cfff230fb00fcfcb0f10fcb0fc00c00fc03c4ff2
noncomputable def c1814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1814t⟩
theorem c1814t_closed : every (GhostNGram.checkLocal c1814M c1814S 1) c1814t.values = true := by
  decide +kernel
noncomputable def c1814 : VerifiedNonhalting4 := ⟨c1814M,
  GhostNGram.check_neverHalts c1814M c1814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1814t_closed)⟩
noncomputable def c1815M : Machine 4 := unpackMachine4 9013461577
noncomputable def c1815t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf0fc8c3e03c403003f030d
noncomputable def c1815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1815t⟩
theorem c1815t_closed : every (GhostNGram.checkLocal c1815M c1815S 1) c1815t.values = true := by
  decide +kernel
noncomputable def c1815 : VerifiedNonhalting4 := ⟨c1815M,
  GhostNGram.check_neverHalts c1815M c1815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1815t_closed)⟩
noncomputable def c1816M : Machine 4 := unpackMachine4 9013541577
noncomputable def c1816tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc40f133c43f133f03fc00c03f003f0ffc
noncomputable def c1816tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cffefff8ccf33fbcfe0fc8c3ef0f83fe
noncomputable def c1816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1816tl c1816tr
noncomputable def c1816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1816t⟩
theorem c1816tl_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816tl.values = true := by
  decide +kernel
theorem c1816tr_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816tr.values = true := by
  decide +kernel
theorem c1816t_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1816tl c1816tr (by decide +kernel) c1816tl_closed c1816tr_closed
noncomputable def c1816 : VerifiedNonhalting4 := ⟨c1816M,
  GhostNGram.check_neverHalts c1816M c1816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1816t_closed)⟩
noncomputable def c1817M : Machine 4 := unpackMachine4 11701445577
noncomputable def c1817tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc83032cc0c830f2f00c40331000c000fc000c400f1
noncomputable def c1817tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33f300f3c03c030f0003fc00f0000cf0030300c300f
noncomputable def c1817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c1817tl c1817tr
noncomputable def c1817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c1817t⟩
theorem c1817tl_closed : every (GhostNGram.checkLocal c1817M c1817S 2) c1817tl.values = true := by
  decide +kernel
theorem c1817tr_closed : every (GhostNGram.checkLocal c1817M c1817S 2) c1817tr.values = true := by
  decide +kernel
theorem c1817t_closed : every (GhostNGram.checkLocal c1817M c1817S 2) c1817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c1817tl c1817tr (by decide +kernel) c1817tl_closed c1817tr_closed
noncomputable def c1817 : VerifiedNonhalting4 := ⟨c1817M,
  GhostNGram.check_neverHalts c1817M c1817S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1817t_closed)⟩
noncomputable def c1818M : Machine 4 := unpackMachine4 12341445577
noncomputable def c1818tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc8f032fc0c8f0f2fc0c43331000c000fc0c0c400f1
noncomputable def c1818tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cf3c03ff00f00c3c000f000cff033030cc300f
noncomputable def c1818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c1818tl c1818tr
noncomputable def c1818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1818t⟩
theorem c1818tl_closed : every (GhostNGram.checkLocal c1818M c1818S 2) c1818tl.values = true := by
  decide +kernel
theorem c1818tr_closed : every (GhostNGram.checkLocal c1818M c1818S 2) c1818tr.values = true := by
  decide +kernel
theorem c1818t_closed : every (GhostNGram.checkLocal c1818M c1818S 2) c1818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c1818tl c1818tr (by decide +kernel) c1818tl_closed c1818tr_closed
noncomputable def c1818 : VerifiedNonhalting4 := ⟨c1818M,
  GhostNGram.check_neverHalts c1818M c1818S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1818t_closed)⟩
noncomputable def c1819M : Machine 4 := unpackMachine4 12405445577
noncomputable def c1819tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4ffcfff00f133f3cfc00c03f003f03fc
noncomputable def c1819tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3effc8c3ef0fbcf2f0c8f32fcc83f2
noncomputable def c1819tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1819tll c1819tlr
noncomputable def c1819trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfc33fccfcf33ffbffe33fbcfe0ff8033
noncomputable def c1819trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cf0f303fc0f0c3ff0f
noncomputable def c1819tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c1819trl c1819trr
noncomputable def c1819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1819tl c1819tr
noncomputable def c1819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1819t⟩
theorem c1819tll_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819tll.values = true := by
  decide +kernel
theorem c1819tlr_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819tlr.values = true := by
  decide +kernel
theorem c1819tl_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1819tll c1819tlr (by decide +kernel) c1819tll_closed c1819tlr_closed
theorem c1819trl_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819trl.values = true := by
  decide +kernel
theorem c1819trr_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819trr.values = true := by
  decide +kernel
theorem c1819tr_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c1819trl c1819trr (by decide +kernel) c1819trl_closed c1819trr_closed
theorem c1819t_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1819tl c1819tr (by decide +kernel) c1819tl_closed c1819tr_closed
noncomputable def c1819 : VerifiedNonhalting4 := ⟨c1819M,
  GhostNGram.check_neverHalts c1819M c1819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1819t_closed)⟩
noncomputable def c1820M : Machine 4 := unpackMachine4 14133445577
noncomputable def c1820t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffccfe0fc8c3e3ff83fcfff00fc00c3c3cf3f00f1
noncomputable def c1820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1820t⟩
theorem c1820t_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820t.values = true := by
  decide +kernel
noncomputable def c1820 : VerifiedNonhalting4 := ⟨c1820M,
  GhostNGram.check_neverHalts c1820M c1820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1820t_closed)⟩
noncomputable def c1821M : Machine 4 := unpackMachine4 15413453577
noncomputable def c1821tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1db9ae6b31b36e6b9acc01da97e6b3007680097c46cda0025f11b36a5f9acc3b6c00256f000025f9a9c00019ae6a726db000018000000000600edb000018000000025e526db00095bc
noncomputable def c1821tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1db5cd6d95b36d735b6501dafcd6d94076812fb656cda04bed95b36bf35b6501da000e3640768000b256cda0002c966db66b95d49b6c97e5750edb66b95d40000000ca05b3680038d9
noncomputable def c1821tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1020899857876) c1821tll c1821tlr
noncomputable def c1821trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3b675cd72da6d9d735cb69b66fcd72d8003bf35cb63b66fcd72d8003d735cb63b6604bf2da6d8800048e000e04bf2d8002800048e0000fcd4e0800057353823b62000123a6d9812fcb6
noncomputable def c1821trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xe97e5b5c003e6b96d79b679ae5abe6d9a5f96af3b679ae5abc00380096bf9b660025abdb36d72b9da3b660025abdb36bf2b9da6cda04ae768076bf2b9da01db5cae768ed9a5f96af
noncomputable def c1821tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31810828762) c1821trl c1821trr
noncomputable def c1821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1241986) c1821tl c1821tr
noncomputable def c1821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x19ae52fcd7357e6a04bc0048000), (unpackWindows 6 3 5 0x26d99db36cda03b40038000), c1821t⟩
theorem c1821tll_closed : every (GhostNGram.checkLocal c1821M c1821S 2) c1821tll.values = true := by
  decide +kernel
theorem c1821tlr_closed : every (GhostNGram.checkLocal c1821M c1821S 2) c1821tlr.values = true := by
  decide +kernel
theorem c1821tl_closed : every (GhostNGram.checkLocal c1821M c1821S 2) c1821tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1020899857876) c1821tll c1821tlr (by decide +kernel) c1821tll_closed c1821tlr_closed
theorem c1821trl_closed : every (GhostNGram.checkLocal c1821M c1821S 2) c1821trl.values = true := by
  decide +kernel
theorem c1821trr_closed : every (GhostNGram.checkLocal c1821M c1821S 2) c1821trr.values = true := by
  decide +kernel
theorem c1821tr_closed : every (GhostNGram.checkLocal c1821M c1821S 2) c1821tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31810828762) c1821trl c1821trr (by decide +kernel) c1821trl_closed c1821trr_closed
theorem c1821t_closed : every (GhostNGram.checkLocal c1821M c1821S 2) c1821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1241986) c1821tl c1821tr (by decide +kernel) c1821tl_closed c1821tr_closed
noncomputable def c1821 : VerifiedNonhalting4 := ⟨c1821M,
  GhostNGram.check_neverHalts c1821M c1821S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1821t_closed)⟩
noncomputable def c1822M : Machine 4 := unpackMachine4 15413493577
noncomputable def c1822tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc340f10fc7c0d3cf00fc00c03f030f03fc
noncomputable def c1822tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff33f8ffe33fcf3eff343f230f80fe
noncomputable def c1822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1822tl c1822tr
noncomputable def c1822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1822t⟩
theorem c1822tl_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822tl.values = true := by
  decide +kernel
theorem c1822tr_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822tr.values = true := by
  decide +kernel
theorem c1822t_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1822tl c1822tr (by decide +kernel) c1822tl_closed c1822tr_closed
noncomputable def c1822 : VerifiedNonhalting4 := ⟨c1822M,
  GhostNGram.check_neverHalts c1822M c1822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1822t_closed)⟩
noncomputable def c1823M : Machine 4 := unpackMachine4 15413509577
noncomputable def c1823t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fc8c3e03c403003f3c0d
noncomputable def c1823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1823t⟩
theorem c1823t_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823t.values = true := by
  decide +kernel
noncomputable def c1823 : VerifiedNonhalting4 := ⟨c1823M,
  GhostNGram.check_neverHalts c1823M c1823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1823t_closed)⟩
noncomputable def c1824M : Machine 4 := unpackMachine4 15413533577
noncomputable def c1824tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc7c3d3ff3ffc03c40fcf3f03f000c3c30f0f03fc
noncomputable def c1824tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3fe3ffbffe30f8cfef3f7ffd0fcbcfe
noncomputable def c1824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1824tl c1824tr
noncomputable def c1824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1824t⟩
theorem c1824tl_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824tl.values = true := by
  decide +kernel
theorem c1824tr_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824tr.values = true := by
  decide +kernel
theorem c1824t_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1824tl c1824tr (by decide +kernel) c1824tl_closed c1824tr_closed
noncomputable def c1824 : VerifiedNonhalting4 := ⟨c1824M,
  GhostNGram.check_neverHalts c1824M c1824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1824t_closed)⟩
noncomputable def c1825M : Machine 4 := unpackMachine4 15413573577
noncomputable def c1825tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d3ff00f10fc4cfc00c03f003f03fc
noncomputable def c1825tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcffe33fccfefff43f230f83fe
noncomputable def c1825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1825tl c1825tr
noncomputable def c1825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1825t⟩
theorem c1825tl_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825tl.values = true := by
  decide +kernel
theorem c1825tr_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825tr.values = true := by
  decide +kernel
theorem c1825t_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1825tl c1825tr (by decide +kernel) c1825tl_closed c1825tr_closed
noncomputable def c1825 : VerifiedNonhalting4 := ⟨c1825M,
  GhostNGram.check_neverHalts c1825M c1825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1825t_closed)⟩
noncomputable def c1826M : Machine 4 := unpackMachine4 15413581577
noncomputable def c1826tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f40f100c00fc0ff03f1
noncomputable def c1826tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcffe33fcc3e3ff7ffd0fc8cfe
noncomputable def c1826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1826tl c1826tr
noncomputable def c1826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1826t⟩
theorem c1826tl_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826tl.values = true := by
  decide +kernel
theorem c1826tr_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826tr.values = true := by
  decide +kernel
theorem c1826t_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1826tl c1826tr (by decide +kernel) c1826tl_closed c1826tr_closed
noncomputable def c1826 : VerifiedNonhalting4 := ⟨c1826M,
  GhostNGram.check_neverHalts c1826M c1826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1826t_closed)⟩
noncomputable def c1827M : Machine 4 := unpackMachine4 15413589577
noncomputable def c1827t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffccfe0fc8c3e3ffbc3df3f43fc00c00fc03c7ffd
noncomputable def c1827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1827t⟩
theorem c1827t_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827t.values = true := by
  decide +kernel
noncomputable def c1827 : VerifiedNonhalting4 := ⟨c1827M,
  GhostNGram.check_neverHalts c1827M c1827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1827t_closed)⟩
noncomputable def c1828M : Machine 4 := unpackMachine4 15413597577
noncomputable def c1828t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0fc8c3e03c403003f3c3d
noncomputable def c1828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1828t⟩
theorem c1828t_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828t.values = true := by
  decide +kernel
noncomputable def c1828 : VerifiedNonhalting4 := ⟨c1828M,
  GhostNGram.check_neverHalts c1828M c1828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1828t_closed)⟩
noncomputable def c1829M : Machine 4 := unpackMachine4 16693445577
noncomputable def c1829tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f23ff00f10fc4cfc00c03f003f03fc
noncomputable def c1829tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffffe33fc3fef0f8cfef3f8ffe
noncomputable def c1829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1829tl c1829tr
noncomputable def c1829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1829t⟩
theorem c1829tl_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829tl.values = true := by
  decide +kernel
theorem c1829tr_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829tr.values = true := by
  decide +kernel
theorem c1829t_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1829tl c1829tr (by decide +kernel) c1829tl_closed c1829tr_closed
noncomputable def c1829 : VerifiedNonhalting4 := ⟨c1829M,
  GhostNGram.check_neverHalts c1829M c1829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1829t_closed)⟩
noncomputable def c1830M : Machine 4 := unpackMachine4 18037445577
noncomputable def c1830tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf10fc40f13ff3ffc33c4cfcf3f03f000c303003f03fc
noncomputable def c1830tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fcffefff8cfe30fbc3e0ffbc03
noncomputable def c1830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1830tl c1830tr
noncomputable def c1830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1830t⟩
theorem c1830tl_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830tl.values = true := by
  decide +kernel
theorem c1830tr_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830tr.values = true := by
  decide +kernel
theorem c1830t_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1830tl c1830tr (by decide +kernel) c1830tl_closed c1830tr_closed
noncomputable def c1830 : VerifiedNonhalting4 := ⟨c1830M,
  GhostNGram.check_neverHalts c1830M c1830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1830t_closed)⟩
noncomputable def c1831M : Machine 4 := unpackMachine4 18101445577
noncomputable def c1831t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33fcc3e3fcbff2f00c3f2c3c4c32c0c403003f30fc03c73f2
noncomputable def c1831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1831t⟩
theorem c1831t_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831t.values = true := by
  decide +kernel
noncomputable def c1831 : VerifiedNonhalting4 := ⟨c1831M,
  GhostNGram.check_neverHalts c1831M c1831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1831t_closed)⟩
noncomputable def c1832M : Machine 4 := unpackMachine4 18165445577
noncomputable def c1832t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33fcc03ffc8c3ef00f3f2c0c83f203c403003f30fcc3c4ff2
noncomputable def c1832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1832t⟩
theorem c1832t_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832t.values = true := by
  decide +kernel
noncomputable def c1832 : VerifiedNonhalting4 := ⟨c1832M,
  GhostNGram.check_neverHalts c1832M c1832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1832t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part179

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part179
noncomputable def c1833M : Machine 4 := unpackMachine4 18357445577
noncomputable def c1833tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc8c3efff00f10fc40fc0ff0c3c00c03f0f0f0ffc
noncomputable def c1833tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff3ffbffe33fbcfe0ffbc03
noncomputable def c1833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1833tl c1833tr
noncomputable def c1833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1833t⟩
theorem c1833tl_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833tl.values = true := by
  decide +kernel
theorem c1833tr_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833tr.values = true := by
  decide +kernel
theorem c1833t_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1833tl c1833tr (by decide +kernel) c1833tl_closed c1833tr_closed
noncomputable def c1833 : VerifiedNonhalting4 := ⟨c1833M,
  GhostNGram.check_neverHalts c1833M c1833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1833t_closed)⟩
noncomputable def c1834M : Machine 4 := unpackMachine4 18485445577
noncomputable def c1834tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f10fc8ffcfff00f133f3cfc00c03f003f03fc
noncomputable def c1834tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff3ffbffef0f8cfe0ffbc03
noncomputable def c1834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1834tl c1834tr
noncomputable def c1834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1834t⟩
theorem c1834tl_closed : every (GhostNGram.checkLocal c1834M c1834S 1) c1834tl.values = true := by
  decide +kernel
theorem c1834tr_closed : every (GhostNGram.checkLocal c1834M c1834S 1) c1834tr.values = true := by
  decide +kernel
theorem c1834t_closed : every (GhostNGram.checkLocal c1834M c1834S 1) c1834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1834tl c1834tr (by decide +kernel) c1834tl_closed c1834tr_closed
noncomputable def c1834 : VerifiedNonhalting4 := ⟨c1834M,
  GhostNGram.check_neverHalts c1834M c1834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1834t_closed)⟩
noncomputable def c1835M : Machine 4 := unpackMachine4 18741445577
noncomputable def c1835t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fcc3ef0cfc3f03c7c3200c00fcf0c43f2
noncomputable def c1835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1835t⟩
theorem c1835t_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835t.values = true := by
  decide +kernel
noncomputable def c1835 : VerifiedNonhalting4 := ⟨c1835M,
  GhostNGram.check_neverHalts c1835M c1835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1835t_closed)⟩
noncomputable def c1836M : Machine 4 := unpackMachine4 18805445577
noncomputable def c1836t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff30fbc33f0ffc3200c00fc03c43f2
noncomputable def c1836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1836t⟩
theorem c1836t_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836t.values = true := by
  decide +kernel
noncomputable def c1836 : VerifiedNonhalting4 := ⟨c1836M,
  GhostNGram.check_neverHalts c1836M c1836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1836t_closed)⟩
noncomputable def c1837M : Machine 4 := unpackMachine4 18997445577
noncomputable def c1837tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f10fc8ffcfff00f133f3cfc00c03f003f03fc
noncomputable def c1837tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffffffbc3333f83fe3ffbc3f
noncomputable def c1837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1837tl c1837tr
noncomputable def c1837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1837t⟩
theorem c1837tl_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837tl.values = true := by
  decide +kernel
theorem c1837tr_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837tr.values = true := by
  decide +kernel
theorem c1837t_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1837tl c1837tr (by decide +kernel) c1837tl_closed c1837tr_closed
noncomputable def c1837 : VerifiedNonhalting4 := ⟨c1837M,
  GhostNGram.check_neverHalts c1837M c1837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1837t_closed)⟩
noncomputable def c1838M : Machine 4 := unpackMachine4 19125445577
noncomputable def c1838tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f80f10fc43f20ff0ffc00c03f003f3ffc
noncomputable def c1838tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffffffbc33f3f83fe3ffbc3f
noncomputable def c1838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1838tl c1838tr
noncomputable def c1838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1838t⟩
theorem c1838tl_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838tl.values = true := by
  decide +kernel
theorem c1838tr_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838tr.values = true := by
  decide +kernel
theorem c1838t_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1838tl c1838tr (by decide +kernel) c1838tl_closed c1838tr_closed
noncomputable def c1838 : VerifiedNonhalting4 := ⟨c1838M,
  GhostNGram.check_neverHalts c1838M c1838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1838t_closed)⟩
noncomputable def c1839M : Machine 4 := unpackMachine4 24821445577
noncomputable def c1839t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc3c3f0ffcff3fc8cf20fc833100c00fc03c4c3e
noncomputable def c1839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1839t⟩
theorem c1839t_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839t.values = true := by
  decide +kernel
noncomputable def c1839 : VerifiedNonhalting4 := ⟨c1839M,
  GhostNGram.check_neverHalts c1839M c1839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1839t_closed)⟩
noncomputable def c1840M : Machine 4 := unpackMachine4 182317577
noncomputable def c1840t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3030f0ccfe0fc8c3e3ff83f103343fc00c00fc03c43cd
noncomputable def c1840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1840t⟩
theorem c1840t_closed : every (GhostNGram.checkLocal c1840M c1840S 1) c1840t.values = true := by
  decide +kernel
noncomputable def c1840 : VerifiedNonhalting4 := ⟨c1840M,
  GhostNGram.check_neverHalts c1840M c1840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1840t_closed)⟩
noncomputable def c1841M : Machine 4 := unpackMachine4 182349577
noncomputable def c1841t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0f0c3f230f8cfe03c40fd00c00fc0ff03fd
noncomputable def c1841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1841t⟩
theorem c1841t_closed : every (GhostNGram.checkLocal c1841M c1841S 1) c1841t.values = true := by
  decide +kernel
noncomputable def c1841 : VerifiedNonhalting4 := ⟨c1841M,
  GhostNGram.check_neverHalts c1841M c1841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1841t_closed)⟩
noncomputable def c1842M : Machine 4 := unpackMachine4 14390245577
noncomputable def c1842tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f10ff0ffc03c40fc00c03f030f0cfc
noncomputable def c1842tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3c303fc3fe30f80fe33f8ffe
noncomputable def c1842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1842tl c1842tr
noncomputable def c1842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1842t⟩
theorem c1842tl_closed : every (GhostNGram.checkLocal c1842M c1842S 1) c1842tl.values = true := by
  decide +kernel
theorem c1842tr_closed : every (GhostNGram.checkLocal c1842M c1842S 1) c1842tr.values = true := by
  decide +kernel
theorem c1842t_closed : every (GhostNGram.checkLocal c1842M c1842S 1) c1842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1842tl c1842tr (by decide +kernel) c1842tl_closed c1842tr_closed
noncomputable def c1842 : VerifiedNonhalting4 := ⟨c1842M,
  GhostNGram.check_neverHalts c1842M c1842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1842t_closed)⟩
noncomputable def c1843M : Machine 4 := unpackMachine4 822269577
noncomputable def c1843tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf340f10fc4ccd3fc00fc00c0cf00fc03fc
noncomputable def c1843tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3fecff8ffe03fb0fe0fcb03e30f8cfe
noncomputable def c1843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1843tl c1843tr
noncomputable def c1843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1843t⟩
theorem c1843tl_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843tl.values = true := by
  decide +kernel
theorem c1843tr_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843tr.values = true := by
  decide +kernel
theorem c1843t_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1843tl c1843tr (by decide +kernel) c1843tl_closed c1843tr_closed
noncomputable def c1843 : VerifiedNonhalting4 := ⟨c1843M,
  GhostNGram.check_neverHalts c1843M c1843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1843t_closed)⟩
noncomputable def c1844M : Machine 4 := unpackMachine4 822333577
noncomputable def c1844t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83f330f8ffd0fc8cfe03c43fcfff00fc00c3c3cf3f0cfd
noncomputable def c1844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1844t⟩
theorem c1844t_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844t.values = true := by
  decide +kernel
noncomputable def c1844 : VerifiedNonhalting4 := ⟨c1844M,
  GhostNGram.check_neverHalts c1844M c1844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1844t_closed)⟩
noncomputable def c1845M : Machine 4 := unpackMachine4 822349577
noncomputable def c1845tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3ff00f10fc4cfc00c03f003f03fc
noncomputable def c1845tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30ff8ffefff8cfe0fc8c3ef0fbcfe
noncomputable def c1845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1845tl c1845tr
noncomputable def c1845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1845t⟩
theorem c1845tl_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845tl.values = true := by
  decide +kernel
theorem c1845tr_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845tr.values = true := by
  decide +kernel
theorem c1845t_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1845tl c1845tr (by decide +kernel) c1845tl_closed c1845tr_closed
noncomputable def c1845 : VerifiedNonhalting4 := ⟨c1845M,
  GhostNGram.check_neverHalts c1845M c1845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1845t_closed)⟩
noncomputable def c1846M : Machine 4 := unpackMachine4 2230245577
noncomputable def c1846t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf333c3cf30f83f23fc83f303c43fccff00fc00c303cc3f0cf2
noncomputable def c1846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1846t⟩
theorem c1846t_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846t.values = true := by
  decide +kernel
noncomputable def c1846 : VerifiedNonhalting4 := ⟨c1846M,
  GhostNGram.check_neverHalts c1846M c1846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1846t_closed)⟩
noncomputable def c1847M : Machine 4 := unpackMachine4 15030245577
noncomputable def c1847t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3ff8c3e33f83f303c43fcfff00fc00c3c3cf3f03f2
noncomputable def c1847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1847t⟩
theorem c1847t_closed : every (GhostNGram.checkLocal c1847M c1847S 1) c1847t.values = true := by
  decide +kernel
noncomputable def c1847 : VerifiedNonhalting4 := ⟨c1847M,
  GhostNGram.check_neverHalts c1847M c1847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1847t_closed)⟩
noncomputable def c1848M : Machine 4 := unpackMachine4 17590245577
noncomputable def c1848tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f23ff00f10fc4cfc00c03f003f03fc
noncomputable def c1848tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffffff83f333fc3fef0f8cfef3f8ffe
noncomputable def c1848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1848tl c1848tr
noncomputable def c1848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1848t⟩
theorem c1848tl_closed : every (GhostNGram.checkLocal c1848M c1848S 1) c1848tl.values = true := by
  decide +kernel
theorem c1848tr_closed : every (GhostNGram.checkLocal c1848M c1848S 1) c1848tr.values = true := by
  decide +kernel
theorem c1848t_closed : every (GhostNGram.checkLocal c1848M c1848S 1) c1848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1848tl c1848tr (by decide +kernel) c1848tl_closed c1848tr_closed
noncomputable def c1848 : VerifiedNonhalting4 := ⟨c1848M,
  GhostNGram.check_neverHalts c1848M c1848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1848t_closed)⟩
noncomputable def c1849M : Machine 4 := unpackMachine4 179541597
noncomputable def c1849t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c330080cdc334c3ec3c703103c70fc00c00fc00c400d
noncomputable def c1849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1849t⟩
theorem c1849t_closed : every (GhostNGram.checkLocal c1849M c1849S 1) c1849t.values = true := by
  decide +kernel
noncomputable def c1849 : VerifiedNonhalting4 := ⟨c1849M,
  GhostNGram.check_neverHalts c1849M c1849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1849t_closed)⟩
noncomputable def c1850M : Machine 4 := unpackMachine4 179701597
noncomputable def c1850t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0cc02000b00230f80cdc3c400d00c403003f30fc03c70cd
noncomputable def c1850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1850t⟩
theorem c1850t_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850t.values = true := by
  decide +kernel
noncomputable def c1850 : VerifiedNonhalting4 := ⟨c1850M,
  GhostNGram.check_neverHalts c1850M c1850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1850t_closed)⟩
noncomputable def c1851M : Machine 4 := unpackMachine4 179861597
noncomputable def c1851t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c330fb0cd300b00300340f1c3c70fc00c00fc00c40cd
noncomputable def c1851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1851t⟩
theorem c1851t_closed : every (GhostNGram.checkLocal c1851M c1851S 1) c1851t.values = true := by
  decide +kernel
noncomputable def c1851 : VerifiedNonhalting4 := ⟨c1851M,
  GhostNGram.check_neverHalts c1851M c1851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1851t_closed)⟩
noncomputable def c1852M : Machine 4 := unpackMachine4 180981597
noncomputable def c1852tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x340f1c3c70fc00c3c3003f0031
noncomputable def c1852tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0cc3203370cd3334c3e
noncomputable def c1852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c1852tl c1852tr
noncomputable def c1852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1852t⟩
theorem c1852tl_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852tl.values = true := by
  decide +kernel
theorem c1852tr_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852tr.values = true := by
  decide +kernel
theorem c1852t_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c1852tl c1852tr (by decide +kernel) c1852tl_closed c1852tr_closed
noncomputable def c1852 : VerifiedNonhalting4 := ⟨c1852M,
  GhostNGram.check_neverHalts c1852M c1852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1852t_closed)⟩
noncomputable def c1853M : Machine 4 := unpackMachine4 181141597
noncomputable def c1853t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e0f0c0cd30cbc32f0c40f100c00fc00c400d
noncomputable def c1853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1853t⟩
theorem c1853t_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853t.values = true := by
  decide +kernel
noncomputable def c1853 : VerifiedNonhalting4 := ⟨c1853M,
  GhostNGram.check_neverHalts c1853M c1853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1853t_closed)⟩
noncomputable def c1854M : Machine 4 := unpackMachine4 181301597
noncomputable def c1854t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc32f0c8c3e03c400d00c00fc00c40cd
noncomputable def c1854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1854t⟩
theorem c1854t_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854t.values = true := by
  decide +kernel
noncomputable def c1854 : VerifiedNonhalting4 := ⟨c1854M,
  GhostNGram.check_neverHalts c1854M c1854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1854t_closed)⟩
noncomputable def c1855M : Machine 4 := unpackMachine4 181461597
noncomputable def c1855tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x340f1c3c403100c00fcc3f3031
noncomputable def c1855tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3c33f0fc03c334c3230f83c3
noncomputable def c1855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1855tl c1855tr
noncomputable def c1855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1855t⟩
theorem c1855tl_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855tl.values = true := by
  decide +kernel
theorem c1855tr_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855tr.values = true := by
  decide +kernel
theorem c1855t_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1855tl c1855tr (by decide +kernel) c1855tl_closed c1855tr_closed
noncomputable def c1855 : VerifiedNonhalting4 := ⟨c1855M,
  GhostNGram.check_neverHalts c1855M c1855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1855t_closed)⟩
noncomputable def c1856M : Machine 4 := unpackMachine4 179229597
noncomputable def c1856t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c3fe3ff80fe00f8c3e33f80cd03c43f103f003003c03f00ff03cd
noncomputable def c1856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1856t⟩
theorem c1856t_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856t.values = true := by
  decide +kernel
noncomputable def c1856 : VerifiedNonhalting4 := ⟨c1856M,
  GhostNGram.check_neverHalts c1856M c1856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1856t_closed)⟩
noncomputable def c1857M : Machine 4 := unpackMachine4 1459237597
noncomputable def c1857t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30f83c303c403003f00cd
noncomputable def c1857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1857t⟩
theorem c1857t_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857t.values = true := by
  decide +kernel
noncomputable def c1857 : VerifiedNonhalting4 := ⟨c1857M,
  GhostNGram.check_neverHalts c1857M c1857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1857t_closed)⟩
noncomputable def c1858M : Machine 4 := unpackMachine4 7859237597
noncomputable def c1858t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30f83c303c403003f00cd
noncomputable def c1858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1858t⟩
theorem c1858t_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858t.values = true := by
  decide +kernel
noncomputable def c1858 : VerifiedNonhalting4 := ⟨c1858M,
  GhostNGram.check_neverHalts c1858M c1858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1858t_closed)⟩
noncomputable def c1859M : Machine 4 := unpackMachine4 14259237597
noncomputable def c1859t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3e0f0c0f100c0c3003f00cd
noncomputable def c1859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1859t⟩
theorem c1859t_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859t.values = true := by
  decide +kernel
noncomputable def c1859 : VerifiedNonhalting4 := ⟨c1859M,
  GhostNGram.check_neverHalts c1859M c1859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1859t_closed)⟩
noncomputable def c1860M : Machine 4 := unpackMachine4 20659237597
noncomputable def c1860t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc03f03fcffe30f8cfe0f0c0cd03c43f103f003003c03f00ff03cd
noncomputable def c1860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1860t⟩
theorem c1860t_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860t.values = true := by
  decide +kernel
noncomputable def c1860 : VerifiedNonhalting4 := ⟨c1860M,
  GhostNGram.check_neverHalts c1860M c1860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1860t_closed)⟩
noncomputable def c1861M : Machine 4 := unpackMachine4 21939237597
noncomputable def c1861t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f30f83c303c403003f00cd
noncomputable def c1861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1861t⟩
theorem c1861t_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861t.values = true := by
  decide +kernel
noncomputable def c1861 : VerifiedNonhalting4 := ⟨c1861M,
  GhostNGram.check_neverHalts c1861M c1861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1861t_closed)⟩
noncomputable def c1862M : Machine 4 := unpackMachine4 179581597
noncomputable def c1862tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f1ccc4f31fcc4c31f0c70fc00c00fcc0c4331
noncomputable def c1862tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc3ff0cc3e0f0f3c3f008cc203370cd300bcc2
noncomputable def c1862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c1862tl c1862tr
noncomputable def c1862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1862t⟩
theorem c1862tl_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862tl.values = true := by
  decide +kernel
theorem c1862tr_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862tr.values = true := by
  decide +kernel
theorem c1862t_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c1862tl c1862tr (by decide +kernel) c1862tl_closed c1862tr_closed
noncomputable def c1862 : VerifiedNonhalting4 := ⟨c1862M,
  GhostNGram.check_neverHalts c1862M c1862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1862t_closed)⟩
noncomputable def c1863M : Machine 4 := unpackMachine4 179741597
noncomputable def c1863t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3c3fb3fec0f8cc23f08c3e033433103c4ff000c0cf003f03cd
noncomputable def c1863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1863t⟩
theorem c1863t_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863t.values = true := by
  decide +kernel
noncomputable def c1863 : VerifiedNonhalting4 := ⟨c1863M,
  GhostNGram.check_neverHalts c1863M c1863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1863t_closed)⟩
noncomputable def c1864M : Machine 4 := unpackMachine4 181181597
noncomputable def c1864t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333c8c3e30cbc0d0337c32003433103c403100c00fcf0c4c0d
noncomputable def c1864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1864t⟩
theorem c1864t_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864t.values = true := by
  decide +kernel
noncomputable def c1864 : VerifiedNonhalting4 := ⟨c1864M,
  GhostNGram.check_neverHalts c1864M c1864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1864t_closed)⟩
noncomputable def c1865M : Machine 4 := unpackMachine4 179589597
noncomputable def c1865t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c30c08c3e03c403003f00cd
noncomputable def c1865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1865t⟩
theorem c1865t_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865t.values = true := by
  decide +kernel
noncomputable def c1865 : VerifiedNonhalting4 := ⟨c1865M,
  GhostNGram.check_neverHalts c1865M c1865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1865t_closed)⟩
noncomputable def c1866M : Machine 4 := unpackMachine4 179909597
noncomputable def c1866tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x2c00800d03370cd00c40f100c00fcc3f30f1
noncomputable def c1866tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0c0c3c30c3c330f80030c0b3023c0b003
noncomputable def c1866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1866tl c1866tr
noncomputable def c1866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1866t⟩
theorem c1866tl_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866tl.values = true := by
  decide +kernel
theorem c1866tr_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866tr.values = true := by
  decide +kernel
theorem c1866t_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1866tl c1866tr (by decide +kernel) c1866tl_closed c1866tr_closed
noncomputable def c1866 : VerifiedNonhalting4 := ⟨c1866M,
  GhostNGram.check_neverHalts c1866M c1866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1866t_closed)⟩
noncomputable def c1867M : Machine 4 := unpackMachine4 181509597
noncomputable def c1867tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0cb00d03370cdc0c40f100c00fcc3f30f1
noncomputable def c1867tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc3ff0fcc30f0f3c330fbc03ccc8f32fcc8cc3
noncomputable def c1867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1867tl c1867tr
noncomputable def c1867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1867t⟩
theorem c1867tl_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867tl.values = true := by
  decide +kernel
theorem c1867tr_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867tr.values = true := by
  decide +kernel
theorem c1867t_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1867tl c1867tr (by decide +kernel) c1867tl_closed c1867tr_closed
noncomputable def c1867 : VerifiedNonhalting4 := ⟨c1867M,
  GhostNGram.check_neverHalts c1867M c1867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1867t_closed)⟩
noncomputable def c1868M : Machine 4 := unpackMachine4 179277597
noncomputable def c1868t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c330f830303c403003f00cd
noncomputable def c1868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1868t⟩
theorem c1868t_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868t.values = true := by
  decide +kernel
noncomputable def c1868 : VerifiedNonhalting4 := ⟨c1868M,
  GhostNGram.check_neverHalts c1868M c1868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1868t_closed)⟩
noncomputable def c1869M : Machine 4 := unpackMachine4 11699293597
noncomputable def c1869t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30f83030f0c0f100c0c3c03f00fd
noncomputable def c1869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1869t⟩
theorem c1869t_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869t.values = true := by
  decide +kernel
noncomputable def c1869 : VerifiedNonhalting4 := ⟨c1869M,
  GhostNGram.check_neverHalts c1869M c1869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1869t_closed)⟩
noncomputable def c1870M : Machine 4 := unpackMachine4 179621597
noncomputable def c1870tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f40f1c3c703100c00fcc3f3c31
noncomputable def c1870tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3c33f0cc3ec3f4c02f0083c3
noncomputable def c1870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1870tl c1870tr
noncomputable def c1870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1870t⟩
theorem c1870tl_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870tl.values = true := by
  decide +kernel
theorem c1870tr_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870tr.values = true := by
  decide +kernel
theorem c1870t_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1870tl c1870tr (by decide +kernel) c1870tl_closed c1870tr_closed
noncomputable def c1870 : VerifiedNonhalting4 := ⟨c1870M,
  GhostNGram.check_neverHalts c1870M c1870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1870t_closed)⟩
noncomputable def c1871M : Machine 4 := unpackMachine4 179781597
noncomputable def c1871tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f70f130f7c3100c00fcc3f00f1
noncomputable def c1871tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3c33f0cc3e000b002f0083c3
noncomputable def c1871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1871tl c1871tr
noncomputable def c1871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1871t⟩
theorem c1871tl_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871tl.values = true := by
  decide +kernel
theorem c1871tr_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871tr.values = true := by
  decide +kernel
theorem c1871t_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1871tl c1871tr (by decide +kernel) c1871tl_closed c1871tr_closed
noncomputable def c1871 : VerifiedNonhalting4 := ⟨c1871M,
  GhostNGram.check_neverHalts c1871M c1871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1871t_closed)⟩
noncomputable def c1872M : Machine 4 := unpackMachine4 179941597
noncomputable def c1872tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03c70f130f403100c00fcc3f3c31
noncomputable def c1872tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3c33f0f003300bc0230f83c3
noncomputable def c1872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1872tl c1872tr
noncomputable def c1872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1872t⟩
theorem c1872tl_closed : every (GhostNGram.checkLocal c1872M c1872S 1) c1872tl.values = true := by
  decide +kernel
theorem c1872tr_closed : every (GhostNGram.checkLocal c1872M c1872S 1) c1872tr.values = true := by
  decide +kernel
theorem c1872t_closed : every (GhostNGram.checkLocal c1872M c1872S 1) c1872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1872tl c1872tr (by decide +kernel) c1872tl_closed c1872tr_closed
noncomputable def c1872 : VerifiedNonhalting4 := ⟨c1872M,
  GhostNGram.check_neverHalts c1872M c1872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1872t_closed)⟩
noncomputable def c1873M : Machine 4 := unpackMachine4 180421597
noncomputable def c1873t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0fdf008c3e03c4c3d00c00fcf0c7c3d
noncomputable def c1873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1873t⟩
theorem c1873t_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873t.values = true := by
  decide +kernel
noncomputable def c1873 : VerifiedNonhalting4 := ⟨c1873M,
  GhostNGram.check_neverHalts c1873M c1873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1873t_closed)⟩
noncomputable def c1874M : Machine 4 := unpackMachine4 181061597
noncomputable def c1874t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3e0f0fcfd03f4cfdf0c80f130f40fc00c3c30f0c7c3d
noncomputable def c1874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1874t⟩
theorem c1874t_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874t.values = true := by
  decide +kernel
noncomputable def c1874 : VerifiedNonhalting4 := ⟨c1874M,
  GhostNGram.check_neverHalts c1874M c1874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1874t_closed)⟩
noncomputable def c1875M : Machine 4 := unpackMachine4 181221597
noncomputable def c1875t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303f7c3230f80f100c00fcf0c4c3d
noncomputable def c1875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1875t⟩
theorem c1875t_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875t.values = true := by
  decide +kernel
noncomputable def c1875 : VerifiedNonhalting4 := ⟨c1875M,
  GhostNGram.check_neverHalts c1875M c1875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1875t_closed)⟩
noncomputable def c1876M : Machine 4 := unpackMachine4 181381597
noncomputable def c1876t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303f7c3230f80f100c00fcf0c4c3d
noncomputable def c1876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1876t⟩
theorem c1876t_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876t.values = true := by
  decide +kernel
noncomputable def c1876 : VerifiedNonhalting4 := ⟨c1876M,
  GhostNGram.check_neverHalts c1876M c1876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1876t_closed)⟩
noncomputable def c1877M : Machine 4 := unpackMachine4 181541597
noncomputable def c1877tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03c70f130f703100c00fcc3f3c31
noncomputable def c1877tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3c33f0fc0330cbc3230f83c3
noncomputable def c1877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1877tl c1877tr
noncomputable def c1877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1877t⟩
theorem c1877tl_closed : every (GhostNGram.checkLocal c1877M c1877S 1) c1877tl.values = true := by
  decide +kernel
theorem c1877tr_closed : every (GhostNGram.checkLocal c1877M c1877S 1) c1877tr.values = true := by
  decide +kernel
theorem c1877t_closed : every (GhostNGram.checkLocal c1877M c1877S 1) c1877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1877tl c1877tr (by decide +kernel) c1877tl_closed c1877tr_closed
noncomputable def c1877 : VerifiedNonhalting4 := ⟨c1877M,
  GhostNGram.check_neverHalts c1877M c1877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1877t_closed)⟩
noncomputable def c1878M : Machine 4 := unpackMachine4 182021597
noncomputable def c1878t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f83c333f7cfdf0c8c3df0f7c3100c00fc03c40fd
noncomputable def c1878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1878t⟩
theorem c1878t_closed : every (GhostNGram.checkLocal c1878M c1878S 1) c1878t.values = true := by
  decide +kernel
noncomputable def c1878 : VerifiedNonhalting4 := ⟨c1878M,
  GhostNGram.check_neverHalts c1878M c1878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1878t_closed)⟩
noncomputable def c1879M : Machine 4 := unpackMachine4 179309597
noncomputable def c1879t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30f83c303c403003f00fd
noncomputable def c1879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1879t⟩
theorem c1879t_closed : every (GhostNGram.checkLocal c1879M c1879S 1) c1879t.values = true := by
  decide +kernel
noncomputable def c1879 : VerifiedNonhalting4 := ⟨c1879M,
  GhostNGram.check_neverHalts c1879M c1879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1879t_closed)⟩
noncomputable def c1880M : Machine 4 := unpackMachine4 1459317597
noncomputable def c1880t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303c3cf30fbc3e0f0c0f133c40fc00c303033f00fd
noncomputable def c1880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1880t⟩
theorem c1880t_closed : every (GhostNGram.checkLocal c1880M c1880S 1) c1880t.values = true := by
  decide +kernel
noncomputable def c1880 : VerifiedNonhalting4 := ⟨c1880M,
  GhostNGram.check_neverHalts c1880M c1880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1880t_closed)⟩
noncomputable def c1881M : Machine 4 := unpackMachine4 10419317597
noncomputable def c1881tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e0fc40fd0ff43fc00c00f003f00f1
noncomputable def c1881tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333cffe0cf8f3e33f83c3
noncomputable def c1881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1881tl c1881tr
noncomputable def c1881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1881t⟩
theorem c1881tl_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881tl.values = true := by
  decide +kernel
theorem c1881tr_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881tr.values = true := by
  decide +kernel
theorem c1881t_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1881tl c1881tr (by decide +kernel) c1881tl_closed c1881tr_closed
noncomputable def c1881 : VerifiedNonhalting4 := ⟨c1881M,
  GhostNGram.check_neverHalts c1881M c1881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1881t_closed)⟩
noncomputable def c1882M : Machine 4 := unpackMachine4 14259317597
noncomputable def c1882t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ffcfd30f83c303c40fd00c3c3003f0cfd
noncomputable def c1882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1882t⟩
theorem c1882t_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882t.values = true := by
  decide +kernel
noncomputable def c1882 : VerifiedNonhalting4 := ⟨c1882M,
  GhostNGram.check_neverHalts c1882M c1882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1882t_closed)⟩
noncomputable def c1883M : Machine 4 := unpackMachine4 20659317597
noncomputable def c1883t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f30f83c303c403003f00fd
noncomputable def c1883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1883t⟩
theorem c1883t_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883t.values = true := by
  decide +kernel
noncomputable def c1883 : VerifiedNonhalting4 := ⟨c1883M,
  GhostNGram.check_neverHalts c1883M c1883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1883t_closed)⟩
noncomputable def c1884M : Machine 4 := unpackMachine4 21939317597
noncomputable def c1884t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f30f83c303c403003f00fd
noncomputable def c1884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1884t⟩
theorem c1884t_closed : every (GhostNGram.checkLocal c1884M c1884S 1) c1884t.values = true := by
  decide +kernel
noncomputable def c1884 : VerifiedNonhalting4 := ⟨c1884M,
  GhostNGram.check_neverHalts c1884M c1884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1884t_closed)⟩
noncomputable def c1885M : Machine 4 := unpackMachine4 23219317597
noncomputable def c1885tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff43f103f43fc00c03f003f00f1
noncomputable def c1885tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fcffe03f8cfe0ff83c3
noncomputable def c1885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1885tl c1885tr
noncomputable def c1885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1885t⟩
theorem c1885tl_closed : every (GhostNGram.checkLocal c1885M c1885S 1) c1885tl.values = true := by
  decide +kernel
theorem c1885tr_closed : every (GhostNGram.checkLocal c1885M c1885S 1) c1885tr.values = true := by
  decide +kernel
theorem c1885t_closed : every (GhostNGram.checkLocal c1885M c1885S 1) c1885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1885tl c1885tr (by decide +kernel) c1885tl_closed c1885tr_closed
noncomputable def c1885 : VerifiedNonhalting4 := ⟨c1885M,
  GhostNGram.check_neverHalts c1885M c1885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1885t_closed)⟩
noncomputable def c1886M : Machine 4 := unpackMachine4 24499317597
noncomputable def c1886t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c330fc0fd00c00fc03c4c3e
noncomputable def c1886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1886t⟩
theorem c1886t_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886t.values = true := by
  decide +kernel
noncomputable def c1886 : VerifiedNonhalting4 := ⟨c1886M,
  GhostNGram.check_neverHalts c1886M c1886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1886t_closed)⟩
noncomputable def c1887M : Machine 4 := unpackMachine4 180789597
noncomputable def c1887t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3030f0ccfe0f08c3e3ff83f103f43fc00c00fc03c43fd
noncomputable def c1887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1887t⟩
theorem c1887t_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887t.values = true := by
  decide +kernel
noncomputable def c1887 : VerifiedNonhalting4 := ⟨c1887M,
  GhostNGram.check_neverHalts c1887M c1887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1887t_closed)⟩
noncomputable def c1888M : Machine 4 := unpackMachine4 2867213597
noncomputable def c1888t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30f83c303c403003f000d
noncomputable def c1888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1888t⟩
theorem c1888t_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888t.values = true := by
  decide +kernel
noncomputable def c1888 : VerifiedNonhalting4 := ⟨c1888M,
  GhostNGram.check_neverHalts c1888M c1888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1888t_closed)⟩
noncomputable def c1889M : Machine 4 := unpackMachine4 2867237597
noncomputable def c1889t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c0030f0c00d00c00fc03c4c3e
noncomputable def c1889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1889t⟩
theorem c1889t_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889t.values = true := by
  decide +kernel
noncomputable def c1889 : VerifiedNonhalting4 := ⟨c1889M,
  GhostNGram.check_neverHalts c1889M c1889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1889t_closed)⟩
noncomputable def c1890M : Machine 4 := unpackMachine4 2867253597
noncomputable def c1890t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30f83c303c403003f000d
noncomputable def c1890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1890t⟩
theorem c1890t_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890t.values = true := by
  decide +kernel
noncomputable def c1890 : VerifiedNonhalting4 := ⟨c1890M,
  GhostNGram.check_neverHalts c1890M c1890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1890t_closed)⟩
noncomputable def c1891M : Machine 4 := unpackMachine4 2867277597
noncomputable def c1891t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c0030f0c00d00c00fc03c4c3e
noncomputable def c1891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1891t⟩
theorem c1891t_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891t.values = true := by
  decide +kernel
noncomputable def c1891 : VerifiedNonhalting4 := ⟨c1891M,
  GhostNGram.check_neverHalts c1891M c1891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1891t_closed)⟩
noncomputable def c1892M : Machine 4 := unpackMachine4 2867293597
noncomputable def c1892t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0fd30f83c303f00f100c0c3030f003d
noncomputable def c1892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1892t⟩
theorem c1892t_closed : every (GhostNGram.checkLocal c1892M c1892S 1) c1892t.values = true := by
  decide +kernel
noncomputable def c1892 : VerifiedNonhalting4 := ⟨c1892M,
  GhostNGram.check_neverHalts c1892M c1892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1892t_closed)⟩
noncomputable def c1893M : Machine 4 := unpackMachine4 2867317597
noncomputable def c1893t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cf3f0c0cf0f0f003300f3c330fb0f100f70fc00c00fc03c4003
noncomputable def c1893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1893t⟩
theorem c1893t_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893t.values = true := by
  decide +kernel
noncomputable def c1893 : VerifiedNonhalting4 := ⟨c1893M,
  GhostNGram.check_neverHalts c1893M c1893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1893t_closed)⟩
noncomputable def c1894M : Machine 4 := unpackMachine4 2867333597
noncomputable def c1894t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c3c3033ccfe0ff4c3e3ff803d03c43f103f003003c03f00ff00fd
noncomputable def c1894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1894t⟩
theorem c1894t_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894t.values = true := by
  decide +kernel
noncomputable def c1894 : VerifiedNonhalting4 := ⟨c1894M,
  GhostNGram.check_neverHalts c1894M c1894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1894t_closed)⟩
noncomputable def c1895M : Machine 4 := unpackMachine4 2867341597
noncomputable def c1895t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30f83c303c403003f003d
noncomputable def c1895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1895t⟩
theorem c1895t_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895t.values = true := by
  decide +kernel
noncomputable def c1895 : VerifiedNonhalting4 := ⟨c1895M,
  GhostNGram.check_neverHalts c1895M c1895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1895t_closed)⟩
noncomputable def c1896M : Machine 4 := unpackMachine4 4147205597
noncomputable def c1896t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c3c3033c3fe03f8cfe3ff803e03c43f103f003003c03f00ff0c3e
noncomputable def c1896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1896t⟩
theorem c1896t_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896t.values = true := by
  decide +kernel
noncomputable def c1896 : VerifiedNonhalting4 := ⟨c1896M,
  GhostNGram.check_neverHalts c1896M c1896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1896t_closed)⟩
noncomputable def c1897M : Machine 4 := unpackMachine4 9269285597
noncomputable def c1897t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0f0c0cff3f8c3ef0fbffe33c833103c4cfc00c00fc3ff0ff2
noncomputable def c1897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1897t⟩
theorem c1897t_closed : every (GhostNGram.checkLocal c1897M c1897S 1) c1897t.values = true := by
  decide +kernel
noncomputable def c1897 : VerifiedNonhalting4 := ⟨c1897M,
  GhostNGram.check_neverHalts c1897M c1897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1897t_closed)⟩
noncomputable def c1898M : Machine 4 := unpackMachine4 10547525597
noncomputable def c1898t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30f83c303c403003f0302
noncomputable def c1898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1898t⟩
theorem c1898t_closed : every (GhostNGram.checkLocal c1898M c1898S 1) c1898t.values = true := by
  decide +kernel
noncomputable def c1898 : VerifiedNonhalting4 := ⟨c1898M,
  GhostNGram.check_neverHalts c1898M c1898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1898t_closed)⟩
noncomputable def c1899M : Machine 4 := unpackMachine4 10549125597
noncomputable def c1899t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0f0c0cff3f8c3ef0fbffe3fc40f133c4cfc00c00fc3ff0332
noncomputable def c1899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1899t⟩
theorem c1899t_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899t.values = true := by
  decide +kernel
noncomputable def c1899 : VerifiedNonhalting4 := ⟨c1899M,
  GhostNGram.check_neverHalts c1899M c1899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1899t_closed)⟩
noncomputable def c1900M : Machine 4 := unpackMachine4 10549285597
noncomputable def c1900t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0f0c0cff3f8c3ef0fbffe33c80f10cc8cfc00c00fc3ff0ff2
noncomputable def c1900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1900t⟩
theorem c1900t_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900t.values = true := by
  decide +kernel
noncomputable def c1900 : VerifiedNonhalting4 := ⟨c1900M,
  GhostNGram.check_neverHalts c1900M c1900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1900t_closed)⟩
noncomputable def c1901M : Machine 4 := unpackMachine4 14387205597
noncomputable def c1901t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30f83c303f003030f00f1
noncomputable def c1901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1901t⟩
theorem c1901t_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901t.values = true := by
  decide +kernel
noncomputable def c1901 : VerifiedNonhalting4 := ⟨c1901M,
  GhostNGram.check_neverHalts c1901M c1901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1901t_closed)⟩
noncomputable def c1902M : Machine 4 := unpackMachine4 15667237597
noncomputable def c1902t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffcf0f0030f0cfc330fb0f130370fc00c00fc03c4003
noncomputable def c1902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1902t⟩
theorem c1902t_closed : every (GhostNGram.checkLocal c1902M c1902S 1) c1902t.values = true := by
  decide +kernel
noncomputable def c1902 : VerifiedNonhalting4 := ⟨c1902M,
  GhostNGram.check_neverHalts c1902M c1902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1902t_closed)⟩
noncomputable def c1903M : Machine 4 := unpackMachine4 15667269597
noncomputable def c1903tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd0fc4c0d3c343fc00c00f003f00f1
noncomputable def c1903tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3ff83c303fcf3e00f8c3e0cf8cfe
noncomputable def c1903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1903tl c1903tr
noncomputable def c1903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1903t⟩
theorem c1903tl_closed : every (GhostNGram.checkLocal c1903M c1903S 1) c1903tl.values = true := by
  decide +kernel
theorem c1903tr_closed : every (GhostNGram.checkLocal c1903M c1903S 1) c1903tr.values = true := by
  decide +kernel
theorem c1903t_closed : every (GhostNGram.checkLocal c1903M c1903S 1) c1903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1903tl c1903tr (by decide +kernel) c1903tl_closed c1903tr_closed
noncomputable def c1903 : VerifiedNonhalting4 := ⟨c1903M,
  GhostNGram.check_neverHalts c1903M c1903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1903t_closed)⟩
noncomputable def c1904M : Machine 4 := unpackMachine4 15667293597
noncomputable def c1904t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff0f0fcfd30f80fff0f40f130f7c3c00c3c3003f0cfd
noncomputable def c1904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1904t⟩
theorem c1904t_closed : every (GhostNGram.checkLocal c1904M c1904S 1) c1904t.values = true := by
  decide +kernel
noncomputable def c1904 : VerifiedNonhalting4 := ⟨c1904M,
  GhostNGram.check_neverHalts c1904M c1904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1904t_closed)⟩
noncomputable def c1905M : Machine 4 := unpackMachine4 15667317597
noncomputable def c1905t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fffc303ff3c3f00c3c33f0c00330f4c3e03c403003f30fcc3c7003
noncomputable def c1905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1905t⟩
theorem c1905t_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905t.values = true := by
  decide +kernel
noncomputable def c1905 : VerifiedNonhalting4 := ⟨c1905M,
  GhostNGram.check_neverHalts c1905M c1905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1905t_closed)⟩
noncomputable def c1906M : Machine 4 := unpackMachine4 15667333597
noncomputable def c1906t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30f83c303c403003f0c3d
noncomputable def c1906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1906t⟩
theorem c1906t_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906t.values = true := by
  decide +kernel
noncomputable def c1906 : VerifiedNonhalting4 := ⟨c1906M,
  GhostNGram.check_neverHalts c1906M c1906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1906t_closed)⟩
noncomputable def c1907M : Machine 4 := unpackMachine4 15667341597
noncomputable def c1907t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc3c303fccfe3ff4c3e3ff8cfd30f40fd03c403003f03fc0fc43fd
noncomputable def c1907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1907t⟩
theorem c1907t_closed : every (GhostNGram.checkLocal c1907M c1907S 1) c1907t.values = true := by
  decide +kernel
noncomputable def c1907 : VerifiedNonhalting4 := ⟨c1907M,
  GhostNGram.check_neverHalts c1907M c1907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1907t_closed)⟩
noncomputable def c1908M : Machine 4 := unpackMachine4 15667349597
noncomputable def c1908tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43f130f43fc00c03f003f00f1
noncomputable def c1908tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3c303fc3fe30f80fe33f8ffe
noncomputable def c1908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1908tl c1908tr
noncomputable def c1908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1908t⟩
theorem c1908tl_closed : every (GhostNGram.checkLocal c1908M c1908S 1) c1908tl.values = true := by
  decide +kernel
theorem c1908tr_closed : every (GhostNGram.checkLocal c1908M c1908S 1) c1908tr.values = true := by
  decide +kernel
theorem c1908t_closed : every (GhostNGram.checkLocal c1908M c1908S 1) c1908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1908tl c1908tr (by decide +kernel) c1908tl_closed c1908tr_closed
noncomputable def c1908 : VerifiedNonhalting4 := ⟨c1908M,
  GhostNGram.check_neverHalts c1908M c1908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1908t_closed)⟩
noncomputable def c1909M : Machine 4 := unpackMachine4 15667357597
noncomputable def c1909t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30f83c303c403003f0c3d
noncomputable def c1909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1909t⟩
theorem c1909t_closed : every (GhostNGram.checkLocal c1909M c1909S 1) c1909t.values = true := by
  decide +kernel
noncomputable def c1909 : VerifiedNonhalting4 := ⟨c1909M,
  GhostNGram.check_neverHalts c1909M c1909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1909t_closed)⟩
noncomputable def c1910M : Machine 4 := unpackMachine4 16947205597
noncomputable def c1910t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0c0ff03c403003f0c3e
noncomputable def c1910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1910t⟩
theorem c1910t_closed : every (GhostNGram.checkLocal c1910M c1910S 1) c1910t.values = true := by
  decide +kernel
noncomputable def c1910 : VerifiedNonhalting4 := ⟨c1910M,
  GhostNGram.check_neverHalts c1910M c1910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1910t_closed)⟩
noncomputable def c1911M : Machine 4 := unpackMachine4 499373597
noncomputable def c1911tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c43fccff0331c0f00fc00c00f00fc30fc
noncomputable def c1911tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc33ff8cc30f0cc3e0c34cc23f08cfe
noncomputable def c1911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1911tl c1911tr
noncomputable def c1911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1911t⟩
theorem c1911tl_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911tl.values = true := by
  decide +kernel
theorem c1911tr_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911tr.values = true := by
  decide +kernel
theorem c1911t_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1911tl c1911tr (by decide +kernel) c1911tl_closed c1911tr_closed
noncomputable def c1911 : VerifiedNonhalting4 := ⟨c1911M,
  GhostNGram.check_neverHalts c1911M c1911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1911t_closed)⟩
noncomputable def c1912M : Machine 4 := unpackMachine4 499381597
noncomputable def c1912tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1cff033103c70fc00c303c03f03fc
noncomputable def c1912tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0ccc30f0ccfe3308fc230f8ffe
noncomputable def c1912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1912tl c1912tr
noncomputable def c1912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1912t⟩
theorem c1912tl_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912tl.values = true := by
  decide +kernel
theorem c1912tr_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912tr.values = true := by
  decide +kernel
theorem c1912t_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1912tl c1912tr (by decide +kernel) c1912tl_closed c1912tr_closed
noncomputable def c1912 : VerifiedNonhalting4 := ⟨c1912M,
  GhostNGram.check_neverHalts c1912M c1912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1912t_closed)⟩
noncomputable def c1913M : Machine 4 := unpackMachine4 499389597
noncomputable def c1913tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff33fc0cc40fc00c003cc0f30fc
noncomputable def c1913tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3030ccc30f0cfc20308cc20f08c3e
noncomputable def c1913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1913tl c1913tr
noncomputable def c1913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1913t⟩
theorem c1913tl_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913tl.values = true := by
  decide +kernel
theorem c1913tr_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913tr.values = true := by
  decide +kernel
theorem c1913t_closed : every (GhostNGram.checkLocal c1913M c1913S 1) c1913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1913tl c1913tr (by decide +kernel) c1913tl_closed c1913tr_closed
noncomputable def c1913 : VerifiedNonhalting4 := ⟨c1913M,
  GhostNGram.check_neverHalts c1913M c1913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1913t_closed)⟩
noncomputable def c1914M : Machine 4 := unpackMachine4 499397597
noncomputable def c1914t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc3330c3c330f8cc23f080c303c73fc0cc40fc00c303cc3f030d
noncomputable def c1914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1914t⟩
theorem c1914t_closed : every (GhostNGram.checkLocal c1914M c1914S 1) c1914t.values = true := by
  decide +kernel
noncomputable def c1914 : VerifiedNonhalting4 := ⟨c1914M,
  GhostNGram.check_neverHalts c1914M c1914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1914t_closed)⟩
noncomputable def c1915M : Machine 4 := unpackMachine4 499413597
noncomputable def c1915t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0ccc30f0cc3e3308fc23cf80f1cff033103f0030c0f333cc3f030d
noncomputable def c1915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1915t⟩
theorem c1915t_closed : every (GhostNGram.checkLocal c1915M c1915S 1) c1915t.values = true := by
  decide +kernel
noncomputable def c1915 : VerifiedNonhalting4 := ⟨c1915M,
  GhostNGram.check_neverHalts c1915M c1915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1915t_closed)⟩
noncomputable def c1916M : Machine 4 := unpackMachine4 499429597
noncomputable def c1916tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1c3f33fc0cc733c00c0330c0f00fc
noncomputable def c1916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0ccc30f0cc3e0008cc23f08f3e
noncomputable def c1916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1916tl c1916tr
noncomputable def c1916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1916t⟩
theorem c1916tl_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916tl.values = true := by
  decide +kernel
theorem c1916tr_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916tr.values = true := by
  decide +kernel
theorem c1916t_closed : every (GhostNGram.checkLocal c1916M c1916S 1) c1916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1916tl c1916tr (by decide +kernel) c1916tl_closed c1916tr_closed
noncomputable def c1916 : VerifiedNonhalting4 := ⟨c1916M,
  GhostNGram.check_neverHalts c1916M c1916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1916t_closed)⟩
noncomputable def c1917M : Machine 4 := unpackMachine4 499469597
noncomputable def c1917t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc330f8cc23f08cc303c73fc0cc40fc00c303cc3f033d
noncomputable def c1917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1917t⟩
theorem c1917t_closed : every (GhostNGram.checkLocal c1917M c1917S 1) c1917t.values = true := by
  decide +kernel
noncomputable def c1917 : VerifiedNonhalting4 := ⟨c1917M,
  GhostNGram.check_neverHalts c1917M c1917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1917t_closed)⟩
noncomputable def c1918M : Machine 4 := unpackMachine4 499477597
noncomputable def c1918t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc330f8cc23f08cc303c73fc0cc40fc00c303cc3f033d
noncomputable def c1918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1918t⟩
theorem c1918t_closed : every (GhostNGram.checkLocal c1918M c1918S 1) c1918t.values = true := by
  decide +kernel
noncomputable def c1918 : VerifiedNonhalting4 := ⟨c1918M,
  GhostNGram.check_neverHalts c1918M c1918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1918t_closed)⟩
noncomputable def c1919M : Machine 4 := unpackMachine4 499493597
noncomputable def c1919tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c43fccff0331ccf00fc00c00f0c0f30fc
noncomputable def c1919tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0cffe330c3c330f8f3e0cf4cc23f08cfe
noncomputable def c1919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1919tl c1919tr
noncomputable def c1919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1919t⟩
theorem c1919tl_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919tl.values = true := by
  decide +kernel
theorem c1919tr_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919tr.values = true := by
  decide +kernel
theorem c1919t_closed : every (GhostNGram.checkLocal c1919M c1919S 1) c1919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1919tl c1919tr (by decide +kernel) c1919tl_closed c1919tr_closed
noncomputable def c1919 : VerifiedNonhalting4 := ⟨c1919M,
  GhostNGram.check_neverHalts c1919M c1919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1919t_closed)⟩
noncomputable def c1920M : Machine 4 := unpackMachine4 499501597
noncomputable def c1920t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0ccc30f0cc3e3308fc23cf80f1cff033103f0030c0f333cc3f033d
noncomputable def c1920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1920t⟩
theorem c1920t_closed : every (GhostNGram.checkLocal c1920M c1920S 1) c1920t.values = true := by
  decide +kernel
noncomputable def c1920 : VerifiedNonhalting4 := ⟨c1920M,
  GhostNGram.check_neverHalts c1920M c1920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1920t_closed)⟩
noncomputable def c1921M : Machine 4 := unpackMachine4 499509597
noncomputable def c1921tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c70fccff03310cf333c00c003cc0f00fc
noncomputable def c1921tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3030ccc30f0cc3e0308cc23f08f3e
noncomputable def c1921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1921tl c1921tr
noncomputable def c1921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1921t⟩
theorem c1921tl_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921tl.values = true := by
  decide +kernel
theorem c1921tr_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921tr.values = true := by
  decide +kernel
theorem c1921t_closed : every (GhostNGram.checkLocal c1921M c1921S 1) c1921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1921tl c1921tr (by decide +kernel) c1921tl_closed c1921tr_closed
noncomputable def c1921 : VerifiedNonhalting4 := ⟨c1921M,
  GhostNGram.check_neverHalts c1921M c1921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1921t_closed)⟩
noncomputable def c1922M : Machine 4 := unpackMachine4 499517597
noncomputable def c1922tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c73fc0cc40fc00c303cccf30fc
noncomputable def c1922tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0ccc30f0cf3e3308fc230f80c3
noncomputable def c1922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1922tl c1922tr
noncomputable def c1922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1922t⟩
theorem c1922tl_closed : every (GhostNGram.checkLocal c1922M c1922S 1) c1922tl.values = true := by
  decide +kernel
theorem c1922tr_closed : every (GhostNGram.checkLocal c1922M c1922S 1) c1922tr.values = true := by
  decide +kernel
theorem c1922t_closed : every (GhostNGram.checkLocal c1922M c1922S 1) c1922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1922tl c1922tr (by decide +kernel) c1922tl_closed c1922tr_closed
noncomputable def c1922 : VerifiedNonhalting4 := ⟨c1922M,
  GhostNGram.check_neverHalts c1922M c1922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1922t_closed)⟩
noncomputable def c1923M : Machine 4 := unpackMachine4 499541597
noncomputable def c1923tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333100c70310cc43fc00c00fcc3f33fc
noncomputable def c1923tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3400dc0343f1fcc40f1c3c73f1
noncomputable def c1923tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1923tll c1923tlr
noncomputable def c1923trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc2cf34c02330b0cd3c37f0d03343cd
noncomputable def c1923trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3c33f0cffeff08c3e33f83c3
noncomputable def c1923tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1923trl c1923trr
noncomputable def c1923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c1923tl c1923tr
noncomputable def c1923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1923t⟩
theorem c1923tll_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923tll.values = true := by
  decide +kernel
theorem c1923tlr_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923tlr.values = true := by
  decide +kernel
theorem c1923tl_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1923tll c1923tlr (by decide +kernel) c1923tll_closed c1923tlr_closed
theorem c1923trl_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923trl.values = true := by
  decide +kernel
theorem c1923trr_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923trr.values = true := by
  decide +kernel
theorem c1923tr_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1923trl c1923trr (by decide +kernel) c1923trl_closed c1923trr_closed
theorem c1923t_closed : every (GhostNGram.checkLocal c1923M c1923S 1) c1923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c1923tl c1923tr (by decide +kernel) c1923tl_closed c1923tr_closed
noncomputable def c1923 : VerifiedNonhalting4 := ⟨c1923M,
  GhostNGram.check_neverHalts c1923M c1923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1923t_closed)⟩
noncomputable def c1924M : Machine 4 := unpackMachine4 499573597
noncomputable def c1924tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03433103c4f3000c0c300cc00fc
noncomputable def c1924tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc3e3cf8cc203370cdcf34fc2
noncomputable def c1924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c1924tl c1924tr
noncomputable def c1924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1924t⟩
theorem c1924tl_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924tl.values = true := by
  decide +kernel
theorem c1924tr_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924tr.values = true := by
  decide +kernel
theorem c1924t_closed : every (GhostNGram.checkLocal c1924M c1924S 1) c1924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c1924tl c1924tr (by decide +kernel) c1924tl_closed c1924tr_closed
noncomputable def c1924 : VerifiedNonhalting4 := ⟨c1924M,
  GhostNGram.check_neverHalts c1924M c1924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1924t_closed)⟩
noncomputable def c1925M : Machine 4 := unpackMachine4 499581597
noncomputable def c1925tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc703130c7c310ff33fc00c00fcc3f0031
noncomputable def c1925tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3700d3037c0dc3c73f13cc7f3103c400d
noncomputable def c1925tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c1925tll c1925tlr
noncomputable def c1925trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf308f02fc08cc2cf34c023c37f0dc337c02
noncomputable def c1925trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30f0f3c33f0ccfeff08c3e3cf8ffe
noncomputable def c1925tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1925trl c1925trr
noncomputable def c1925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c1925tl c1925tr
noncomputable def c1925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1925t⟩
theorem c1925tll_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925tll.values = true := by
  decide +kernel
theorem c1925tlr_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925tlr.values = true := by
  decide +kernel
theorem c1925tl_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c1925tll c1925tlr (by decide +kernel) c1925tll_closed c1925tlr_closed
theorem c1925trl_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925trl.values = true := by
  decide +kernel
theorem c1925trr_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925trr.values = true := by
  decide +kernel
theorem c1925tr_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1925trl c1925trr (by decide +kernel) c1925trl_closed c1925trr_closed
theorem c1925t_closed : every (GhostNGram.checkLocal c1925M c1925S 1) c1925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c1925tl c1925tr (by decide +kernel) c1925tl_closed c1925tr_closed
noncomputable def c1925 : VerifiedNonhalting4 := ⟨c1925M,
  GhostNGram.check_neverHalts c1925M c1925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1925t_closed)⟩
noncomputable def c1926M : Machine 4 := unpackMachine4 499589597
noncomputable def c1926t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33c3cc0f803c30cf080c020cc08303e03c3400f1303c4c0fc000c000fc03cc4c0cd
noncomputable def c1926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0x3300), c1926t⟩
theorem c1926t_closed : every (GhostNGram.checkLocal c1926M c1926S 2) c1926t.values = true := by
  decide +kernel
noncomputable def c1926 : VerifiedNonhalting4 := ⟨c1926M,
  GhostNGram.check_neverHalts c1926M c1926S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1926t_closed)⟩
noncomputable def c1927M : Machine 4 := unpackMachine4 499597597
noncomputable def c1927tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303c4c3f133cc4c33103cc400f1300c4cffc000c4c0fc000c000fc30ff0cc31
noncomputable def c1927tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c02cf008300230f34cfcdcc0080f0d33c340c0d00034c00d33034c0cd
noncomputable def c1927tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53233) c1927tll c1927tlr
noncomputable def c1927trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfff80003cc3f83c3ecf0fb33fe0c0f83fc2cff0833c2cfc0b30c2ccf0b303e
noncomputable def c1927trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fc3cff0c33c3cfc0c03c3ccf0c3303ccc0c3c03cc00c0c03cf00c3f03
noncomputable def c1927tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12291) c1927trl c1927trr
noncomputable def c1927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209666) c1927tl c1927tr
noncomputable def c1927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3c3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1927t⟩
theorem c1927tll_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927tll.values = true := by
  decide +kernel
theorem c1927tlr_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927tlr.values = true := by
  decide +kernel
theorem c1927tl_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53233) c1927tll c1927tlr (by decide +kernel) c1927tll_closed c1927tlr_closed
theorem c1927trl_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927trl.values = true := by
  decide +kernel
theorem c1927trr_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927trr.values = true := by
  decide +kernel
theorem c1927tr_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12291) c1927trl c1927trr (by decide +kernel) c1927trl_closed c1927trr_closed
theorem c1927t_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209666) c1927tl c1927tr (by decide +kernel) c1927tl_closed c1927tr_closed
noncomputable def c1927 : VerifiedNonhalting4 := ⟨c1927M,
  GhostNGram.check_neverHalts c1927M c1927S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1927t_closed)⟩
noncomputable def c1928M : Machine 4 := unpackMachine4 499621597
noncomputable def c1928t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0f803c3fc008c0fdcc00833c2003c4f03103cc4c031000c000fcf00c7303d
noncomputable def c1928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1928t⟩
theorem c1928t_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928t.values = true := by
  decide +kernel
noncomputable def c1928 : VerifiedNonhalting4 := ⟨c1928M,
  GhostNGram.check_neverHalts c1928M c1928S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1928t_closed)⟩
noncomputable def c1929M : Machine 4 := unpackMachine4 499629597
noncomputable def c1929tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333dc0f433d03c4f31fcc70f10cc73fcc0c70fc00c00fc0ff3331
noncomputable def c1929tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc3cf0cfc33ff8c3e33f83c33f08cc2f30b3fdfcf70fd300bfc2
noncomputable def c1929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1929tl c1929tr
noncomputable def c1929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1929t⟩
theorem c1929tl_closed : every (GhostNGram.checkLocal c1929M c1929S 1) c1929tl.values = true := by
  decide +kernel
theorem c1929tr_closed : every (GhostNGram.checkLocal c1929M c1929S 1) c1929tr.values = true := by
  decide +kernel
theorem c1929t_closed : every (GhostNGram.checkLocal c1929M c1929S 1) c1929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1929tl c1929tr (by decide +kernel) c1929tl_closed c1929tr_closed
noncomputable def c1929 : VerifiedNonhalting4 := ⟨c1929M,
  GhostNGram.check_neverHalts c1929M c1929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1929t_closed)⟩
noncomputable def c1930M : Machine 4 := unpackMachine4 499653597
noncomputable def c1930tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f10ff033103c4ff000c0cf00fc00fc
noncomputable def c1930tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330f8cfe3ff8cc2c3f43fdcff4fc2
noncomputable def c1930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1930tl c1930tr
noncomputable def c1930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1930t⟩
theorem c1930tl_closed : every (GhostNGram.checkLocal c1930M c1930S 1) c1930tl.values = true := by
  decide +kernel
theorem c1930tr_closed : every (GhostNGram.checkLocal c1930M c1930S 1) c1930tr.values = true := by
  decide +kernel
theorem c1930t_closed : every (GhostNGram.checkLocal c1930M c1930S 1) c1930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1930tl c1930tr (by decide +kernel) c1930tl_closed c1930tr_closed
noncomputable def c1930 : VerifiedNonhalting4 := ⟨c1930M,
  GhostNGram.check_neverHalts c1930M c1930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1930t_closed)⟩
noncomputable def c1931M : Machine 4 := unpackMachine4 499669597
noncomputable def c1931t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e0f0f3fd3308fc203c703d00c00fc0cc70fd
noncomputable def c1931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1931t⟩
theorem c1931t_closed : every (GhostNGram.checkLocal c1931M c1931S 1) c1931t.values = true := by
  decide +kernel
noncomputable def c1931 : VerifiedNonhalting4 := ⟨c1931M,
  GhostNGram.check_neverHalts c1931M c1931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1931t_closed)⟩
noncomputable def c1932M : Machine 4 := unpackMachine4 499677597
noncomputable def c1932tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f433dccf40f100c00fc0cc703d
noncomputable def c1932tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0ccc30f0cf3e3308fc230f80c3
noncomputable def c1932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1932tl c1932tr
noncomputable def c1932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1932t⟩
theorem c1932tl_closed : every (GhostNGram.checkLocal c1932M c1932S 1) c1932tl.values = true := by
  decide +kernel
theorem c1932tr_closed : every (GhostNGram.checkLocal c1932M c1932S 1) c1932tr.values = true := by
  decide +kernel
theorem c1932t_closed : every (GhostNGram.checkLocal c1932M c1932S 1) c1932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1932tl c1932tr (by decide +kernel) c1932tl_closed c1932tr_closed
noncomputable def c1932 : VerifiedNonhalting4 := ⟨c1932M,
  GhostNGram.check_neverHalts c1932M c1932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1932t_closed)⟩
noncomputable def c1933M : Machine 4 := unpackMachine4 499693597
noncomputable def c1933t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3c3fb3fec0f8cc23f08c3e03c43fc0cc4ff000c0cf003f03cd
noncomputable def c1933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1933t⟩
theorem c1933t_closed : every (GhostNGram.checkLocal c1933M c1933S 1) c1933t.values = true := by
  decide +kernel
noncomputable def c1933 : VerifiedNonhalting4 := ⟨c1933M,
  GhostNGram.check_neverHalts c1933M c1933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1933t_closed)⟩
noncomputable def c1934M : Machine 4 := unpackMachine4 499701597
noncomputable def c1934tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x310cc70fc0ff33fc3fc3ff000c0cf0f3c00fc
noncomputable def c1934tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0dfc3400d0c3730dc3c43f13cc7f3103c73f1
noncomputable def c1934tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c1934tll c1934tlr
noncomputable def c1934trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc23f0b0023008cc23f37fcdc3343cdcf34002
noncomputable def c1934trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0c3c3cf0cfc333fb3fec0f8c3ec3f8ffe
noncomputable def c1934tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c1934trl c1934trr
noncomputable def c1934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1934tl c1934tr
noncomputable def c1934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1934t⟩
theorem c1934tll_closed : every (GhostNGram.checkLocal c1934M c1934S 1) c1934tll.values = true := by
  decide +kernel
theorem c1934tlr_closed : every (GhostNGram.checkLocal c1934M c1934S 1) c1934tlr.values = true := by
  decide +kernel
theorem c1934tl_closed : every (GhostNGram.checkLocal c1934M c1934S 1) c1934tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c1934tll c1934tlr (by decide +kernel) c1934tll_closed c1934tlr_closed
theorem c1934trl_closed : every (GhostNGram.checkLocal c1934M c1934S 1) c1934trl.values = true := by
  decide +kernel
theorem c1934trr_closed : every (GhostNGram.checkLocal c1934M c1934S 1) c1934trr.values = true := by
  decide +kernel
theorem c1934tr_closed : every (GhostNGram.checkLocal c1934M c1934S 1) c1934tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c1934trl c1934trr (by decide +kernel) c1934trl_closed c1934trr_closed
theorem c1934t_closed : every (GhostNGram.checkLocal c1934M c1934S 1) c1934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1934tl c1934tr (by decide +kernel) c1934tl_closed c1934tr_closed
noncomputable def c1934 : VerifiedNonhalting4 := ⟨c1934M,
  GhostNGram.check_neverHalts c1934M c1934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1934t_closed)⟩
noncomputable def c1935M : Machine 4 := unpackMachine4 499709597
noncomputable def c1935tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3433103c43f13fc00fc00c0cf00fc03fc
noncomputable def c1935tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c3fecff8ffe03fb0fe3f0b03e30f8cfe
noncomputable def c1935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1935tl c1935tr
noncomputable def c1935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1935t⟩
theorem c1935tl_closed : every (GhostNGram.checkLocal c1935M c1935S 1) c1935tl.values = true := by
  decide +kernel
theorem c1935tr_closed : every (GhostNGram.checkLocal c1935M c1935S 1) c1935tr.values = true := by
  decide +kernel
theorem c1935t_closed : every (GhostNGram.checkLocal c1935M c1935S 1) c1935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1935tl c1935tr (by decide +kernel) c1935tl_closed c1935tr_closed
noncomputable def c1935 : VerifiedNonhalting4 := ⟨c1935M,
  GhostNGram.check_neverHalts c1935M c1935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1935t_closed)⟩
noncomputable def c1936M : Machine 4 := unpackMachine4 499733597
noncomputable def c1936tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3433103c4ff000c033033c00fc
noncomputable def c1936tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f0fecffb33e3f0b03e30f8f3e
noncomputable def c1936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1936tl c1936tr
noncomputable def c1936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1936t⟩
theorem c1936tl_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936tl.values = true := by
  decide +kernel
theorem c1936tr_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936tr.values = true := by
  decide +kernel
theorem c1936t_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1936tl c1936tr (by decide +kernel) c1936tl_closed c1936tr_closed
noncomputable def c1936 : VerifiedNonhalting4 := ⟨c1936M,
  GhostNGram.check_neverHalts c1936M c1936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1936t_closed)⟩
noncomputable def c1937M : Machine 4 := unpackMachine4 499741597
noncomputable def c1937t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff83c330f8fc2c0fb0fe0f3433103c4ff000c0cf003f0cc2
noncomputable def c1937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1937t⟩
theorem c1937t_closed : every (GhostNGram.checkLocal c1937M c1937S 1) c1937t.values = true := by
  decide +kernel
noncomputable def c1937 : VerifiedNonhalting4 := ⟨c1937M,
  GhostNGram.check_neverHalts c1937M c1937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1937t_closed)⟩
noncomputable def c1938M : Machine 4 := unpackMachine4 499749597
noncomputable def c1938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30203083f10cc40f10f34ff003f0cf000c00f00fc03fc
noncomputable def c1938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff83c333f83fecff8c3e03f803e0f08fc2c0fb0fe
noncomputable def c1938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1938tl c1938tr
noncomputable def c1938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1938t⟩
theorem c1938tl_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938tl.values = true := by
  decide +kernel
theorem c1938tr_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938tr.values = true := by
  decide +kernel
theorem c1938t_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1938tl c1938tr (by decide +kernel) c1938tl_closed c1938tr_closed
noncomputable def c1938 : VerifiedNonhalting4 := ⟨c1938M,
  GhostNGram.check_neverHalts c1938M c1938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1938t_closed)⟩
noncomputable def c1939M : Machine 4 := unpackMachine4 499781597
noncomputable def c1939tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3cc700fcfc0c40f313cfc3f3f0000c033f0ccfc000fc
noncomputable def c1939tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cff7f0fd0cff733fdc03c7f03d3fcc7ff31003c4f0fd
noncomputable def c1939tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249649) c1939tll c1939tlr
noncomputable def c1939trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf000bfffd0000b00020fff73ffd03ff70ffdf3ff4fffd
noncomputable def c1939trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3c3f03f803c3c0f0c303e0cf0b33c2fcf08c0fe
noncomputable def c1939tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258050) c1939trl c1939trr
noncomputable def c1939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c1939tl c1939tr
noncomputable def c1939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1939t⟩
theorem c1939tll_closed : every (GhostNGram.checkLocal c1939M c1939S 2) c1939tll.values = true := by
  decide +kernel
theorem c1939tlr_closed : every (GhostNGram.checkLocal c1939M c1939S 2) c1939tlr.values = true := by
  decide +kernel
theorem c1939tl_closed : every (GhostNGram.checkLocal c1939M c1939S 2) c1939tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249649) c1939tll c1939tlr (by decide +kernel) c1939tll_closed c1939tlr_closed
theorem c1939trl_closed : every (GhostNGram.checkLocal c1939M c1939S 2) c1939trl.values = true := by
  decide +kernel
theorem c1939trr_closed : every (GhostNGram.checkLocal c1939M c1939S 2) c1939trr.values = true := by
  decide +kernel
theorem c1939tr_closed : every (GhostNGram.checkLocal c1939M c1939S 2) c1939tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258050) c1939trl c1939trr (by decide +kernel) c1939trl_closed c1939trr_closed
theorem c1939t_closed : every (GhostNGram.checkLocal c1939M c1939S 2) c1939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c1939tl c1939tr (by decide +kernel) c1939tl_closed c1939tr_closed
noncomputable def c1939 : VerifiedNonhalting4 := ⟨c1939M,
  GhostNGram.check_neverHalts c1939M c1939S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1939t_closed)⟩
noncomputable def c1940M : Machine 4 := unpackMachine4 499789597
noncomputable def c1940tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff433103c40fc00c0cf03fc03fc
noncomputable def c1940tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3fe3ffb0fe3f0b03e30f8cfe
noncomputable def c1940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1940tl c1940tr
noncomputable def c1940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1940t⟩
theorem c1940tl_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940tl.values = true := by
  decide +kernel
theorem c1940tr_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940tr.values = true := by
  decide +kernel
theorem c1940t_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1940tl c1940tr (by decide +kernel) c1940tl_closed c1940tr_closed
noncomputable def c1940 : VerifiedNonhalting4 := ⟨c1940M,
  GhostNGram.check_neverHalts c1940M c1940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1940t_closed)⟩
noncomputable def c1941M : Machine 4 := unpackMachine4 499813597
noncomputable def c1941tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f10ff033103c4ff000c0cf00fc00fc
noncomputable def c1941tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c333fb3fe3ff8c3e3308fc2c0fb0fe
noncomputable def c1941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1941tl c1941tr
noncomputable def c1941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1941t⟩
theorem c1941tl_closed : every (GhostNGram.checkLocal c1941M c1941S 1) c1941tl.values = true := by
  decide +kernel
theorem c1941tr_closed : every (GhostNGram.checkLocal c1941M c1941S 1) c1941tr.values = true := by
  decide +kernel
theorem c1941t_closed : every (GhostNGram.checkLocal c1941M c1941S 1) c1941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1941tl c1941tr (by decide +kernel) c1941tl_closed c1941tr_closed
noncomputable def c1941 : VerifiedNonhalting4 := ⟨c1941M,
  GhostNGram.check_neverHalts c1941M c1941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1941t_closed)⟩
noncomputable def c1942M : Machine 4 := unpackMachine4 499821597
noncomputable def c1942tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0cc40f10fc40fc00c0cf03fc03fc
noncomputable def c1942tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3fe3ffb0fe3f0b03e30f8cfe
noncomputable def c1942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1942tl c1942tr
noncomputable def c1942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1942t⟩
theorem c1942tl_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942tl.values = true := by
  decide +kernel
theorem c1942tr_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942tr.values = true := by
  decide +kernel
theorem c1942t_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1942tl c1942tr (by decide +kernel) c1942tl_closed c1942tr_closed
noncomputable def c1942 : VerifiedNonhalting4 := ⟨c1942M,
  GhostNGram.check_neverHalts c1942M c1942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1942t_closed)⟩
noncomputable def c1943M : Machine 4 := unpackMachine4 499829597
noncomputable def c1943tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd330833103c43f13fc00fc00c0cf00fc03fc
noncomputable def c1943tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c3fecff8ffe03fb0fe3f0b03e30f8cfe
noncomputable def c1943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1943tl c1943tr
noncomputable def c1943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1943t⟩
theorem c1943tl_closed : every (GhostNGram.checkLocal c1943M c1943S 1) c1943tl.values = true := by
  decide +kernel
theorem c1943tr_closed : every (GhostNGram.checkLocal c1943M c1943S 1) c1943tr.values = true := by
  decide +kernel
theorem c1943t_closed : every (GhostNGram.checkLocal c1943M c1943S 1) c1943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1943tl c1943tr (by decide +kernel) c1943tl_closed c1943tr_closed
noncomputable def c1943 : VerifiedNonhalting4 := ⟨c1943M,
  GhostNGram.check_neverHalts c1943M c1943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1943t_closed)⟩
noncomputable def c1944M : Machine 4 := unpackMachine4 499837597
noncomputable def c1944t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff83c330f8fc2c0fb0fe0ff433103c4ff000c0cf003f0cc2
noncomputable def c1944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1944t⟩
theorem c1944t_closed : every (GhostNGram.checkLocal c1944M c1944S 1) c1944t.values = true := by
  decide +kernel
noncomputable def c1944 : VerifiedNonhalting4 := ⟨c1944M,
  GhostNGram.check_neverHalts c1944M c1944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1944t_closed)⟩
noncomputable def c1945M : Machine 4 := unpackMachine4 4339845597
noncomputable def c1945tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff000fc0cff00ff0000c0c0f030fc0cff0
noncomputable def c1945tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00f833c20ff080ff103cc400f10cfc43ff1
noncomputable def c1945tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c1945tll c1945tlr
noncomputable def c1945tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f3cc3cf03f3c0fc33fff803c33033f0ffe3cff80ffec0ffb00fe3c3f803fe0cff83ffe
noncomputable def c1945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c1945tl c1945tr
noncomputable def c1945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1945t⟩
theorem c1945tll_closed : every (GhostNGram.checkLocal c1945M c1945S 2) c1945tll.values = true := by
  decide +kernel
theorem c1945tlr_closed : every (GhostNGram.checkLocal c1945M c1945S 2) c1945tlr.values = true := by
  decide +kernel
theorem c1945tl_closed : every (GhostNGram.checkLocal c1945M c1945S 2) c1945tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c1945tll c1945tlr (by decide +kernel) c1945tll_closed c1945tlr_closed
theorem c1945tr_closed : every (GhostNGram.checkLocal c1945M c1945S 2) c1945tr.values = true := by
  decide +kernel
theorem c1945t_closed : every (GhostNGram.checkLocal c1945M c1945S 2) c1945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c1945tl c1945tr (by decide +kernel) c1945tl_closed c1945tr_closed
noncomputable def c1945 : VerifiedNonhalting4 := ⟨c1945M,
  GhostNGram.check_neverHalts c1945M c1945S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1945t_closed)⟩
noncomputable def c1946M : Machine 4 := unpackMachine4 14579845597
noncomputable def c1946t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ff0cf08303e00f0c0f31000c3303c003f000f1
noncomputable def c1946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1946t⟩
theorem c1946t_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946t.values = true := by
  decide +kernel
noncomputable def c1946 : VerifiedNonhalting4 := ⟨c1946M,
  GhostNGram.check_neverHalts c1946M c1946S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1946t_closed)⟩
noncomputable def c1947M : Machine 4 := unpackMachine4 22259845597
noncomputable def c1947tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff133080f133c43f10ff0ffc00c00fc33f0331
noncomputable def c1947tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcffc3c3c0ff0fff3f8ffe30fbc3e33fbffe
noncomputable def c1947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1947tl c1947tr
noncomputable def c1947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1947t⟩
theorem c1947tl_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947tl.values = true := by
  decide +kernel
theorem c1947tr_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947tr.values = true := by
  decide +kernel
theorem c1947t_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1947tl c1947tr (by decide +kernel) c1947tl_closed c1947tr_closed
noncomputable def c1947 : VerifiedNonhalting4 := ⟨c1947M,
  GhostNGram.check_neverHalts c1947M c1947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1947t_closed)⟩
noncomputable def c1948M : Machine 4 := unpackMachine4 8180965597
noncomputable def c1948tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc7cfcfff3f3c00c3c3c0cf00fc
noncomputable def c1948tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3c3333cf3e33c8ff230f80c3
noncomputable def c1948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1948tl c1948tr
noncomputable def c1948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1948t⟩
theorem c1948tl_closed : every (GhostNGram.checkLocal c1948M c1948S 1) c1948tl.values = true := by
  decide +kernel
theorem c1948tr_closed : every (GhostNGram.checkLocal c1948M c1948S 1) c1948tr.values = true := by
  decide +kernel
theorem c1948t_closed : every (GhostNGram.checkLocal c1948M c1948S 1) c1948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1948tl c1948tr (by decide +kernel) c1948tl_closed c1948tr_closed
noncomputable def c1948 : VerifiedNonhalting4 := ⟨c1948M,
  GhostNGram.check_neverHalts c1948M c1948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1948t_closed)⟩
noncomputable def c1949M : Machine 4 := unpackMachine4 10740965597
noncomputable def c1949tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c43fcfff0331fcf00fc00c00f0f0f3cfc
noncomputable def c1949tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cffe0f0cccf0cf8f3e33c8ff230f8cfe
noncomputable def c1949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1949tl c1949tr
noncomputable def c1949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1949t⟩
theorem c1949tl_closed : every (GhostNGram.checkLocal c1949M c1949S 1) c1949tl.values = true := by
  decide +kernel
theorem c1949tr_closed : every (GhostNGram.checkLocal c1949M c1949S 1) c1949tr.values = true := by
  decide +kernel
theorem c1949t_closed : every (GhostNGram.checkLocal c1949M c1949S 1) c1949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1949tl c1949tr (by decide +kernel) c1949tl_closed c1949tr_closed
noncomputable def c1949 : VerifiedNonhalting4 := ⟨c1949M,
  GhostNGram.check_neverHalts c1949M c1949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1949t_closed)⟩
noncomputable def c1950M : Machine 4 := unpackMachine4 14580965597
noncomputable def c1950t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcc3e33c8ff20f0fffc0cc40fc00c3c3cf3f00f1
noncomputable def c1950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1950t⟩
theorem c1950t_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950t.values = true := by
  decide +kernel
noncomputable def c1950 : VerifiedNonhalting4 := ⟨c1950M,
  GhostNGram.check_neverHalts c1950M c1950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1950t_closed)⟩
noncomputable def c1951M : Machine 4 := unpackMachine4 17140965597
noncomputable def c1951tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf133c8ffcfff033133f3cfc00c3c3c03f03fc
noncomputable def c1951tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3c333fc3fff3f8ffe30fbc3e33fbffe
noncomputable def c1951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1951tl c1951tr
noncomputable def c1951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1951t⟩
theorem c1951tl_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951tl.values = true := by
  decide +kernel
theorem c1951tr_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951tr.values = true := by
  decide +kernel
theorem c1951t_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1951tl c1951tr (by decide +kernel) c1951tl_closed c1951tr_closed
noncomputable def c1951 : VerifiedNonhalting4 := ⟨c1951M,
  GhostNGram.check_neverHalts c1951M c1951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1951t_closed)⟩
noncomputable def c1952M : Machine 4 := unpackMachine4 20980965597
noncomputable def c1952t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff30f8cf23fc83c30cc43fcfff00fc00c3c3cf3f00f1
noncomputable def c1952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1952t⟩
theorem c1952t_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952t.values = true := by
  decide +kernel
noncomputable def c1952 : VerifiedNonhalting4 := ⟨c1952M,
  GhostNGram.check_neverHalts c1952M c1952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1952t_closed)⟩
noncomputable def c1953M : Machine 4 := unpackMachine4 23540965597
noncomputable def c1953tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff3ffc0cc40fc00c03f0f0f3cfc
noncomputable def c1953tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3ff83c333fccfe33c8ff230f83fe
noncomputable def c1953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1953tl c1953tr
noncomputable def c1953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1953t⟩
theorem c1953tl_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953tl.values = true := by
  decide +kernel
theorem c1953tr_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953tr.values = true := by
  decide +kernel
theorem c1953t_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1953tl c1953tr (by decide +kernel) c1953tl_closed c1953tr_closed
noncomputable def c1953 : VerifiedNonhalting4 := ⟨c1953M,
  GhostNGram.check_neverHalts c1953M c1953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1953t_closed)⟩
noncomputable def c1954M : Machine 4 := unpackMachine4 24820965597
noncomputable def c1954t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff0f0cff230f8cff03c7ffc0cc40fc00c3c3cf3f0cf2
noncomputable def c1954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1954t⟩
theorem c1954t_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954t.values = true := by
  decide +kernel
noncomputable def c1954 : VerifiedNonhalting4 := ⟨c1954M,
  GhostNGram.check_neverHalts c1954M c1954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1954t_closed)⟩
noncomputable def c1955M : Machine 4 := unpackMachine4 501141597
noncomputable def c1955tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc7031f0c43310ff33fc00c00fcc3f0031
noncomputable def c1955tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3700df03430d0fc73f1fcc40f1c3c400d
noncomputable def c1955tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1955tll c1955tlr
noncomputable def c1955trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cbfcd30cbc32f3343cdfc340cdc3373cd
noncomputable def c1955trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30f0f3c33f0ccfe3fcbff230f8ffe
noncomputable def c1955tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1955trl c1955trr
noncomputable def c1955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1955tl c1955tr
noncomputable def c1955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1955t⟩
theorem c1955tll_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955tll.values = true := by
  decide +kernel
theorem c1955tlr_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955tlr.values = true := by
  decide +kernel
theorem c1955tl_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1955tll c1955tlr (by decide +kernel) c1955tll_closed c1955tlr_closed
theorem c1955trl_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955trl.values = true := by
  decide +kernel
theorem c1955trr_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955trr.values = true := by
  decide +kernel
theorem c1955tr_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1955trl c1955trr (by decide +kernel) c1955trl_closed c1955trr_closed
theorem c1955t_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1955tl c1955tr (by decide +kernel) c1955tl_closed c1955tr_closed
noncomputable def c1955 : VerifiedNonhalting4 := ⟨c1955M,
  GhostNGram.check_neverHalts c1955M c1955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1955t_closed)⟩
noncomputable def c1956M : Machine 4 := unpackMachine4 501149597
noncomputable def c1956tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f03ff03ffc0f3f0000c0f0f00cfc00ff0
noncomputable def c1956tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff34f3cd03f34f0cd03cc400f103fc433cd
noncomputable def c1956tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4092) c1956tll c1956tlr
noncomputable def c1956tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f0c3ffe00f0ccffe0cff80ffef3ff8c3fef03f803fe0c0f833f20ffcbc03e303fbc3fe
noncomputable def c1956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c1956tl c1956tr
noncomputable def c1956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1956t⟩
theorem c1956tll_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956tll.values = true := by
  decide +kernel
theorem c1956tlr_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956tlr.values = true := by
  decide +kernel
theorem c1956tl_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4092) c1956tll c1956tlr (by decide +kernel) c1956tll_closed c1956tlr_closed
theorem c1956tr_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956tr.values = true := by
  decide +kernel
theorem c1956t_closed : every (GhostNGram.checkLocal c1956M c1956S 2) c1956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c1956tl c1956tr (by decide +kernel) c1956tl_closed c1956tr_closed
noncomputable def c1956 : VerifiedNonhalting4 := ⟨c1956M,
  GhostNGram.check_neverHalts c1956M c1956S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1956t_closed)⟩
noncomputable def c1957M : Machine 4 := unpackMachine4 501181597
noncomputable def c1957tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2d968150001685a0540002de82810000cb40a0400042d0281a94e0000a06b3a800028100000000600000000b794394e0000a040000003281
noncomputable def c1957tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2d678b42d54b59c2d0b559d670b42d54002e2d0b55016a0c5a136b3a831684d0176002d8f405ada1684daceb685a134002c2d0b55
noncomputable def c1957tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2970640976941) c1957tll c1957tlr
noncomputable def c1957trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa7280003829d4a0000e0ab3ae2d09d9acea0062764002816cb6d016b0b42766b3ac2d09d92d660062d567598018b55016a05b276405ae2d09d9
noncomputable def c1957trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5bd00cb598316ac29d660c5ab0a7598000ae2000b685ab08b59da16ac2000a05bf688b59800bab2000ab65ab0a759da16ac2
noncomputable def c1957tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090062) c1957trl c1957trr
noncomputable def c1957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2704188181333) c1957tl c1957tr
noncomputable def c1957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xc0316b42cb65b16842d002de05b00058000), (unpackWindows 10 3 5 0x2b3a80b59d665acea539ca79d4a53940028000), c1957t⟩
theorem c1957tll_closed : every (GhostNGram.checkLocal c1957M c1957S 2) c1957tll.values = true := by
  decide +kernel
theorem c1957tlr_closed : every (GhostNGram.checkLocal c1957M c1957S 2) c1957tlr.values = true := by
  decide +kernel
theorem c1957tl_closed : every (GhostNGram.checkLocal c1957M c1957S 2) c1957tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2970640976941) c1957tll c1957tlr (by decide +kernel) c1957tll_closed c1957tlr_closed
theorem c1957trl_closed : every (GhostNGram.checkLocal c1957M c1957S 2) c1957trl.values = true := by
  decide +kernel
theorem c1957trr_closed : every (GhostNGram.checkLocal c1957M c1957S 2) c1957trr.values = true := by
  decide +kernel
theorem c1957tr_closed : every (GhostNGram.checkLocal c1957M c1957S 2) c1957tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090062) c1957trl c1957trr (by decide +kernel) c1957trl_closed c1957trr_closed
theorem c1957t_closed : every (GhostNGram.checkLocal c1957M c1957S 2) c1957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2704188181333) c1957tl c1957tr (by decide +kernel) c1957tl_closed c1957tr_closed
noncomputable def c1957 : VerifiedNonhalting4 := ⟨c1957M,
  GhostNGram.check_neverHalts c1957M c1957S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1957t_closed)⟩
noncomputable def c1958M : Machine 4 := unpackMachine4 501189597
noncomputable def c1958t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e0f0cff2ff34cf230fbc0dfc3433100c00fc03c7ccd
noncomputable def c1958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1958t⟩
theorem c1958t_closed : every (GhostNGram.checkLocal c1958M c1958S 1) c1958t.values = true := by
  decide +kernel
noncomputable def c1958 : VerifiedNonhalting4 := ⟨c1958M,
  GhostNGram.check_neverHalts c1958M c1958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1958t_closed)⟩
noncomputable def c1959M : Machine 4 := unpackMachine4 501221597
noncomputable def c1959t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3e0f0ccf2fff7c323fc80f1f0f7c3100c00fc0cc7cfd
noncomputable def c1959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1959t⟩
theorem c1959t_closed : every (GhostNGram.checkLocal c1959M c1959S 1) c1959t.values = true := by
  decide +kernel
noncomputable def c1959 : VerifiedNonhalting4 := ⟨c1959M,
  GhostNGram.check_neverHalts c1959M c1959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1959t_closed)⟩
noncomputable def c1960M : Machine 4 := unpackMachine4 501261597
noncomputable def c1960tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd0fc7c3d33f433100c00fc0ff00f1
noncomputable def c1960tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccfe3ff8ff23ff7ffd33c8c3e
noncomputable def c1960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1960tl c1960tr
noncomputable def c1960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1960t⟩
theorem c1960tl_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960tl.values = true := by
  decide +kernel
theorem c1960tr_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960tr.values = true := by
  decide +kernel
theorem c1960t_closed : every (GhostNGram.checkLocal c1960M c1960S 1) c1960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1960tl c1960tr (by decide +kernel) c1960tl_closed c1960tr_closed
noncomputable def c1960 : VerifiedNonhalting4 := ⟨c1960M,
  GhostNGram.check_neverHalts c1960M c1960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1960t_closed)⟩
noncomputable def c1961M : Machine 4 := unpackMachine4 501269597
noncomputable def c1961t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83c330f8cf23fc8cfef3f40f1f0f43fc00c00fc0cc7ffd
noncomputable def c1961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1961t⟩
theorem c1961t_closed : every (GhostNGram.checkLocal c1961M c1961S 1) c1961t.values = true := by
  decide +kernel
noncomputable def c1961 : VerifiedNonhalting4 := ⟨c1961M,
  GhostNGram.check_neverHalts c1961M c1961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1961t_closed)⟩
noncomputable def c1962M : Machine 4 := unpackMachine4 1781285597
noncomputable def c1962t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cffff83c3f0f8ff230fbcfe03c4ffc0cc4cfc00c00fc0ff0cf2
noncomputable def c1962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1962t⟩
theorem c1962t_closed : every (GhostNGram.checkLocal c1962M c1962S 1) c1962t.values = true := by
  decide +kernel
noncomputable def c1962 : VerifiedNonhalting4 := ⟨c1962M,
  GhostNGram.check_neverHalts c1962M c1962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1962t_closed)⟩
noncomputable def c1963M : Machine 4 := unpackMachine4 4341285597
noncomputable def c1963tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c833103c43f133f03fc00c03f003f0ffc
noncomputable def c1963tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cffefff83c333fbcfe30fbc3e03f83fe
noncomputable def c1963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1963tl c1963tr
noncomputable def c1963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1963t⟩
theorem c1963tl_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963tl.values = true := by
  decide +kernel
theorem c1963tr_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963tr.values = true := by
  decide +kernel
theorem c1963t_closed : every (GhostNGram.checkLocal c1963M c1963S 1) c1963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1963tl c1963tr (by decide +kernel) c1963tl_closed c1963tr_closed
noncomputable def c1963 : VerifiedNonhalting4 := ⟨c1963M,
  GhostNGram.check_neverHalts c1963M c1963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1963t_closed)⟩
noncomputable def c1964M : Machine 4 := unpackMachine4 5621285597
noncomputable def c1964tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f032003c430323c0c80031000c000fc0cff00f31
noncomputable def c1964tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c00cf00f3c03c30c0f8f0fe0000c000f
noncomputable def c1964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c1964tl c1964tr
noncomputable def c1964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1964t⟩
theorem c1964tl_closed : every (GhostNGram.checkLocal c1964M c1964S 2) c1964tl.values = true := by
  decide +kernel
theorem c1964tr_closed : every (GhostNGram.checkLocal c1964M c1964S 2) c1964tr.values = true := by
  decide +kernel
theorem c1964t_closed : every (GhostNGram.checkLocal c1964M c1964S 2) c1964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c1964tl c1964tr (by decide +kernel) c1964tl_closed c1964tr_closed
noncomputable def c1964 : VerifiedNonhalting4 := ⟨c1964M,
  GhostNGram.check_neverHalts c1964M c1964S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1964t_closed)⟩
noncomputable def c1965M : Machine 4 := unpackMachine4 8181285597
noncomputable def c1965tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c833103c4cfc00c033003f0ffc
noncomputable def c1965tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fffe0f0ff3e30fbc3e3cfbcfe
noncomputable def c1965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1965tl c1965tr
noncomputable def c1965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1965t⟩
theorem c1965tl_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965tl.values = true := by
  decide +kernel
theorem c1965tr_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965tr.values = true := by
  decide +kernel
theorem c1965t_closed : every (GhostNGram.checkLocal c1965M c1965S 1) c1965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1965tl c1965tr (by decide +kernel) c1965tl_closed c1965tr_closed
noncomputable def c1965 : VerifiedNonhalting4 := ⟨c1965M,
  GhostNGram.check_neverHalts c1965M c1965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1965t_closed)⟩
noncomputable def c1966M : Machine 4 := unpackMachine4 9461285597
noncomputable def c1966t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c3cff3f8c3ef0fbffe33c833103c4cfc00c00fc3ff0ff2
noncomputable def c1966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1966t⟩
theorem c1966t_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966t.values = true := by
  decide +kernel
noncomputable def c1966 : VerifiedNonhalting4 := ⟨c1966M,
  GhostNGram.check_neverHalts c1966M c1966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1966t_closed)⟩
noncomputable def c1967M : Machine 4 := unpackMachine4 10741285597
noncomputable def c1967t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cffff83c3f0f8ff230fbcfe0cc833103c4cfc00c00fc3ff0cf2
noncomputable def c1967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1967t⟩
theorem c1967t_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967t.values = true := by
  decide +kernel
noncomputable def c1967 : VerifiedNonhalting4 := ⟨c1967M,
  GhostNGram.check_neverHalts c1967M c1967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1967t_closed)⟩
noncomputable def c1968M : Machine 4 := unpackMachine4 12021285597
noncomputable def c1968tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc7ffc00c7cfc00c00fc33f0ffc
noncomputable def c1968tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcbcf23fcbf3230cbc323cc8cf2
noncomputable def c1968tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1968tll c1968tlr
noncomputable def c1968trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0030c0fcfef0f8f3efcfbffe
noncomputable def c1968trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cf0f303fc0f0c3ff0f
noncomputable def c1968tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c1968trl c1968trr
noncomputable def c1968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1968tl c1968tr
noncomputable def c1968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1968t⟩
theorem c1968tll_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968tll.values = true := by
  decide +kernel
theorem c1968tlr_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968tlr.values = true := by
  decide +kernel
theorem c1968tl_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1968tll c1968tlr (by decide +kernel) c1968tll_closed c1968tlr_closed
theorem c1968trl_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968trl.values = true := by
  decide +kernel
theorem c1968trr_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968trr.values = true := by
  decide +kernel
theorem c1968tr_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c1968trl c1968trr (by decide +kernel) c1968trl_closed c1968trr_closed
theorem c1968t_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1968tl c1968tr (by decide +kernel) c1968tl_closed c1968tr_closed
noncomputable def c1968 : VerifiedNonhalting4 := ⟨c1968M,
  GhostNGram.check_neverHalts c1968M c1968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1968t_closed)⟩
noncomputable def c1969M : Machine 4 := unpackMachine4 14581285597
noncomputable def c1969t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c3fff3f8c3ef0fbffe33c833103c4cfc00c00fc3ff0ff2
noncomputable def c1969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1969t⟩
theorem c1969t_closed : every (GhostNGram.checkLocal c1969M c1969S 1) c1969t.values = true := by
  decide +kernel
noncomputable def c1969 : VerifiedNonhalting4 := ⟨c1969M,
  GhostNGram.check_neverHalts c1969M c1969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1969t_closed)⟩
noncomputable def c1970M : Machine 4 := unpackMachine4 17141285597
noncomputable def c1970tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c833103c43fc00c00fc33f0ffc
noncomputable def c1970tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffffe0f0fcfe30fbc3e33f8ffe
noncomputable def c1970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1970tl c1970tr
noncomputable def c1970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1970t⟩
theorem c1970tl_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970tl.values = true := by
  decide +kernel
theorem c1970tr_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970tr.values = true := by
  decide +kernel
theorem c1970t_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1970tl c1970tr (by decide +kernel) c1970tl_closed c1970tr_closed
noncomputable def c1970 : VerifiedNonhalting4 := ⟨c1970M,
  GhostNGram.check_neverHalts c1970M c1970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1970t_closed)⟩
noncomputable def c1971M : Machine 4 := unpackMachine4 20981285597
noncomputable def c1971tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13ff033103c4cfc00c03f003f03fc
noncomputable def c1971tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3ffbffe0f0ccfe3fc8c3ef0fbcfe
noncomputable def c1971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1971tl c1971tr
noncomputable def c1971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1971t⟩
theorem c1971tl_closed : every (GhostNGram.checkLocal c1971M c1971S 1) c1971tl.values = true := by
  decide +kernel
theorem c1971tr_closed : every (GhostNGram.checkLocal c1971M c1971S 1) c1971tr.values = true := by
  decide +kernel
theorem c1971t_closed : every (GhostNGram.checkLocal c1971M c1971S 1) c1971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1971tl c1971tr (by decide +kernel) c1971tl_closed c1971tr_closed
noncomputable def c1971 : VerifiedNonhalting4 := ⟨c1971M,
  GhostNGram.check_neverHalts c1971M c1971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1971t_closed)⟩
noncomputable def c1972M : Machine 4 := unpackMachine4 22261285597
noncomputable def c1972tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf20cc40f10fc43fc00c00fc33f0ffc
noncomputable def c1972tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffffe0f0fcfe30fbc3e33f8ffe
noncomputable def c1972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1972tl c1972tr
noncomputable def c1972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1972t⟩
theorem c1972tl_closed : every (GhostNGram.checkLocal c1972M c1972S 1) c1972tl.values = true := by
  decide +kernel
theorem c1972tr_closed : every (GhostNGram.checkLocal c1972M c1972S 1) c1972tr.values = true := by
  decide +kernel
theorem c1972t_closed : every (GhostNGram.checkLocal c1972M c1972S 1) c1972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1972tl c1972tr (by decide +kernel) c1972tl_closed c1972tr_closed
noncomputable def c1972 : VerifiedNonhalting4 := ⟨c1972M,
  GhostNGram.check_neverHalts c1972M c1972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1972t_closed)⟩
noncomputable def c1973M : Machine 4 := unpackMachine4 23541285597
noncomputable def c1973tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f20cc40f133c83fc00c00fc33f0ffc
noncomputable def c1973tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffffe0f0fcfe30fbc3e33f8ffe
noncomputable def c1973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1973tl c1973tr
noncomputable def c1973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1973t⟩
theorem c1973tl_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973tl.values = true := by
  decide +kernel
theorem c1973tr_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973tr.values = true := by
  decide +kernel
theorem c1973t_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1973tl c1973tr (by decide +kernel) c1973tl_closed c1973tr_closed
noncomputable def c1973 : VerifiedNonhalting4 := ⟨c1973M,
  GhostNGram.check_neverHalts c1973M c1973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1973t_closed)⟩
noncomputable def c1974M : Machine 4 := unpackMachine4 24821285597
noncomputable def c1974t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c3fff3f8c3ef0fbffe33c833103c4cfc00c00fc3ff0ff2
noncomputable def c1974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1974t⟩
theorem c1974t_closed : every (GhostNGram.checkLocal c1974M c1974S 1) c1974t.values = true := by
  decide +kernel
noncomputable def c1974 : VerifiedNonhalting4 := ⟨c1974M,
  GhostNGram.check_neverHalts c1974M c1974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1974t_closed)⟩
noncomputable def c1975M : Machine 4 := unpackMachine4 8181445597
noncomputable def c1975tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c833103c4f3c00c033030f00fc
noncomputable def c1975tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c0cff33fc0f30f8f3e0f0ff0f
noncomputable def c1975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1975tl c1975tr
noncomputable def c1975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1975t⟩
theorem c1975tl_closed : every (GhostNGram.checkLocal c1975M c1975S 1) c1975tl.values = true := by
  decide +kernel
theorem c1975tr_closed : every (GhostNGram.checkLocal c1975M c1975S 1) c1975tr.values = true := by
  decide +kernel
theorem c1975t_closed : every (GhostNGram.checkLocal c1975M c1975S 1) c1975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1975tl c1975tr (by decide +kernel) c1975tl_closed c1975tr_closed
noncomputable def c1975 : VerifiedNonhalting4 := ⟨c1975M,
  GhostNGram.check_neverHalts c1975M c1975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1975t_closed)⟩
noncomputable def c1976M : Machine 4 := unpackMachine4 10741445597
noncomputable def c1976t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f3cf83c3fc3ccf23fc833100c00fc03c4c3e
noncomputable def c1976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1976t⟩
theorem c1976t_closed : every (GhostNGram.checkLocal c1976M c1976S 1) c1976t.values = true := by
  decide +kernel
noncomputable def c1976 : VerifiedNonhalting4 := ⟨c1976M,
  GhostNGram.check_neverHalts c1976M c1976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1976t_closed)⟩
noncomputable def c1977M : Machine 4 := unpackMachine4 14581445597
noncomputable def c1977t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0ff0cfc8303e00f0c0f31000c3f03c003f000f1
noncomputable def c1977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1977t⟩
theorem c1977t_closed : every (GhostNGram.checkLocal c1977M c1977S 2) c1977t.values = true := by
  decide +kernel
noncomputable def c1977 : VerifiedNonhalting4 := ⟨c1977M,
  GhostNGram.check_neverHalts c1977M c1977S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1977t_closed)⟩
noncomputable def c1978M : Machine 4 := unpackMachine4 17141445597
noncomputable def c1978tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0fe0c0fbf03e0cfc80f31003c43ff20fff0f3fc03ff0f0fc000c000fc0cff0fffc
noncomputable def c1978tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfffcffff3cffcf0ff0cffc0fff00f0cfffeffffbf3fe0cff8f3fe0fff80fc3
noncomputable def c1978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258302) c1978tl c1978tr
noncomputable def c1978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1978t⟩
theorem c1978tl_closed : every (GhostNGram.checkLocal c1978M c1978S 2) c1978tl.values = true := by
  decide +kernel
theorem c1978tr_closed : every (GhostNGram.checkLocal c1978M c1978S 2) c1978tr.values = true := by
  decide +kernel
theorem c1978t_closed : every (GhostNGram.checkLocal c1978M c1978S 2) c1978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258302) c1978tl c1978tr (by decide +kernel) c1978tl_closed c1978tr_closed
noncomputable def c1978 : VerifiedNonhalting4 := ⟨c1978M,
  GhostNGram.check_neverHalts c1978M c1978S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1978t_closed)⟩
noncomputable def c1979M : Machine 4 := unpackMachine4 20981445597
noncomputable def c1979tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13ff033103c4cfc00c03f003f03fc
noncomputable def c1979tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0ffcff0ffcffe3fc8c3e33f83c3
noncomputable def c1979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1979tl c1979tr
noncomputable def c1979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1979t⟩
theorem c1979tl_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979tl.values = true := by
  decide +kernel
theorem c1979tr_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979tr.values = true := by
  decide +kernel
theorem c1979t_closed : every (GhostNGram.checkLocal c1979M c1979S 1) c1979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1979tl c1979tr (by decide +kernel) c1979tl_closed c1979tr_closed
noncomputable def c1979 : VerifiedNonhalting4 := ⟨c1979M,
  GhostNGram.check_neverHalts c1979M c1979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1979t_closed)⟩
noncomputable def c1980M : Machine 4 := unpackMachine4 23541445597
noncomputable def c1980t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff0f0ccfe3ffbc3f3fc80f133c83fc00c00fc0cc4c3e
noncomputable def c1980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1980t⟩
theorem c1980t_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980t.values = true := by
  decide +kernel
noncomputable def c1980 : VerifiedNonhalting4 := ⟨c1980M,
  GhostNGram.check_neverHalts c1980M c1980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1980t_closed)⟩
noncomputable def c1981M : Machine 4 := unpackMachine4 24821445597
noncomputable def c1981t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff30f8cf23fc833100c00fc03c43c3
noncomputable def c1981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1981t⟩
theorem c1981t_closed : every (GhostNGram.checkLocal c1981M c1981S 1) c1981t.values = true := by
  decide +kernel
noncomputable def c1981 : VerifiedNonhalting4 := ⟨c1981M,
  GhostNGram.check_neverHalts c1981M c1981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1981t_closed)⟩
noncomputable def c1982M : Machine 4 := unpackMachine4 502021597
noncomputable def c1982t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cff230fbc323ff7ffd33cbcfdf0f4cfd0cc403003f3c3103c43fd
noncomputable def c1982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1982t⟩
theorem c1982t_closed : every (GhostNGram.checkLocal c1982M c1982S 1) c1982t.values = true := by
  decide +kernel
noncomputable def c1982 : VerifiedNonhalting4 := ⟨c1982M,
  GhostNGram.check_neverHalts c1982M c1982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1982t_closed)⟩
noncomputable def c1983M : Machine 4 := unpackMachine4 563525597
noncomputable def c1983t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3e33f8ffe03c43f100c00fc0ff0302
noncomputable def c1983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1983t⟩
theorem c1983t_closed : every (GhostNGram.checkLocal c1983M c1983S 1) c1983t.values = true := by
  decide +kernel
noncomputable def c1983 : VerifiedNonhalting4 := ⟨c1983M,
  GhostNGram.check_neverHalts c1983M c1983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1983t_closed)⟩
noncomputable def c1984M : Machine 4 := unpackMachine4 564981597
noncomputable def c1984tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc33400cdc0334000d003c700f1300340031003f300fcccfc000303c0c033f03cfc30031
noncomputable def c1984tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3c300f0f03c30fccb0f3233cc8303e0c0c8cfcd0ff340fcdc0f34c3cdc3f340f32
noncomputable def c1984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1984tl c1984tr
noncomputable def c1984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c1984t⟩
theorem c1984tl_closed : every (GhostNGram.checkLocal c1984M c1984S 2) c1984tl.values = true := by
  decide +kernel
theorem c1984tr_closed : every (GhostNGram.checkLocal c1984M c1984S 2) c1984tr.values = true := by
  decide +kernel
theorem c1984t_closed : every (GhostNGram.checkLocal c1984M c1984S 2) c1984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1984tl c1984tr (by decide +kernel) c1984tl_closed c1984tr_closed
noncomputable def c1984 : VerifiedNonhalting4 := ⟨c1984M,
  GhostNGram.check_neverHalts c1984M c1984S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1984t_closed)⟩
noncomputable def c1985M : Machine 4 := unpackMachine4 565061597
noncomputable def c1985tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7c3103c4ff000c3c3033c00fc
noncomputable def c1985tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c33230fbffdf3f43fd3ff7c32
noncomputable def c1985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1985tl c1985tr
noncomputable def c1985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1985t⟩
theorem c1985tl_closed : every (GhostNGram.checkLocal c1985M c1985S 1) c1985tl.values = true := by
  decide +kernel
theorem c1985tr_closed : every (GhostNGram.checkLocal c1985M c1985S 1) c1985tr.values = true := by
  decide +kernel
theorem c1985t_closed : every (GhostNGram.checkLocal c1985M c1985S 1) c1985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1985tl c1985tr (by decide +kernel) c1985tl_closed c1985tr_closed
noncomputable def c1985 : VerifiedNonhalting4 := ⟨c1985M,
  GhostNGram.check_neverHalts c1985M c1985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1985t_closed)⟩
noncomputable def c1986M : Machine 4 := unpackMachine4 1845125597
noncomputable def c1986t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cffff83c3f0f833230fbcfe33c4ffc03c4cfc00c00fc0ff0ff1
noncomputable def c1986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1986t⟩
theorem c1986t_closed : every (GhostNGram.checkLocal c1986M c1986S 1) c1986t.values = true := by
  decide +kernel
noncomputable def c1986 : VerifiedNonhalting4 := ⟨c1986M,
  GhostNGram.check_neverHalts c1986M c1986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1986t_closed)⟩
noncomputable def c1987M : Machine 4 := unpackMachine4 4405125597
noncomputable def c1987tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc40f133c43f133f03fc00c03f003f0ffc
noncomputable def c1987tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cffefff83c333fbcfe30fbc3e03f83fe
noncomputable def c1987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1987tl c1987tr
noncomputable def c1987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1987t⟩
theorem c1987tl_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987tl.values = true := by
  decide +kernel
theorem c1987tr_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987tr.values = true := by
  decide +kernel
theorem c1987t_closed : every (GhostNGram.checkLocal c1987M c1987S 1) c1987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1987tl c1987tr (by decide +kernel) c1987tl_closed c1987tr_closed
noncomputable def c1987 : VerifiedNonhalting4 := ⟨c1987M,
  GhostNGram.check_neverHalts c1987M c1987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1987t_closed)⟩
noncomputable def c1988M : Machine 4 := unpackMachine4 5685125597
noncomputable def c1988tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf032003c433f1000c83031000c000fc0cff3f031
noncomputable def c1988tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf0003c00cf00f3c000303cc8303e3c3f803c3
noncomputable def c1988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1988tl c1988tr
noncomputable def c1988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1988t⟩
theorem c1988tl_closed : every (GhostNGram.checkLocal c1988M c1988S 2) c1988tl.values = true := by
  decide +kernel
theorem c1988tr_closed : every (GhostNGram.checkLocal c1988M c1988S 2) c1988tr.values = true := by
  decide +kernel
theorem c1988t_closed : every (GhostNGram.checkLocal c1988M c1988S 2) c1988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1988tl c1988tr (by decide +kernel) c1988tl_closed c1988tr_closed
noncomputable def c1988 : VerifiedNonhalting4 := ⟨c1988M,
  GhostNGram.check_neverHalts c1988M c1988S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1988t_closed)⟩
noncomputable def c1989M : Machine 4 := unpackMachine4 8245125597
noncomputable def c1989tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc40f133c4cfc00c033003f0ffc
noncomputable def c1989tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fffe0f0ff3e30fbc3e3cfbcfe
noncomputable def c1989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1989tl c1989tr
noncomputable def c1989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1989t⟩
theorem c1989tl_closed : every (GhostNGram.checkLocal c1989M c1989S 1) c1989tl.values = true := by
  decide +kernel
theorem c1989tr_closed : every (GhostNGram.checkLocal c1989M c1989S 1) c1989tr.values = true := by
  decide +kernel
theorem c1989t_closed : every (GhostNGram.checkLocal c1989M c1989S 1) c1989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1989tl c1989tr (by decide +kernel) c1989tl_closed c1989tr_closed
noncomputable def c1989 : VerifiedNonhalting4 := ⟨c1989M,
  GhostNGram.check_neverHalts c1989M c1989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1989t_closed)⟩
noncomputable def c1990M : Machine 4 := unpackMachine4 10805125597
noncomputable def c1990t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c3cff3f8c3ef0fbffe3fc40f133c4cfc00c00fc3ff0332
noncomputable def c1990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1990t⟩
theorem c1990t_closed : every (GhostNGram.checkLocal c1990M c1990S 1) c1990t.values = true := by
  decide +kernel
noncomputable def c1990 : VerifiedNonhalting4 := ⟨c1990M,
  GhostNGram.check_neverHalts c1990M c1990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1990t_closed)⟩
noncomputable def c1991M : Machine 4 := unpackMachine4 14645125597
noncomputable def c1991t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c3fff3f8c3ef0fbffe3fc40f133c4cfc00c00fc3ff0332
noncomputable def c1991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1991t⟩
theorem c1991t_closed : every (GhostNGram.checkLocal c1991M c1991S 1) c1991t.values = true := by
  decide +kernel
noncomputable def c1991 : VerifiedNonhalting4 := ⟨c1991M,
  GhostNGram.check_neverHalts c1991M c1991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1991t_closed)⟩
noncomputable def c1992M : Machine 4 := unpackMachine4 17205125597
noncomputable def c1992tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc40f133c43fc00c00fc33f0ffc
noncomputable def c1992tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffffe0f0fcfe30fbc3e33f8ffe
noncomputable def c1992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1992tl c1992tr
noncomputable def c1992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1992t⟩
theorem c1992tl_closed : every (GhostNGram.checkLocal c1992M c1992S 1) c1992tl.values = true := by
  decide +kernel
theorem c1992tr_closed : every (GhostNGram.checkLocal c1992M c1992S 1) c1992tr.values = true := by
  decide +kernel
theorem c1992t_closed : every (GhostNGram.checkLocal c1992M c1992S 1) c1992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1992tl c1992tr (by decide +kernel) c1992tl_closed c1992tr_closed
noncomputable def c1992 : VerifiedNonhalting4 := ⟨c1992M,
  GhostNGram.check_neverHalts c1992M c1992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1992t_closed)⟩
noncomputable def c1993M : Machine 4 := unpackMachine4 18485125597
noncomputable def c1993tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33230f80f133c4ff1f3f0ffc00c00fc33f3ffc
noncomputable def c1993tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0f0fc3ff3fbffef00ccff
noncomputable def c1993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1993tl c1993tr
noncomputable def c1993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1993t⟩
theorem c1993tl_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993tl.values = true := by
  decide +kernel
theorem c1993tr_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993tr.values = true := by
  decide +kernel
theorem c1993t_closed : every (GhostNGram.checkLocal c1993M c1993S 1) c1993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1993tl c1993tr (by decide +kernel) c1993tl_closed c1993tr_closed
noncomputable def c1993 : VerifiedNonhalting4 := ⟨c1993M,
  GhostNGram.check_neverHalts c1993M c1993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1993t_closed)⟩
noncomputable def c1994M : Machine 4 := unpackMachine4 21045125597
noncomputable def c1994tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13ff00f133c4cfc00c03f003f03fc
noncomputable def c1994tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3ffbffe0f0ccfe0cc8c3ef0fbcfe
noncomputable def c1994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1994tl c1994tr
noncomputable def c1994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1994t⟩
theorem c1994tl_closed : every (GhostNGram.checkLocal c1994M c1994S 1) c1994tl.values = true := by
  decide +kernel
theorem c1994tr_closed : every (GhostNGram.checkLocal c1994M c1994S 1) c1994tr.values = true := by
  decide +kernel
theorem c1994t_closed : every (GhostNGram.checkLocal c1994M c1994S 1) c1994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1994tl c1994tr (by decide +kernel) c1994tl_closed c1994tr_closed
noncomputable def c1994 : VerifiedNonhalting4 := ⟨c1994M,
  GhostNGram.check_neverHalts c1994M c1994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1994t_closed)⟩
noncomputable def c1995M : Machine 4 := unpackMachine4 22325125597
noncomputable def c1995tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff103c4cf10fc43fc00c00fc33f0ffc
noncomputable def c1995tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffffe0f0fcfe30fbc3e33f8ffe
noncomputable def c1995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1995tl c1995tr
noncomputable def c1995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1995t⟩
theorem c1995tl_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995tl.values = true := by
  decide +kernel
theorem c1995tr_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995tr.values = true := by
  decide +kernel
theorem c1995t_closed : every (GhostNGram.checkLocal c1995M c1995S 1) c1995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1995tl c1995tr (by decide +kernel) c1995tl_closed c1995tr_closed
noncomputable def c1995 : VerifiedNonhalting4 := ⟨c1995M,
  GhostNGram.check_neverHalts c1995M c1995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1995t_closed)⟩
noncomputable def c1996M : Machine 4 := unpackMachine4 24885125597
noncomputable def c1996t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c3fff3f8c3ef0fbffe3fc40f133c4cfc00c00fc3ff0332
noncomputable def c1996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1996t⟩
theorem c1996t_closed : every (GhostNGram.checkLocal c1996M c1996S 1) c1996t.values = true := by
  decide +kernel
noncomputable def c1996 : VerifiedNonhalting4 := ⟨c1996M,
  GhostNGram.check_neverHalts c1996M c1996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1996t_closed)⟩
noncomputable def c1997M : Machine 4 := unpackMachine4 1845285597
noncomputable def c1997t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cffff83c3f0f8ff230fbcfe0cc8ffc03c4cfc00c00fc0ff0cf2
noncomputable def c1997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1997t⟩
theorem c1997t_closed : every (GhostNGram.checkLocal c1997M c1997S 1) c1997t.values = true := by
  decide +kernel
noncomputable def c1997 : VerifiedNonhalting4 := ⟨c1997M,
  GhostNGram.check_neverHalts c1997M c1997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1997t_closed)⟩
noncomputable def c1998M : Machine 4 := unpackMachine4 4405285597
noncomputable def c1998tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c80f10fc433233f03fc00c03f003f0ffc
noncomputable def c1998tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cffefff83c333fbcfe30fbc3e03f83fe
noncomputable def c1998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1998tl c1998tr
noncomputable def c1998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1998t⟩
theorem c1998tl_closed : every (GhostNGram.checkLocal c1998M c1998S 1) c1998tl.values = true := by
  decide +kernel
theorem c1998tr_closed : every (GhostNGram.checkLocal c1998M c1998S 1) c1998tr.values = true := by
  decide +kernel
theorem c1998t_closed : every (GhostNGram.checkLocal c1998M c1998S 1) c1998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1998tl c1998tr (by decide +kernel) c1998tl_closed c1998tr_closed
noncomputable def c1998 : VerifiedNonhalting4 := ⟨c1998M,
  GhostNGram.check_neverHalts c1998M c1998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1998t_closed)⟩
noncomputable def c1999M : Machine 4 := unpackMachine4 5685285597
noncomputable def c1999tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf320c0c8f032fc0c800f1000c000fc0cff00032
noncomputable def c1999tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c00cf00f3c03c30c0f8f0fe0000c000f
noncomputable def c1999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c1999tl c1999tr
noncomputable def c1999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1999t⟩
theorem c1999tl_closed : every (GhostNGram.checkLocal c1999M c1999S 2) c1999tl.values = true := by
  decide +kernel
theorem c1999tr_closed : every (GhostNGram.checkLocal c1999M c1999S 2) c1999tr.values = true := by
  decide +kernel
theorem c1999t_closed : every (GhostNGram.checkLocal c1999M c1999S 2) c1999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c1999tl c1999tr (by decide +kernel) c1999tl_closed c1999tr_closed
noncomputable def c1999 : VerifiedNonhalting4 := ⟨c1999M,
  GhostNGram.check_neverHalts c1999M c1999S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1999t_closed)⟩
noncomputable def c2000M : Machine 4 := unpackMachine4 8245285597
noncomputable def c2000tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c80f10cc8cfc00c033003f0ffc
noncomputable def c2000tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fffe0f0ff3e30fbc3e3cfbcfe
noncomputable def c2000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2000tl c2000tr
noncomputable def c2000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2000t⟩
theorem c2000tl_closed : every (GhostNGram.checkLocal c2000M c2000S 1) c2000tl.values = true := by
  decide +kernel
theorem c2000tr_closed : every (GhostNGram.checkLocal c2000M c2000S 1) c2000tr.values = true := by
  decide +kernel
theorem c2000t_closed : every (GhostNGram.checkLocal c2000M c2000S 1) c2000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2000tl c2000tr (by decide +kernel) c2000tl_closed c2000tr_closed
noncomputable def c2000 : VerifiedNonhalting4 := ⟨c2000M,
  GhostNGram.check_neverHalts c2000M c2000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2000t_closed)⟩
noncomputable def c2001M : Machine 4 := unpackMachine4 9525285597
noncomputable def c2001t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cffff83c3f0f8ff230fbcfe0cc833103c4cfc00c00fc3ff0cf2
noncomputable def c2001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2001t⟩
theorem c2001t_closed : every (GhostNGram.checkLocal c2001M c2001S 1) c2001t.values = true := by
  decide +kernel
noncomputable def c2001 : VerifiedNonhalting4 := ⟨c2001M,
  GhostNGram.check_neverHalts c2001M c2001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2001t_closed)⟩
noncomputable def c2002M : Machine 4 := unpackMachine4 10805285597
noncomputable def c2002t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c3cff3f8c3ef0fbffe33c80f10cc8cfc00c00fc3ff0ff2
noncomputable def c2002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2002t⟩
theorem c2002t_closed : every (GhostNGram.checkLocal c2002M c2002S 1) c2002t.values = true := by
  decide +kernel
noncomputable def c2002 : VerifiedNonhalting4 := ⟨c2002M,
  GhostNGram.check_neverHalts c2002M c2002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2002t_closed)⟩
noncomputable def c2003M : Machine 4 := unpackMachine4 12085285597
noncomputable def c2003tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcbffc03c7cfc00c00fc33f0ffc
noncomputable def c2003tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcbcf23fcbf32f0c83323cc8cf2
noncomputable def c2003tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2003tll c2003tlr
noncomputable def c2003trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0030c0fcfef0f8f3efcfbffe
noncomputable def c2003trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cf0f303fc0f0c3ff0f
noncomputable def c2003tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c2003trl c2003trr
noncomputable def c2003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2003tl c2003tr
noncomputable def c2003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2003t⟩
theorem c2003tll_closed : every (GhostNGram.checkLocal c2003M c2003S 1) c2003tll.values = true := by
  decide +kernel
theorem c2003tlr_closed : every (GhostNGram.checkLocal c2003M c2003S 1) c2003tlr.values = true := by
  decide +kernel
theorem c2003tl_closed : every (GhostNGram.checkLocal c2003M c2003S 1) c2003tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2003tll c2003tlr (by decide +kernel) c2003tll_closed c2003tlr_closed
theorem c2003trl_closed : every (GhostNGram.checkLocal c2003M c2003S 1) c2003trl.values = true := by
  decide +kernel
theorem c2003trr_closed : every (GhostNGram.checkLocal c2003M c2003S 1) c2003trr.values = true := by
  decide +kernel
theorem c2003tr_closed : every (GhostNGram.checkLocal c2003M c2003S 1) c2003tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c2003trl c2003trr (by decide +kernel) c2003trl_closed c2003trr_closed
theorem c2003t_closed : every (GhostNGram.checkLocal c2003M c2003S 1) c2003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2003tl c2003tr (by decide +kernel) c2003tl_closed c2003tr_closed
noncomputable def c2003 : VerifiedNonhalting4 := ⟨c2003M,
  GhostNGram.check_neverHalts c2003M c2003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2003t_closed)⟩
noncomputable def c2004M : Machine 4 := unpackMachine4 14645285597
noncomputable def c2004t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c3fff3f8c3ef0fbffe33c80f10cc8cfc00c00fc3ff0ff2
noncomputable def c2004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2004t⟩
theorem c2004t_closed : every (GhostNGram.checkLocal c2004M c2004S 1) c2004t.values = true := by
  decide +kernel
noncomputable def c2004 : VerifiedNonhalting4 := ⟨c2004M,
  GhostNGram.check_neverHalts c2004M c2004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2004t_closed)⟩
noncomputable def c2005M : Machine 4 := unpackMachine4 17205285597
noncomputable def c2005tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c80f10cc83fc00c00fc33f0ffc
noncomputable def c2005tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffffe0f0fcfe30fbc3e33f8ffe
noncomputable def c2005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2005tl c2005tr
noncomputable def c2005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2005t⟩
theorem c2005tl_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005tl.values = true := by
  decide +kernel
theorem c2005tr_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005tr.values = true := by
  decide +kernel
theorem c2005t_closed : every (GhostNGram.checkLocal c2005M c2005S 1) c2005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2005tl c2005tr (by decide +kernel) c2005tl_closed c2005tr_closed
noncomputable def c2005 : VerifiedNonhalting4 := ⟨c2005M,
  GhostNGram.check_neverHalts c2005M c2005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2005t_closed)⟩
noncomputable def c2006M : Machine 4 := unpackMachine4 18485285597
noncomputable def c2006tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff230f80f10cc8cf2f3f0ffc00c00fc33f3ffc
noncomputable def c2006tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0f0fc3ff3fbffef00ccff
noncomputable def c2006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2006tl c2006tr
noncomputable def c2006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2006t⟩
theorem c2006tl_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006tl.values = true := by
  decide +kernel
theorem c2006tr_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006tr.values = true := by
  decide +kernel
theorem c2006t_closed : every (GhostNGram.checkLocal c2006M c2006S 1) c2006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2006tl c2006tr (by decide +kernel) c2006tl_closed c2006tr_closed
noncomputable def c2006 : VerifiedNonhalting4 := ⟨c2006M,
  GhostNGram.check_neverHalts c2006M c2006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2006t_closed)⟩
noncomputable def c2007M : Machine 4 := unpackMachine4 21045285597
noncomputable def c2007tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3323ff00f10fc4cfc00c03f003f03fc
noncomputable def c2007tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3ffbffe0f0ccfe3fc8c3ef0fbcfe
noncomputable def c2007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2007tl c2007tr
noncomputable def c2007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2007t⟩
theorem c2007tl_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007tl.values = true := by
  decide +kernel
theorem c2007tr_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007tr.values = true := by
  decide +kernel
theorem c2007t_closed : every (GhostNGram.checkLocal c2007M c2007S 1) c2007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2007tl c2007tr (by decide +kernel) c2007tl_closed c2007tr_closed
noncomputable def c2007 : VerifiedNonhalting4 := ⟨c2007M,
  GhostNGram.check_neverHalts c2007M c2007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2007t_closed)⟩
noncomputable def c2008M : Machine 4 := unpackMachine4 22325285597
noncomputable def c2008tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf203c43f10cc83fc00c00fc33f0ffc
noncomputable def c2008tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffffe0f0fcfe30fbc3e33f8ffe
noncomputable def c2008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2008tl c2008tr
noncomputable def c2008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2008t⟩
theorem c2008tl_closed : every (GhostNGram.checkLocal c2008M c2008S 1) c2008tl.values = true := by
  decide +kernel
theorem c2008tr_closed : every (GhostNGram.checkLocal c2008M c2008S 1) c2008tr.values = true := by
  decide +kernel
theorem c2008t_closed : every (GhostNGram.checkLocal c2008M c2008S 1) c2008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2008tl c2008tr (by decide +kernel) c2008tl_closed c2008tr_closed
noncomputable def c2008 : VerifiedNonhalting4 := ⟨c2008M,
  GhostNGram.check_neverHalts c2008M c2008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2008t_closed)⟩
noncomputable def c2009M : Machine 4 := unpackMachine4 23605285597
noncomputable def c2009tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203c433233c83fc00c00fc33f0ffc
noncomputable def c2009tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffffe0f0fcfe30fbc3e33f8ffe
noncomputable def c2009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2009tl c2009tr
noncomputable def c2009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2009t⟩
theorem c2009tl_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009tl.values = true := by
  decide +kernel
theorem c2009tr_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009tr.values = true := by
  decide +kernel
theorem c2009t_closed : every (GhostNGram.checkLocal c2009M c2009S 1) c2009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2009tl c2009tr (by decide +kernel) c2009tl_closed c2009tr_closed
noncomputable def c2009 : VerifiedNonhalting4 := ⟨c2009M,
  GhostNGram.check_neverHalts c2009M c2009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2009t_closed)⟩
noncomputable def c2010M : Machine 4 := unpackMachine4 24885285597
noncomputable def c2010t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c3fff3f8c3ef0fbffe33c80f10cc8cfc00c00fc3ff0ff2
noncomputable def c2010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2010t⟩
theorem c2010t_closed : every (GhostNGram.checkLocal c2010M c2010S 1) c2010t.values = true := by
  decide +kernel
noncomputable def c2010 : VerifiedNonhalting4 := ⟨c2010M,
  GhostNGram.check_neverHalts c2010M c2010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2010t_closed)⟩
noncomputable def c2011M : Machine 4 := unpackMachine4 3315229597
noncomputable def c2011tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f10ff0ffc03c40fc00c00f00fc0cfc
noncomputable def c2011tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0ff8ffe0fcc0fe0f3403e30f8cfe
noncomputable def c2011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2011tl c2011tr
noncomputable def c2011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2011t⟩
theorem c2011tl_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011tl.values = true := by
  decide +kernel
theorem c2011tr_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011tr.values = true := by
  decide +kernel
theorem c2011t_closed : every (GhostNGram.checkLocal c2011M c2011S 1) c2011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2011tl c2011tr (by decide +kernel) c2011tl_closed c2011tr_closed
noncomputable def c2011 : VerifiedNonhalting4 := ⟨c2011M,
  GhostNGram.check_neverHalts c2011M c2011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2011t_closed)⟩
noncomputable def c2012M : Machine 4 := unpackMachine4 3315309597
noncomputable def c2012t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc3e0fcc0f100c00fc33f00fd
noncomputable def c2012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2012t⟩
theorem c2012t_closed : every (GhostNGram.checkLocal c2012M c2012S 1) c2012t.values = true := by
  decide +kernel
noncomputable def c2012 : VerifiedNonhalting4 := ⟨c2012M,
  GhostNGram.check_neverHalts c2012M c2012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2012t_closed)⟩
noncomputable def c2013M : Machine 4 := unpackMachine4 9717285597
noncomputable def c2013t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3cff3f8c3ef0fbffe33c833103c4cfc00c00fc3ff0ff2
noncomputable def c2013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2013t⟩
theorem c2013t_closed : every (GhostNGram.checkLocal c2013M c2013S 1) c2013t.values = true := by
  decide +kernel
noncomputable def c2013 : VerifiedNonhalting4 := ⟨c2013M,
  GhostNGram.check_neverHalts c2013M c2013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2013t_closed)⟩
noncomputable def c2014M : Machine 4 := unpackMachine4 10995525597
noncomputable def c2014t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30f3ccfe0c08c3e3ff8ffc03c4cfc00c00fc0ff03f1
noncomputable def c2014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2014t⟩
theorem c2014t_closed : every (GhostNGram.checkLocal c2014M c2014S 1) c2014t.values = true := by
  decide +kernel
noncomputable def c2014 : VerifiedNonhalting4 := ⟨c2014M,
  GhostNGram.check_neverHalts c2014M c2014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2014t_closed)⟩
noncomputable def c2015M : Machine 4 := unpackMachine4 10995845597
noncomputable def c2015t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf30f80f30fccffc03c40fc00c0c3c33f0302
noncomputable def c2015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2015t⟩
theorem c2015t_closed : every (GhostNGram.checkLocal c2015M c2015S 1) c2015t.values = true := by
  decide +kernel
noncomputable def c2015 : VerifiedNonhalting4 := ⟨c2015M,
  GhostNGram.check_neverHalts c2015M c2015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2015t_closed)⟩
noncomputable def c2016M : Machine 4 := unpackMachine4 10997125597
noncomputable def c2016t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3cff3f8c3ef0fbffe3fc40f133c4cfc00c00fc3ff0332
noncomputable def c2016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2016t⟩
theorem c2016t_closed : every (GhostNGram.checkLocal c2016M c2016S 1) c2016t.values = true := by
  decide +kernel
noncomputable def c2016 : VerifiedNonhalting4 := ⟨c2016M,
  GhostNGram.check_neverHalts c2016M c2016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2016t_closed)⟩
noncomputable def c2017M : Machine 4 := unpackMachine4 10997285597
noncomputable def c2017t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3cff3f8c3ef0fbffe33c80f10cc8cfc00c00fc3ff0ff2
noncomputable def c2017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2017t⟩
theorem c2017t_closed : every (GhostNGram.checkLocal c2017M c2017S 1) c2017t.values = true := by
  decide +kernel
noncomputable def c2017 : VerifiedNonhalting4 := ⟨c2017M,
  GhostNGram.check_neverHalts c2017M c2017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2017t_closed)⟩
noncomputable def c2018M : Machine 4 := unpackMachine4 10997445597
noncomputable def c2018tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f10ff0ffcfff00fc33f3c3c00c00f0fcf3cfc
noncomputable def c2018tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3c3f33fccccf33f8ffe30f833e3cf8cf3
noncomputable def c2018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2018tl c2018tr
noncomputable def c2018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2018t⟩
theorem c2018tl_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018tl.values = true := by
  decide +kernel
theorem c2018tr_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018tr.values = true := by
  decide +kernel
theorem c2018t_closed : every (GhostNGram.checkLocal c2018M c2018S 1) c2018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2018tl c2018tr (by decide +kernel) c2018tl_closed c2018tr_closed
noncomputable def c2018 : VerifiedNonhalting4 := ⟨c2018M,
  GhostNGram.check_neverHalts c2018M c2018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2018t_closed)⟩
noncomputable def c2019M : Machine 4 := unpackMachine4 16115229597
noncomputable def c2019tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f133343fc3ff00f13fc00fc00c0cf00fc0cfc
noncomputable def c2019tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30ffc3fecff8ffe03fb0fe3f3703e30f8cfe
noncomputable def c2019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2019tl c2019tr
noncomputable def c2019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2019t⟩
theorem c2019tl_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019tl.values = true := by
  decide +kernel
theorem c2019tr_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019tr.values = true := by
  decide +kernel
theorem c2019t_closed : every (GhostNGram.checkLocal c2019M c2019S 1) c2019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2019tl c2019tr (by decide +kernel) c2019tl_closed c2019tr_closed
noncomputable def c2019 : VerifiedNonhalting4 := ⟨c2019M,
  GhostNGram.check_neverHalts c2019M c2019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2019t_closed)⟩
noncomputable def c2020M : Machine 4 := unpackMachine4 16115277597
noncomputable def c2020t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f0ffcc3ef0f83f303c4cf100c00fc33f0ccd
noncomputable def c2020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2020t⟩
theorem c2020t_closed : every (GhostNGram.checkLocal c2020M c2020S 1) c2020t.values = true := by
  decide +kernel
noncomputable def c2020 : VerifiedNonhalting4 := ⟨c2020M,
  GhostNGram.check_neverHalts c2020M c2020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2020t_closed)⟩
noncomputable def c2021M : Machine 4 := unpackMachine4 16115309597
noncomputable def c2021t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fbc3e0fcc0f100c00fc33f0cfd
noncomputable def c2021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2021t⟩
theorem c2021t_closed : every (GhostNGram.checkLocal c2021M c2021S 1) c2021t.values = true := by
  decide +kernel
noncomputable def c2021 : VerifiedNonhalting4 := ⟨c2021M,
  GhostNGram.check_neverHalts c2021M c2021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2021t_closed)⟩
noncomputable def c2022M : Machine 4 := unpackMachine4 18675269597
noncomputable def c2022tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcffc3c3cfcf00f000c3c30fcc3cf0
noncomputable def c2022tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd0fc4ccdf337ffcf3f03fc3ff00f1
noncomputable def c2022tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c2022tll c2022tlr
noncomputable def c2022trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33ffbc33fccff3e30f833e3cf8cfe
noncomputable def c2022trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccffffcfc3ffcffcff
noncomputable def c2022tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c2022trl c2022trr
noncomputable def c2022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2022tl c2022tr
noncomputable def c2022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2022t⟩
theorem c2022tll_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022tll.values = true := by
  decide +kernel
theorem c2022tlr_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022tlr.values = true := by
  decide +kernel
theorem c2022tl_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c2022tll c2022tlr (by decide +kernel) c2022tll_closed c2022tlr_closed
theorem c2022trl_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022trl.values = true := by
  decide +kernel
theorem c2022trr_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022trr.values = true := by
  decide +kernel
theorem c2022tr_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c2022trl c2022trr (by decide +kernel) c2022trl_closed c2022trr_closed
theorem c2022t_closed : every (GhostNGram.checkLocal c2022M c2022S 1) c2022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2022tl c2022tr (by decide +kernel) c2022tl_closed c2022tr_closed
noncomputable def c2022 : VerifiedNonhalting4 := ⟨c2022M,
  GhostNGram.check_neverHalts c2022M c2022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2022t_closed)⟩
noncomputable def c2023M : Machine 4 := unpackMachine4 18675349597
noncomputable def c2023tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdfff00f10fc4cfc0ff03f000c3c3003f0ffc
noncomputable def c2023tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0fffc330fccffe33f83fefffbc3f
noncomputable def c2023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2023tl c2023tr
noncomputable def c2023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2023t⟩
theorem c2023tl_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023tl.values = true := by
  decide +kernel
theorem c2023tr_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023tr.values = true := by
  decide +kernel
theorem c2023t_closed : every (GhostNGram.checkLocal c2023M c2023S 1) c2023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2023tl c2023tr (by decide +kernel) c2023tl_closed c2023tr_closed
noncomputable def c2023 : VerifiedNonhalting4 := ⟨c2023M,
  GhostNGram.check_neverHalts c2023M c2023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2023t_closed)⟩
noncomputable def c2024M : Machine 4 := unpackMachine4 9779213597
noncomputable def c2024tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x215002636400c259a5c00019c6f4c000bf1bd317500263640000092c50740000f240000000c017500003008540000c02d78000f24
noncomputable def c2024tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x1e100966b2d5efc6f9c1e1bf1be72d5c0259ac85ac6fa5c2d5d9c6f9c85a259a5c00331be9705dac6fa5c07859c6f9c
noncomputable def c2024tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 100538935664) c2024tlll c2024tllr
noncomputable def c2024tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x2f70c1d00700940b47931bf3c40000031404001970c1db5e259cf107909673c48546718ef1752fc63bc854bf18ef2d7b1bf3c4
noncomputable def c2024tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x5ed0097a347859a6769b57be99da4786fa6769b57003ad4478400eb51000be94cc6d5c00143d1e100050f6d5d9a6769
noncomputable def c2024tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 26891057) c2024tlrl c2024tlrr
noncomputable def c2024tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 100153451452) c2024tll c2024tlr
noncomputable def c2024trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x1efc64bdb572595336d5ef71ab51e1bdc6ad401d9c64bd86dbf17a36d5d971ab55ed6717a361b59c5e8d5edbf17a34785971ab5
noncomputable def c2024trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x5e7c6fc69979c9671a6867259c69804f1bf1a65eb000243a1ac00090eb57c6f53347871bd4cd005000243804c9671a6
noncomputable def c2024trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 32289215693) c2024trll c2024trlr
noncomputable def c2024trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x5edc6f717c78718ed535ed259717e1b4965c5fb57263b54c78498ed5300024b1c0c0031bc70300700f850ed5f18ed53
noncomputable def c2024trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x7bf3864c01c965c87007c6f721c01d9ce19386d6735ded7b6fcd77b5ed00f5dee1b403d77b5ed6735dee1b6fcd77b
noncomputable def c2024trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 144805977183) c2024trrl c2024trrr
noncomputable def c2024tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 144403329446) c2024trl c2024trr
noncomputable def c2024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 144753974925) c2024tl c2024tr
noncomputable def c2024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 2 6 0xbf1671c6f259009000), (unpackWindows 6 2 6 0x86d5ed1e1b57007000), c2024t⟩
theorem c2024tlll_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024tlll.values = true := by
  decide +kernel
theorem c2024tllr_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024tllr.values = true := by
  decide +kernel
theorem c2024tll_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 100538935664) c2024tlll c2024tllr (by decide +kernel) c2024tlll_closed c2024tllr_closed
theorem c2024tlrl_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024tlrl.values = true := by
  decide +kernel
theorem c2024tlrr_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024tlrr.values = true := by
  decide +kernel
theorem c2024tlr_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 26891057) c2024tlrl c2024tlrr (by decide +kernel) c2024tlrl_closed c2024tlrr_closed
theorem c2024tl_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 100153451452) c2024tll c2024tlr (by decide +kernel) c2024tll_closed c2024tlr_closed
theorem c2024trll_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024trll.values = true := by
  decide +kernel
theorem c2024trlr_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024trlr.values = true := by
  decide +kernel
theorem c2024trl_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 32289215693) c2024trll c2024trlr (by decide +kernel) c2024trll_closed c2024trlr_closed
theorem c2024trrl_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024trrl.values = true := by
  decide +kernel
theorem c2024trrr_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024trrr.values = true := by
  decide +kernel
theorem c2024trr_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 144805977183) c2024trrl c2024trrr (by decide +kernel) c2024trrl_closed c2024trrr_closed
theorem c2024tr_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 144403329446) c2024trl c2024trr (by decide +kernel) c2024trl_closed c2024trr_closed
theorem c2024t_closed : every (GhostNGram.checkLocal c2024M c2024S 1) c2024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 144753974925) c2024tl c2024tr (by decide +kernel) c2024tl_closed c2024tr_closed
noncomputable def c2024 : VerifiedNonhalting4 := ⟨c2024M,
  GhostNGram.check_neverHalts c2024M c2024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2024t_closed)⟩
noncomputable def c2025M : Machine 4 := unpackMachine4 11059213597
noncomputable def c2025tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3c6296a5af007525b89dc01d4dc5e69007880096bc01e296a5af000062e96940000dc5ea70000371718000000000600f15000018000000025a5007500009a4
noncomputable def c2025tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38009535000f8ba54d407880037a901e296edea4f18a5bb7a98c54d4b778000000032813c5404b7782315012dde03c54d4b778000062e3281
noncomputable def c2025tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1036468849116) c2025tll c2025tlr
noncomputable def c2025trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf17812d4ee8c5e04b53b8002b71748e000096e2e78003a5b8bc6000edc5d554002800048e01e2dc5d534078a5b854d3c6296e1534f17800048e
noncomputable def c2025trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3b52dc4701e2d4b711c003b7138ab01e2dc4e2ac003812dc4700018bd4e0c00380138ab8c5ed4b53b8000012d383000174b4e0c003e2f38ab
noncomputable def c2025tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1037156144366) c2025trl c2025trr
noncomputable def c2025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32346473805) c2025tl c2025tr
noncomputable def c2025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x4b70dc5da96812dc5d296a40048000), (unpackWindows 4 3 5 0x3c6203c40038000), c2025t⟩
theorem c2025tll_closed : every (GhostNGram.checkLocal c2025M c2025S 2) c2025tll.values = true := by
  decide +kernel
theorem c2025tlr_closed : every (GhostNGram.checkLocal c2025M c2025S 2) c2025tlr.values = true := by
  decide +kernel
theorem c2025tl_closed : every (GhostNGram.checkLocal c2025M c2025S 2) c2025tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1036468849116) c2025tll c2025tlr (by decide +kernel) c2025tll_closed c2025tlr_closed
theorem c2025trl_closed : every (GhostNGram.checkLocal c2025M c2025S 2) c2025trl.values = true := by
  decide +kernel
theorem c2025trr_closed : every (GhostNGram.checkLocal c2025M c2025S 2) c2025trr.values = true := by
  decide +kernel
theorem c2025tr_closed : every (GhostNGram.checkLocal c2025M c2025S 2) c2025tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1037156144366) c2025trl c2025trr (by decide +kernel) c2025trl_closed c2025trr_closed
theorem c2025t_closed : every (GhostNGram.checkLocal c2025M c2025S 2) c2025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32346473805) c2025tl c2025tr (by decide +kernel) c2025tl_closed c2025tr_closed
noncomputable def c2025 : VerifiedNonhalting4 := ⟨c2025M,
  GhostNGram.check_neverHalts c2025M c2025S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2025t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part179

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part179
noncomputable def c2026M : Machine 4 := unpackMachine4 23859213597
noncomputable def c2026tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1bcfa000269741e76097635cf079d885f8d73c00749d8cf449001d200001124cfd900000449001d27e33d1240000233c92c5000007e33c3000000000092c5079d8000003000000000000c03d6d80000030000001d8cf0c0000007e384d1c
noncomputable def c2026tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x3d6f88e17ef8c9f3e0025dbe307df800976f8ccfdd217e3b6133f7425d8ed840075217e3b613d6f800976f8cdf3e9f8e1adf1bcfa7e386b7ccf3e9f8e1adf33cfa76386b7cdf3e80009a5d1bcfa76386b7cdf3e9d8e1adf001d425d8ed84
noncomputable def c2026tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 911469369780596) c2026tlll c2026tllr
noncomputable def c2026tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x77e3854350001e33c948b40007763854350000233c3140401f77e385fcc000000003140400070002522dcfd6df8e17f3079f376385fcc007ddd8e17f3001e700025dc41f7e2385fbe333f5b00025dc4cfd6dd8e17f3079f37e385fcc
noncomputable def c2026tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x33cfd7e3874addf3f5d8e1d2b5bcfd7e3874ad6f3f5d8e1d2b73cfd000264a5df3f4000992973cfd763874ad0079c0003c58479f385f8f85dcfd6c0003c58401e77e33d8450079c0000611401e77633d8451e7cc9763e175bcfd000264a5
noncomputable def c2026tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 914085004712005) c2026tlrl c2026tlrr
noncomputable def c2026tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 700356931088268) c2026tll c2026tlr
noncomputable def c2026trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x57e33c90e1e7c40000243800057633c90e000140000243a7cf38e17fabd1f7ce385feaf7d6f10000090e1f7cc025deaf7d6f300977abd9f3cc025deaf73f5b85f8f8b5cfd6c9763e2d401f725d8f8b5007de17e3e2d7d6f38e17fabd
noncomputable def c2026trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x77e3b77530001e33d19d2c0007763b775300002384d1c0c00000092c70300000f24b1c0c00070004674b9f3ce17e387d87df325d8e1f6f5bce17e387dbd6f325d8e1f60000217e33c78000785f8e19e9f3cc976387d87df385f8e1f6
noncomputable def c2026trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 634965790) c2026trll c2026trlr
noncomputable def c2026trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x37cfd763b5bd36f3f5d8ed6f4f3cfd763b5bd30001c025d8e7f3cfd00045b93df3f400116e4c01e78e17e3cfdf3f6385f8dbdbcfd8e17e36fcf3f6385f8dbf3cfd0097636f0079df8d7cd8dbcfd0097636fdf3f4025d8dbdbcfd00045b93
noncomputable def c2026trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x7df38e1afdebf5bce386bf7ae7cf38e1afdeb9f3cc0269f7ac01f785fbf3e3f5bcc0269f7ac7df3009a7debcfd6e17efcf8c79f325dbf3e3007dc976fcf8c00078e17e3dfcf3f5f8ed6f4f7cfd7e3b5bd3cfd6c976fcf8c79f385fbf3e3
noncomputable def c2026trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 489271907277779) c2026trrl c2026trrr
noncomputable def c2026tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2093632320355) c2026trl c2026trr
noncomputable def c2026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 981853116331181) c2026tl c2026tr
noncomputable def c2026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 6 0x217e325d8df8e176386385f00975f8cf7633e33c9000240000), (unpackWindows 12 3 6 0xdf3f73cfd6f3f401f71f7ce7cf31e7cfd6f30079f3f5b0001c0000), c2026t⟩
theorem c2026tlll_closed : every (GhostNGram.checkLocal c2026M c2026S 2) c2026tlll.values = true := by
  decide +kernel
theorem c2026tllr_closed : every (GhostNGram.checkLocal c2026M c2026S 2) c2026tllr.values = true := by
  decide +kernel
theorem c2026tll_closed : every (GhostNGram.checkLocal c2026M c2026S 2) c2026tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 911469369780596) c2026tlll c2026tllr (by decide +kernel) c2026tlll_closed c2026tllr_closed
theorem c2026tlrl_closed : every (GhostNGram.checkLocal c2026M c2026S 2) c2026tlrl.values = true := by
  decide +kernel
theorem c2026tlrr_closed : every (GhostNGram.checkLocal c2026M c2026S 2) c2026tlrr.values = true := by
  decide +kernel
theorem c2026tlr_closed : every (GhostNGram.checkLocal c2026M c2026S 2) c2026tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 914085004712005) c2026tlrl c2026tlrr (by decide +kernel) c2026tlrl_closed c2026tlrr_closed
theorem c2026tl_closed : every (GhostNGram.checkLocal c2026M c2026S 2) c2026tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 700356931088268) c2026tll c2026tlr (by decide +kernel) c2026tll_closed c2026tlr_closed
theorem c2026trll_closed : every (GhostNGram.checkLocal c2026M c2026S 2) c2026trll.values = true := by
  decide +kernel
theorem c2026trlr_closed : every (GhostNGram.checkLocal c2026M c2026S 2) c2026trlr.values = true := by
  decide +kernel
theorem c2026trl_closed : every (GhostNGram.checkLocal c2026M c2026S 2) c2026trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 634965790) c2026trll c2026trlr (by decide +kernel) c2026trll_closed c2026trlr_closed
theorem c2026trrl_closed : every (GhostNGram.checkLocal c2026M c2026S 2) c2026trrl.values = true := by
  decide +kernel
theorem c2026trrr_closed : every (GhostNGram.checkLocal c2026M c2026S 2) c2026trrr.values = true := by
  decide +kernel
theorem c2026trr_closed : every (GhostNGram.checkLocal c2026M c2026S 2) c2026trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 489271907277779) c2026trrl c2026trrr (by decide +kernel) c2026trrl_closed c2026trrr_closed
theorem c2026tr_closed : every (GhostNGram.checkLocal c2026M c2026S 2) c2026tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2093632320355) c2026trl c2026trr (by decide +kernel) c2026trl_closed c2026trr_closed
theorem c2026t_closed : every (GhostNGram.checkLocal c2026M c2026S 2) c2026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 981853116331181) c2026tl c2026tr (by decide +kernel) c2026tl_closed c2026tr_closed
noncomputable def c2026 : VerifiedNonhalting4 := ⟨c2026M,
  GhostNGram.check_neverHalts c2026M c2026S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2026t_closed)⟩
noncomputable def c2027M : Machine 4 := unpackMachine4 819541597
noncomputable def c2027t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fccc3ef334c020fcf00d03c70f100c403003f30fcc0c4ccd
noncomputable def c2027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2027t⟩
theorem c2027t_closed : every (GhostNGram.checkLocal c2027M c2027S 1) c2027t.values = true := by
  decide +kernel
noncomputable def c2027 : VerifiedNonhalting4 := ⟨c2027M,
  GhostNGram.check_neverHalts c2027M c2027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2027t_closed)⟩
noncomputable def c2028M : Machine 4 := unpackMachine4 819701597
noncomputable def c2028tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33370f1c03403100c00fcc3f00f1
noncomputable def c2028tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fccc3e000b00230083f3
noncomputable def c2028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2028tl c2028tr
noncomputable def c2028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2028t⟩
theorem c2028tl_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028tl.values = true := by
  decide +kernel
theorem c2028tr_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028tr.values = true := by
  decide +kernel
theorem c2028t_closed : every (GhostNGram.checkLocal c2028M c2028S 1) c2028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2028tl c2028tr (by decide +kernel) c2028tl_closed c2028tr_closed
noncomputable def c2028 : VerifiedNonhalting4 := ⟨c2028M,
  GhostNGram.check_neverHalts c2028M c2028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2028t_closed)⟩
noncomputable def c2029M : Machine 4 := unpackMachine4 819861597
noncomputable def c2029tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03c70f1c03403100c00fcc3f0c31
noncomputable def c2029tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf033300bc0230f83f3
noncomputable def c2029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2029tl c2029tr
noncomputable def c2029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2029t⟩
theorem c2029tl_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029tl.values = true := by
  decide +kernel
theorem c2029tr_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029tr.values = true := by
  decide +kernel
theorem c2029t_closed : every (GhostNGram.checkLocal c2029M c2029S 1) c2029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2029tl c2029tr (by decide +kernel) c2029tl_closed c2029tr_closed
noncomputable def c2029 : VerifiedNonhalting4 := ⟨c2029M,
  GhostNGram.check_neverHalts c2029M c2029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2029t_closed)⟩
noncomputable def c2030M : Machine 4 := unpackMachine4 820181597
noncomputable def c2030tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3037c0d03c70f1c0370fc00c703c00c003c03f3031
noncomputable def c2030tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfcf30fcf3f303cf0f3f334c0230f8cf3
noncomputable def c2030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2030tl c2030tr
noncomputable def c2030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2030t⟩
theorem c2030tl_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030tl.values = true := by
  decide +kernel
theorem c2030tr_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030tr.values = true := by
  decide +kernel
theorem c2030t_closed : every (GhostNGram.checkLocal c2030M c2030S 1) c2030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2030tl c2030tr (by decide +kernel) c2030tl_closed c2030tr_closed
noncomputable def c2030 : VerifiedNonhalting4 := ⟨c2030M,
  GhostNGram.check_neverHalts c2030M c2030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2030t_closed)⟩
noncomputable def c2031M : Machine 4 := unpackMachine4 820341597
noncomputable def c2031t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fccc3ef334c020fcf00dc3c400d00c403003f30fc03c4ccd
noncomputable def c2031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2031t⟩
theorem c2031t_closed : every (GhostNGram.checkLocal c2031M c2031S 1) c2031t.values = true := by
  decide +kernel
noncomputable def c2031 : VerifiedNonhalting4 := ⟨c2031M,
  GhostNGram.check_neverHalts c2031M c2031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2031t_closed)⟩
noncomputable def c2032M : Machine 4 := unpackMachine4 820981597
noncomputable def c2032t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fccc3ef334c320fcf00d03c70f1c3f0030f0c00fc00c4ccd
noncomputable def c2032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2032t⟩
theorem c2032t_closed : every (GhostNGram.checkLocal c2032M c2032S 1) c2032t.values = true := by
  decide +kernel
noncomputable def c2032 : VerifiedNonhalting4 := ⟨c2032M,
  GhostNGram.check_neverHalts c2032M c2032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2032t_closed)⟩
noncomputable def c2033M : Machine 4 := unpackMachine4 821141597
noncomputable def c2033tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0340f1c3c403100c00fcc3f3c31
noncomputable def c2033tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fccc3ef334c32f0c83f3
noncomputable def c2033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2033tl c2033tr
noncomputable def c2033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2033t⟩
theorem c2033tl_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033tl.values = true := by
  decide +kernel
theorem c2033tr_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033tr.values = true := by
  decide +kernel
theorem c2033t_closed : every (GhostNGram.checkLocal c2033M c2033S 1) c2033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2033tl c2033tr (by decide +kernel) c2033tl_closed c2033tr_closed
noncomputable def c2033 : VerifiedNonhalting4 := ⟨c2033M,
  GhostNGram.check_neverHalts c2033M c2033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2033t_closed)⟩
noncomputable def c2034M : Machine 4 := unpackMachine4 821301597
noncomputable def c2034t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fccc3e30cbc320fccccdc3c700d00c403003f30fc03c7ccd
noncomputable def c2034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2034t⟩
theorem c2034t_closed : every (GhostNGram.checkLocal c2034M c2034S 1) c2034t.values = true := by
  decide +kernel
noncomputable def c2034 : VerifiedNonhalting4 := ⟨c2034M,
  GhostNGram.check_neverHalts c2034M c2034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2034t_closed)⟩
noncomputable def c2035M : Machine 4 := unpackMachine4 821461597
noncomputable def c2035tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03c70f1c03403100c00fcc3f3c31
noncomputable def c2035tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfc3330cbc3230f83f3
noncomputable def c2035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2035tl c2035tr
noncomputable def c2035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2035t⟩
theorem c2035tl_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035tl.values = true := by
  decide +kernel
theorem c2035tr_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035tr.values = true := by
  decide +kernel
theorem c2035t_closed : every (GhostNGram.checkLocal c2035M c2035S 1) c2035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2035tl c2035tr (by decide +kernel) c2035tl_closed c2035tr_closed
noncomputable def c2035 : VerifiedNonhalting4 := ⟨c2035M,
  GhostNGram.check_neverHalts c2035M c2035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2035t_closed)⟩
noncomputable def c2036M : Machine 4 := unpackMachine4 821781597
noncomputable def c2036t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff330fbccd30c83f3c0340f1c3c70fc00c00fc00c4ccd
noncomputable def c2036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2036t⟩
theorem c2036t_closed : every (GhostNGram.checkLocal c2036M c2036S 1) c2036t.values = true := by
  decide +kernel
noncomputable def c2036 : VerifiedNonhalting4 := ⟨c2036M,
  GhostNGram.check_neverHalts c2036M c2036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2036t_closed)⟩
noncomputable def c2037M : Machine 4 := unpackMachine4 821941597
noncomputable def c2037tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdc3c400dc03403100c00fcc3f00f1
noncomputable def c2037tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fccc3e3337ccd30c83f3
noncomputable def c2037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2037tl c2037tr
noncomputable def c2037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2037t⟩
theorem c2037tl_closed : every (GhostNGram.checkLocal c2037M c2037S 1) c2037tl.values = true := by
  decide +kernel
theorem c2037tr_closed : every (GhostNGram.checkLocal c2037M c2037S 1) c2037tr.values = true := by
  decide +kernel
theorem c2037t_closed : every (GhostNGram.checkLocal c2037M c2037S 1) c2037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2037tl c2037tr (by decide +kernel) c2037tl_closed c2037tr_closed
noncomputable def c2037 : VerifiedNonhalting4 := ⟨c2037M,
  GhostNGram.check_neverHalts c2037M c2037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2037t_closed)⟩
noncomputable def c2038M : Machine 4 := unpackMachine4 819229597
noncomputable def c2038tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf340f10fc4ccd3fc00fc00c0cf00fc03fc
noncomputable def c2038tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30ffb3fe3ffb0fec0f8c3e03f8cfe
noncomputable def c2038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2038tl c2038tr
noncomputable def c2038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2038t⟩
theorem c2038tl_closed : every (GhostNGram.checkLocal c2038M c2038S 1) c2038tl.values = true := by
  decide +kernel
theorem c2038tr_closed : every (GhostNGram.checkLocal c2038M c2038S 1) c2038tr.values = true := by
  decide +kernel
theorem c2038t_closed : every (GhostNGram.checkLocal c2038M c2038S 1) c2038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2038tl c2038tr (by decide +kernel) c2038tl_closed c2038tr_closed
noncomputable def c2038 : VerifiedNonhalting4 := ⟨c2038M,
  GhostNGram.check_neverHalts c2038M c2038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2038t_closed)⟩
noncomputable def c2039M : Machine 4 := unpackMachine4 2099237597
noncomputable def c2039t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3c03f3f330f83f33fcf0f133370fc00c00fc03c7ccd
noncomputable def c2039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2039t⟩
theorem c2039t_closed : every (GhostNGram.checkLocal c2039M c2039S 1) c2039t.values = true := by
  decide +kernel
noncomputable def c2039 : VerifiedNonhalting4 := ⟨c2039M,
  GhostNGram.check_neverHalts c2039M c2039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2039t_closed)⟩
noncomputable def c2040M : Machine 4 := unpackMachine4 8499237597
noncomputable def c2040t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cc3e0fcc00f03c40cd00c0c3003f0ccd
noncomputable def c2040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2040t⟩
theorem c2040t_closed : every (GhostNGram.checkLocal c2040M c2040S 1) c2040t.values = true := by
  decide +kernel
noncomputable def c2040 : VerifiedNonhalting4 := ⟨c2040M,
  GhostNGram.check_neverHalts c2040M c2040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2040t_closed)⟩
noncomputable def c2041M : Machine 4 := unpackMachine4 14899237597
noncomputable def c2041tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370f103370fc00c0c3003f00f1
noncomputable def c2041tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffff300ff3f3f334c3e0fccff3
noncomputable def c2041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2041tl c2041tr
noncomputable def c2041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2041t⟩
theorem c2041tl_closed : every (GhostNGram.checkLocal c2041M c2041S 1) c2041tl.values = true := by
  decide +kernel
theorem c2041tr_closed : every (GhostNGram.checkLocal c2041M c2041S 1) c2041tr.values = true := by
  decide +kernel
theorem c2041t_closed : every (GhostNGram.checkLocal c2041M c2041S 1) c2041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2041tl c2041tr (by decide +kernel) c2041tl_closed c2041tr_closed
noncomputable def c2041 : VerifiedNonhalting4 := ⟨c2041M,
  GhostNGram.check_neverHalts c2041M c2041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2041t_closed)⟩
noncomputable def c2042M : Machine 4 := unpackMachine4 21299237597
noncomputable def c2042tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf340f10fc4ccd3fc00fc00c0cf00fc03fc
noncomputable def c2042tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc3f330f8cfe3ffb03f
noncomputable def c2042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2042tl c2042tr
noncomputable def c2042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2042t⟩
theorem c2042tl_closed : every (GhostNGram.checkLocal c2042M c2042S 1) c2042tl.values = true := by
  decide +kernel
theorem c2042tr_closed : every (GhostNGram.checkLocal c2042M c2042S 1) c2042tr.values = true := by
  decide +kernel
theorem c2042t_closed : every (GhostNGram.checkLocal c2042M c2042S 1) c2042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2042tl c2042tr (by decide +kernel) c2042tl_closed c2042tr_closed
noncomputable def c2042 : VerifiedNonhalting4 := ⟨c2042M,
  GhostNGram.check_neverHalts c2042M c2042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2042t_closed)⟩
noncomputable def c2043M : Machine 4 := unpackMachine4 22579237597
noncomputable def c2043tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccd3f34cf10fc4ff10ff0ffc00c00fc33f00f1
noncomputable def c2043tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03fc3fc3ff3ffbffef0f8cfef3f83f3
noncomputable def c2043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2043tl c2043tr
noncomputable def c2043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2043t⟩
theorem c2043tl_closed : every (GhostNGram.checkLocal c2043M c2043S 1) c2043tl.values = true := by
  decide +kernel
theorem c2043tr_closed : every (GhostNGram.checkLocal c2043M c2043S 1) c2043tr.values = true := by
  decide +kernel
theorem c2043t_closed : every (GhostNGram.checkLocal c2043M c2043S 1) c2043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2043tl c2043tr (by decide +kernel) c2043tl_closed c2043tr_closed
noncomputable def c2043 : VerifiedNonhalting4 := ⟨c2043M,
  GhostNGram.check_neverHalts c2043M c2043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2043t_closed)⟩
noncomputable def c2044M : Machine 4 := unpackMachine4 819581597
noncomputable def c2044tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30d3037c0d00340f1c3c700df0c703130c70fc00c00fc00c7331
noncomputable def c2044tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff33cf8cc230f83f33c08c02f008ccd3c37f0df337f02
noncomputable def c2044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c2044tl c2044tr
noncomputable def c2044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2044t⟩
theorem c2044tl_closed : every (GhostNGram.checkLocal c2044M c2044S 1) c2044tl.values = true := by
  decide +kernel
theorem c2044tr_closed : every (GhostNGram.checkLocal c2044M c2044S 1) c2044tr.values = true := by
  decide +kernel
theorem c2044t_closed : every (GhostNGram.checkLocal c2044M c2044S 1) c2044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c2044tl c2044tr (by decide +kernel) c2044tl_closed c2044tr_closed
noncomputable def c2044 : VerifiedNonhalting4 := ⟨c2044M,
  GhostNGram.check_neverHalts c2044M c2044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2044t_closed)⟩
noncomputable def c2045M : Machine 4 := unpackMachine4 819901597
noncomputable def c2045tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00340c31003c4c00dcc0c4f031000c000fc0c0c7f031
noncomputable def c2045tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f30c0fbc033303cff00200c3430cd3c0083302
noncomputable def c2045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c2045tl c2045tr
noncomputable def c2045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c2045t⟩
theorem c2045tl_closed : every (GhostNGram.checkLocal c2045M c2045S 2) c2045tl.values = true := by
  decide +kernel
theorem c2045tr_closed : every (GhostNGram.checkLocal c2045M c2045S 2) c2045tr.values = true := by
  decide +kernel
theorem c2045t_closed : every (GhostNGram.checkLocal c2045M c2045S 2) c2045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c2045tl c2045tr (by decide +kernel) c2045tl_closed c2045tr_closed
noncomputable def c2045 : VerifiedNonhalting4 := ⟨c2045M,
  GhostNGram.check_neverHalts c2045M c2045S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2045t_closed)⟩
noncomputable def c2046M : Machine 4 := unpackMachine4 821021597
noncomputable def c2046t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccc3e3cf8c323334fcd3cc80f103f0031f3c0030f0c3f30ffc030d
noncomputable def c2046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2046t⟩
theorem c2046t_closed : every (GhostNGram.checkLocal c2046M c2046S 1) c2046t.values = true := by
  decide +kernel
noncomputable def c2046 : VerifiedNonhalting4 := ⟨c2046M,
  GhostNGram.check_neverHalts c2046M c2046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2046t_closed)⟩
noncomputable def c2047M : Machine 4 := unpackMachine4 821501597
noncomputable def c2047tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc034000d0c034f00dfc0c40c31000c000fc000c400f1
noncomputable def c2047tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33c0cff0333c3cc33320c3343032fc0c8303e
noncomputable def c2047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c2047tl c2047tr
noncomputable def c2047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2047t⟩
theorem c2047tl_closed : every (GhostNGram.checkLocal c2047M c2047S 2) c2047tl.values = true := by
  decide +kernel
theorem c2047tr_closed : every (GhostNGram.checkLocal c2047M c2047S 2) c2047tr.values = true := by
  decide +kernel
theorem c2047t_closed : every (GhostNGram.checkLocal c2047M c2047S 2) c2047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c2047tl c2047tr (by decide +kernel) c2047tl_closed c2047tr_closed
noncomputable def c2047 : VerifiedNonhalting4 := ⟨c2047M,
  GhostNGram.check_neverHalts c2047M c2047S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2047t_closed)⟩
noncomputable def c2048M : Machine 4 := unpackMachine4 3379277597
noncomputable def c2048t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30f30f83f303c403003f0ccd
noncomputable def c2048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2048t⟩
theorem c2048t_closed : every (GhostNGram.checkLocal c2048M c2048S 1) c2048t.values = true := by
  decide +kernel
noncomputable def c2048 : VerifiedNonhalting4 := ⟨c2048M,
  GhostNGram.check_neverHalts c2048M c2048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2048t_closed)⟩
noncomputable def c2049M : Machine 4 := unpackMachine4 14899277597
noncomputable def c2049tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33340f133c4ff103f0cfc00c0cf03fc0ffc
noncomputable def c2049tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0ccc3f30cffcfe3f34c3ef0fbffe
noncomputable def c2049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2049tl c2049tr
noncomputable def c2049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2049t⟩
theorem c2049tl_closed : every (GhostNGram.checkLocal c2049M c2049S 1) c2049tl.values = true := by
  decide +kernel
theorem c2049tr_closed : every (GhostNGram.checkLocal c2049M c2049S 1) c2049tr.values = true := by
  decide +kernel
theorem c2049t_closed : every (GhostNGram.checkLocal c2049M c2049S 1) c2049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2049tl c2049tr (by decide +kernel) c2049tl_closed c2049tr_closed
noncomputable def c2049 : VerifiedNonhalting4 := ⟨c2049M,
  GhostNGram.check_neverHalts c2049M c2049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2049t_closed)⟩
noncomputable def c2050M : Machine 4 := unpackMachine4 16179277597
noncomputable def c2050t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f0ffcc3ef0f83f303c4cf100c00fc33f0ccd
noncomputable def c2050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2050t⟩
theorem c2050t_closed : every (GhostNGram.checkLocal c2050M c2050S 1) c2050t.values = true := by
  decide +kernel
noncomputable def c2050 : VerifiedNonhalting4 := ⟨c2050M,
  GhostNGram.check_neverHalts c2050M c2050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2050t_closed)⟩
noncomputable def c2051M : Machine 4 := unpackMachine4 11059293597
noncomputable def c2051tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc43fcfff00f1fcf00fc00c00f0f0f3cfc
noncomputable def c2051tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf3ff83f3333cf3e3ff4c3e0cf8cfe
noncomputable def c2051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2051tl c2051tr
noncomputable def c2051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2051t⟩
theorem c2051tl_closed : every (GhostNGram.checkLocal c2051M c2051S 1) c2051tl.values = true := by
  decide +kernel
theorem c2051tr_closed : every (GhostNGram.checkLocal c2051M c2051S 1) c2051tr.values = true := by
  decide +kernel
theorem c2051t_closed : every (GhostNGram.checkLocal c2051M c2051S 1) c2051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2051tl c2051tr (by decide +kernel) c2051tl_closed c2051tr_closed
noncomputable def c2051 : VerifiedNonhalting4 := ⟨c2051M,
  GhostNGram.check_neverHalts c2051M c2051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2051t_closed)⟩
noncomputable def c2052M : Machine 4 := unpackMachine4 23859293597
noncomputable def c2052tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f10ff3ffc03c40fc00c03f0f0f3cfc
noncomputable def c2052tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3f333fc3fe3ff4c3e33f8ffe
noncomputable def c2052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2052tl c2052tr
noncomputable def c2052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2052t⟩
theorem c2052tl_closed : every (GhostNGram.checkLocal c2052M c2052S 1) c2052tl.values = true := by
  decide +kernel
theorem c2052tr_closed : every (GhostNGram.checkLocal c2052M c2052S 1) c2052tr.values = true := by
  decide +kernel
theorem c2052t_closed : every (GhostNGram.checkLocal c2052M c2052S 1) c2052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2052tl c2052tr (by decide +kernel) c2052tl_closed c2052tr_closed
noncomputable def c2052 : VerifiedNonhalting4 := ⟨c2052M,
  GhostNGram.check_neverHalts c2052M c2052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2052t_closed)⟩
noncomputable def c2053M : Machine 4 := unpackMachine4 819621597
noncomputable def c2053tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f40f1c3c703100c00fcc3f3c31
noncomputable def c2053tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fccc3ef3f4c02f0083f3
noncomputable def c2053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2053tl c2053tr
noncomputable def c2053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2053t⟩
theorem c2053tl_closed : every (GhostNGram.checkLocal c2053M c2053S 1) c2053tl.values = true := by
  decide +kernel
theorem c2053tr_closed : every (GhostNGram.checkLocal c2053M c2053S 1) c2053tr.values = true := by
  decide +kernel
theorem c2053t_closed : every (GhostNGram.checkLocal c2053M c2053S 1) c2053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2053tl c2053tr (by decide +kernel) c2053tl_closed c2053tr_closed
noncomputable def c2053 : VerifiedNonhalting4 := ⟨c2053M,
  GhostNGram.check_neverHalts c2053M c2053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2053t_closed)⟩
noncomputable def c2054M : Machine 4 := unpackMachine4 819781597
noncomputable def c2054tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f70f1f0f7c3100c00fcc3f00f1
noncomputable def c2054tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fccc3e000b002f0083f3
noncomputable def c2054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2054tl c2054tr
noncomputable def c2054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2054t⟩
theorem c2054tl_closed : every (GhostNGram.checkLocal c2054M c2054S 1) c2054tl.values = true := by
  decide +kernel
theorem c2054tr_closed : every (GhostNGram.checkLocal c2054M c2054S 1) c2054tr.values = true := by
  decide +kernel
theorem c2054t_closed : every (GhostNGram.checkLocal c2054M c2054S 1) c2054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2054tl c2054tr (by decide +kernel) c2054tl_closed c2054tr_closed
noncomputable def c2054 : VerifiedNonhalting4 := ⟨c2054M,
  GhostNGram.check_neverHalts c2054M c2054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2054t_closed)⟩
noncomputable def c2055M : Machine 4 := unpackMachine4 819941597
noncomputable def c2055tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f40f1c3c4c3100c00fcc3f3c31
noncomputable def c2055tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf033f3f7c0230f83f3
noncomputable def c2055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2055tl c2055tr
noncomputable def c2055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2055t⟩
theorem c2055tl_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055tl.values = true := by
  decide +kernel
theorem c2055tr_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055tr.values = true := by
  decide +kernel
theorem c2055t_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2055tl c2055tr (by decide +kernel) c2055tl_closed c2055tr_closed
noncomputable def c2055 : VerifiedNonhalting4 := ⟨c2055M,
  GhostNGram.check_neverHalts c2055M c2055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2055t_closed)⟩
noncomputable def c2056M : Machine 4 := unpackMachine4 820421597
noncomputable def c2056t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccfdf008c3e03c4c3d00c00fcf0c7c3d
noncomputable def c2056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2056t⟩
theorem c2056t_closed : every (GhostNGram.checkLocal c2056M c2056S 1) c2056t.values = true := by
  decide +kernel
noncomputable def c2056 : VerifiedNonhalting4 := ⟨c2056M,
  GhostNGram.check_neverHalts c2056M c2056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2056t_closed)⟩
noncomputable def c2057M : Machine 4 := unpackMachine4 821061597
noncomputable def c2057t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e0fcccfdf3f7c32f0c40f100c3c3003f3c3d
noncomputable def c2057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2057t⟩
theorem c2057t_closed : every (GhostNGram.checkLocal c2057M c2057S 1) c2057t.values = true := by
  decide +kernel
noncomputable def c2057 : VerifiedNonhalting4 := ⟨c2057M,
  GhostNGram.check_neverHalts c2057M c2057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2057t_closed)⟩
noncomputable def c2058M : Machine 4 := unpackMachine4 821221597
noncomputable def c2058t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333f7c3230f80f100c00fcf0c7c3d
noncomputable def c2058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2058t⟩
theorem c2058t_closed : every (GhostNGram.checkLocal c2058M c2058S 1) c2058t.values = true := by
  decide +kernel
noncomputable def c2058 : VerifiedNonhalting4 := ⟨c2058M,
  GhostNGram.check_neverHalts c2058M c2058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2058t_closed)⟩
noncomputable def c2059M : Machine 4 := unpackMachine4 821381597
noncomputable def c2059t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333f7c3230f80f100c00fcf0c7c3d
noncomputable def c2059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2059t⟩
theorem c2059t_closed : every (GhostNGram.checkLocal c2059M c2059S 1) c2059t.values = true := by
  decide +kernel
noncomputable def c2059 : VerifiedNonhalting4 := ⟨c2059M,
  GhostNGram.check_neverHalts c2059M c2059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2059t_closed)⟩
noncomputable def c2060M : Machine 4 := unpackMachine4 821541597
noncomputable def c2060t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc3230fbc3303c7c3d00c00fcf0c4cfd
noncomputable def c2060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2060t⟩
theorem c2060t_closed : every (GhostNGram.checkLocal c2060M c2060S 1) c2060t.values = true := by
  decide +kernel
noncomputable def c2060 : VerifiedNonhalting4 := ⟨c2060M,
  GhostNGram.check_neverHalts c2060M c2060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2060t_closed)⟩
noncomputable def c2061M : Machine 4 := unpackMachine4 822021597
noncomputable def c2061t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfcfdf0c8c3e03c7c3d00c00fcf0c4cfd
noncomputable def c2061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2061t⟩
theorem c2061t_closed : every (GhostNGram.checkLocal c2061M c2061S 1) c2061t.values = true := by
  decide +kernel
noncomputable def c2061 : VerifiedNonhalting4 := ⟨c2061M,
  GhostNGram.check_neverHalts c2061M c2061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2061t_closed)⟩
noncomputable def c2062M : Machine 4 := unpackMachine4 2099309597
noncomputable def c2062t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf30fbc3e0fcc0f100c00fc33f0cfd
noncomputable def c2062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2062t⟩
theorem c2062t_closed : every (GhostNGram.checkLocal c2062M c2062S 1) c2062t.values = true := by
  decide +kernel
noncomputable def c2062 : VerifiedNonhalting4 := ⟨c2062M,
  GhostNGram.check_neverHalts c2062M c2062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2062t_closed)⟩
noncomputable def c2063M : Machine 4 := unpackMachine4 3379309597
noncomputable def c2063t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc3ef0f83f303c40fd00c00fc33f0cfd
noncomputable def c2063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2063t⟩
theorem c2063t_closed : every (GhostNGram.checkLocal c2063M c2063S 1) c2063t.values = true := by
  decide +kernel
noncomputable def c2063 : VerifiedNonhalting4 := ⟨c2063M,
  GhostNGram.check_neverHalts c2063M c2063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2063t_closed)⟩
noncomputable def c2064M : Machine 4 := unpackMachine4 4659309597
noncomputable def c2064tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff40f10fc4cfd33f03fc00c03f003f0ffc
noncomputable def c2064tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3ffbffe0fcfcfef0f80fe33f83fe
noncomputable def c2064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2064tl c2064tr
noncomputable def c2064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2064t⟩
theorem c2064tl_closed : every (GhostNGram.checkLocal c2064M c2064S 1) c2064tl.values = true := by
  decide +kernel
theorem c2064tr_closed : every (GhostNGram.checkLocal c2064M c2064S 1) c2064tr.values = true := by
  decide +kernel
theorem c2064t_closed : every (GhostNGram.checkLocal c2064M c2064S 1) c2064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2064tl c2064tr (by decide +kernel) c2064tl_closed c2064tr_closed
noncomputable def c2064 : VerifiedNonhalting4 := ⟨c2064M,
  GhostNGram.check_neverHalts c2064M c2064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2064t_closed)⟩
noncomputable def c2065M : Machine 4 := unpackMachine4 8499309597
noncomputable def c2065t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fffe0fcff3ef0f8f3ef3f8ffd03c4cfd33f00300cc00fc3ff0c3e
noncomputable def c2065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2065t⟩
theorem c2065t_closed : every (GhostNGram.checkLocal c2065M c2065S 1) c2065t.values = true := by
  decide +kernel
noncomputable def c2065 : VerifiedNonhalting4 := ⟨c2065M,
  GhostNGram.check_neverHalts c2065M c2065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2065t_closed)⟩
noncomputable def c2066M : Machine 4 := unpackMachine4 12339309597
noncomputable def c2066t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c3330fcfcfe30fbc3efff8cfd33c4ff13ff003003f0cfc03c4ffd
noncomputable def c2066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2066t⟩
theorem c2066t_closed : every (GhostNGram.checkLocal c2066M c2066S 1) c2066t.values = true := by
  decide +kernel
noncomputable def c2066 : VerifiedNonhalting4 := ⟨c2066M,
  GhostNGram.check_neverHalts c2066M c2066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2066t_closed)⟩
noncomputable def c2067M : Machine 4 := unpackMachine4 14899309597
noncomputable def c2067t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fbc3e0fcc0f100c00fc33f0cfd
noncomputable def c2067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2067t⟩
theorem c2067t_closed : every (GhostNGram.checkLocal c2067M c2067S 1) c2067t.values = true := by
  decide +kernel
noncomputable def c2067 : VerifiedNonhalting4 := ⟨c2067M,
  GhostNGram.check_neverHalts c2067M c2067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2067t_closed)⟩
noncomputable def c2068M : Machine 4 := unpackMachine4 16179309597
noncomputable def c2068t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fbc3e0fcc0f100c00fc33f0cfd
noncomputable def c2068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2068t⟩
theorem c2068t_closed : every (GhostNGram.checkLocal c2068M c2068S 1) c2068t.values = true := by
  decide +kernel
noncomputable def c2068 : VerifiedNonhalting4 := ⟨c2068M,
  GhostNGram.check_neverHalts c2068M c2068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2068t_closed)⟩
noncomputable def c2069M : Machine 4 := unpackMachine4 17459309597
noncomputable def c2069t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffffe0fcfcfef0f8cfe3ff8ffd03c4cfd0ff003003f0cfc3ff0c3e
noncomputable def c2069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2069t⟩
theorem c2069t_closed : every (GhostNGram.checkLocal c2069M c2069S 1) c2069t.values = true := by
  decide +kernel
noncomputable def c2069 : VerifiedNonhalting4 := ⟨c2069M,
  GhostNGram.check_neverHalts c2069M c2069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2069t_closed)⟩
noncomputable def c2070M : Machine 4 := unpackMachine4 21299309597
noncomputable def c2070tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3ff00f10fc4cfc00c03f003f03fc
noncomputable def c2070tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffffe0fcfcfe30fbc3e33f8ffe
noncomputable def c2070t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2070tl c2070tr
noncomputable def c2070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2070t⟩
theorem c2070tl_closed : every (GhostNGram.checkLocal c2070M c2070S 1) c2070tl.values = true := by
  decide +kernel
theorem c2070tr_closed : every (GhostNGram.checkLocal c2070M c2070S 1) c2070tr.values = true := by
  decide +kernel
theorem c2070t_closed : every (GhostNGram.checkLocal c2070M c2070S 1) c2070t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2070tl c2070tr (by decide +kernel) c2070tl_closed c2070tr_closed
noncomputable def c2070 : VerifiedNonhalting4 := ⟨c2070M,
  GhostNGram.check_neverHalts c2070M c2070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2070t_closed)⟩
noncomputable def c2071M : Machine 4 := unpackMachine4 22579309597
noncomputable def c2071tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f10fc43fc00c00fc33f0ffc
noncomputable def c2071tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffffe0fcfcfe30fbc3e33f8ffe
noncomputable def c2071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2071tl c2071tr
noncomputable def c2071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2071t⟩
theorem c2071tl_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071tl.values = true := by
  decide +kernel
theorem c2071tr_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071tr.values = true := by
  decide +kernel
theorem c2071t_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2071tl c2071tr (by decide +kernel) c2071tl_closed c2071tr_closed
noncomputable def c2071 : VerifiedNonhalting4 := ⟨c2071M,
  GhostNGram.check_neverHalts c2071M c2071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2071t_closed)⟩
noncomputable def c2072M : Machine 4 := unpackMachine4 25139309597
noncomputable def c2072t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30fffcfe30fbc3efff80f133f4cfc00c00fc3ff0ffd
noncomputable def c2072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2072t⟩
theorem c2072t_closed : every (GhostNGram.checkLocal c2072M c2072S 1) c2072t.values = true := by
  decide +kernel
noncomputable def c2072 : VerifiedNonhalting4 := ⟨c2072M,
  GhostNGram.check_neverHalts c2072M c2072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2072t_closed)⟩
noncomputable def c2073M : Machine 4 := unpackMachine4 2099317597
noncomputable def c2073tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40f133c7cf1c3f0cfc00c303003f3cfc
noncomputable def c2073tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03c3cf3f3cff330fbc3e0fcfff3
noncomputable def c2073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2073tl c2073tr
noncomputable def c2073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2073t⟩
theorem c2073tl_closed : every (GhostNGram.checkLocal c2073M c2073S 1) c2073tl.values = true := by
  decide +kernel
theorem c2073tr_closed : every (GhostNGram.checkLocal c2073M c2073S 1) c2073tr.values = true := by
  decide +kernel
theorem c2073t_closed : every (GhostNGram.checkLocal c2073M c2073S 1) c2073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2073tl c2073tr (by decide +kernel) c2073tl_closed c2073tr_closed
noncomputable def c2073 : VerifiedNonhalting4 := ⟨c2073M,
  GhostNGram.check_neverHalts c2073M c2073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2073t_closed)⟩
noncomputable def c2074M : Machine 4 := unpackMachine4 8499317597
noncomputable def c2074t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc3c0cf3cf83f3f03c0f133f4c3c00c033003f0c3e
noncomputable def c2074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2074t⟩
theorem c2074t_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074t.values = true := by
  decide +kernel
noncomputable def c2074 : VerifiedNonhalting4 := ⟨c2074M,
  GhostNGram.check_neverHalts c2074M c2074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2074t_closed)⟩
noncomputable def c2075M : Machine 4 := unpackMachine4 11059317597
noncomputable def c2075t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f30f83f303c403003f0cfd
noncomputable def c2075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2075t⟩
theorem c2075t_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075t.values = true := by
  decide +kernel
noncomputable def c2075 : VerifiedNonhalting4 := ⟨c2075M,
  GhostNGram.check_neverHalts c2075M c2075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2075t_closed)⟩
noncomputable def c2076M : Machine 4 := unpackMachine4 14899317597
noncomputable def c2076t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff3f4c3e0fcc0f100c3c3003f0cfd
noncomputable def c2076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2076t⟩
theorem c2076t_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076t.values = true := by
  decide +kernel
noncomputable def c2076 : VerifiedNonhalting4 := ⟨c2076M,
  GhostNGram.check_neverHalts c2076M c2076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2076t_closed)⟩
noncomputable def c2077M : Machine 4 := unpackMachine4 21299317597
noncomputable def c2077tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3ff00f10fc4cfc00c03f003f03fc
noncomputable def c2077tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff0ffc3f330f8cfe3ffbc3f
noncomputable def c2077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2077tl c2077tr
noncomputable def c2077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2077t⟩
theorem c2077tl_closed : every (GhostNGram.checkLocal c2077M c2077S 1) c2077tl.values = true := by
  decide +kernel
theorem c2077tr_closed : every (GhostNGram.checkLocal c2077M c2077S 1) c2077tr.values = true := by
  decide +kernel
theorem c2077t_closed : every (GhostNGram.checkLocal c2077M c2077S 1) c2077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2077tl c2077tr (by decide +kernel) c2077tl_closed c2077tr_closed
noncomputable def c2077 : VerifiedNonhalting4 := ⟨c2077M,
  GhostNGram.check_neverHalts c2077M c2077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2077t_closed)⟩
noncomputable def c2078M : Machine 4 := unpackMachine4 22579317597
noncomputable def c2078t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f30f83f303c403003f0cfd
noncomputable def c2078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2078t⟩
theorem c2078t_closed : every (GhostNGram.checkLocal c2078M c2078S 1) c2078t.values = true := by
  decide +kernel
noncomputable def c2078 : VerifiedNonhalting4 := ⟨c2078M,
  GhostNGram.check_neverHalts c2078M c2078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2078t_closed)⟩
noncomputable def c2079M : Machine 4 := unpackMachine4 23859317597
noncomputable def c2079t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffc3f333f8ffef0fccfd3ff43fc00c00fc03c4c3e
noncomputable def c2079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2079t⟩
theorem c2079t_closed : every (GhostNGram.checkLocal c2079M c2079S 1) c2079t.values = true := by
  decide +kernel
noncomputable def c2079 : VerifiedNonhalting4 := ⟨c2079M,
  GhostNGram.check_neverHalts c2079M c2079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2079t_closed)⟩
noncomputable def c2080M : Machine 4 := unpackMachine4 25139317597
noncomputable def c2080t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0ffcffd30f80f100c00fc33f43f3
noncomputable def c2080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2080t⟩
theorem c2080t_closed : every (GhostNGram.checkLocal c2080M c2080S 1) c2080t.values = true := by
  decide +kernel
noncomputable def c2080 : VerifiedNonhalting4 := ⟨c2080M,
  GhostNGram.check_neverHalts c2080M c2080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2080t_closed)⟩
noncomputable def c2081M : Machine 4 := unpackMachine4 12339357597
noncomputable def c2081t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c3330fcfcfe30fbc3efff8cfd33c4ff13ff003003f0cfc03c4ffd
noncomputable def c2081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2081t⟩
theorem c2081t_closed : every (GhostNGram.checkLocal c2081M c2081S 1) c2081t.values = true := by
  decide +kernel
noncomputable def c2081 : VerifiedNonhalting4 := ⟨c2081M,
  GhostNGram.check_neverHalts c2081M c2081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2081t_closed)⟩
noncomputable def c2082M : Machine 4 := unpackMachine4 3507213597
noncomputable def c2082t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cff30fcf3f3ffcf0f1c0370fc00c00fc03c4c3e
noncomputable def c2082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2082t⟩
theorem c2082t_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082t.values = true := by
  decide +kernel
noncomputable def c2082 : VerifiedNonhalting4 := ⟨c2082M,
  GhostNGram.check_neverHalts c2082M c2082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2082t_closed)⟩
noncomputable def c2083M : Machine 4 := unpackMachine4 3507237597
noncomputable def c2083t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fff3333f3f3f0cc3f33fcc033c034c3e03c403003f30fcc3c4c33
noncomputable def c2083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2083t⟩
theorem c2083t_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083t.values = true := by
  decide +kernel
noncomputable def c2083 : VerifiedNonhalting4 := ⟨c2083M,
  GhostNGram.check_neverHalts c2083M c2083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2083t_closed)⟩
noncomputable def c2084M : Machine 4 := unpackMachine4 3507253597
noncomputable def c2084t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccccf0334c3e3cf80f1c03433000c0c3003f330d
noncomputable def c2084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2084t⟩
theorem c2084t_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084t.values = true := by
  decide +kernel
noncomputable def c2084 : VerifiedNonhalting4 := ⟨c2084M,
  GhostNGram.check_neverHalts c2084M c2084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2084t_closed)⟩
noncomputable def c2085M : Machine 4 := unpackMachine4 3507277597
noncomputable def c2085t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf30cfc330fcf00d00c00fc03c4c3e
noncomputable def c2085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2085t⟩
theorem c2085t_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085t.values = true := by
  decide +kernel
noncomputable def c2085 : VerifiedNonhalting4 := ⟨c2085M,
  GhostNGram.check_neverHalts c2085M c2085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2085t_closed)⟩
noncomputable def c2086M : Machine 4 := unpackMachine4 3507293597
noncomputable def c2086tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f70f100f703d03f30fc00c0c3030f00f1
noncomputable def c2086tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333cff330f83f3cfcfff3
noncomputable def c2086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2086tl c2086tr
noncomputable def c2086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2086t⟩
theorem c2086tl_closed : every (GhostNGram.checkLocal c2086M c2086S 1) c2086tl.values = true := by
  decide +kernel
theorem c2086tr_closed : every (GhostNGram.checkLocal c2086M c2086S 1) c2086tr.values = true := by
  decide +kernel
theorem c2086t_closed : every (GhostNGram.checkLocal c2086M c2086S 1) c2086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2086tl c2086tr (by decide +kernel) c2086tl_closed c2086tr_closed
noncomputable def c2086 : VerifiedNonhalting4 := ⟨c2086M,
  GhostNGram.check_neverHalts c2086M c2086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2086t_closed)⟩
noncomputable def c2087M : Machine 4 := unpackMachine4 3507317597
noncomputable def c2087t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfffccccfcfcfc330fccff330fb0f1c0f70fc00c00fc03c4c33
noncomputable def c2087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2087t⟩
theorem c2087t_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087t.values = true := by
  decide +kernel
noncomputable def c2087 : VerifiedNonhalting4 := ⟨c2087M,
  GhostNGram.check_neverHalts c2087M c2087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2087t_closed)⟩
noncomputable def c2088M : Machine 4 := unpackMachine4 3507333597
noncomputable def c2088tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d0ff00f10fc4ff000c0cf00fc00fc
noncomputable def c2088tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3f3333ccfe0ff73fd30f8ffe
noncomputable def c2088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2088tl c2088tr
noncomputable def c2088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2088t⟩
theorem c2088tl_closed : every (GhostNGram.checkLocal c2088M c2088S 1) c2088tl.values = true := by
  decide +kernel
theorem c2088tr_closed : every (GhostNGram.checkLocal c2088M c2088S 1) c2088tr.values = true := by
  decide +kernel
theorem c2088t_closed : every (GhostNGram.checkLocal c2088M c2088S 1) c2088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2088tl c2088tr (by decide +kernel) c2088tl_closed c2088tr_closed
noncomputable def c2088 : VerifiedNonhalting4 := ⟨c2088M,
  GhostNGram.check_neverHalts c2088M c2088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2088t_closed)⟩
noncomputable def c2089M : Machine 4 := unpackMachine4 3507341597
noncomputable def c2089tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fd0fc4ff1c0f4ffc03c4cfc00c00fc0ff0cf1
noncomputable def c2089tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3fffe0fccccf33fbcfecff4c3ef0f8ffe
noncomputable def c2089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2089tl c2089tr
noncomputable def c2089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2089t⟩
theorem c2089tl_closed : every (GhostNGram.checkLocal c2089M c2089S 1) c2089tl.values = true := by
  decide +kernel
theorem c2089tr_closed : every (GhostNGram.checkLocal c2089M c2089S 1) c2089tr.values = true := by
  decide +kernel
theorem c2089t_closed : every (GhostNGram.checkLocal c2089M c2089S 1) c2089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2089tl c2089tr (by decide +kernel) c2089tl_closed c2089tr_closed
noncomputable def c2089 : VerifiedNonhalting4 := ⟨c2089M,
  GhostNGram.check_neverHalts c2089M c2089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2089t_closed)⟩
noncomputable def c2090M : Machine 4 := unpackMachine4 4787213597
noncomputable def c2090t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccfc0f8c3e0fcc0f100c0cf003f03cd
noncomputable def c2090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2090t⟩
theorem c2090t_closed : every (GhostNGram.checkLocal c2090M c2090S 1) c2090t.values = true := by
  decide +kernel
noncomputable def c2090 : VerifiedNonhalting4 := ⟨c2090M,
  GhostNGram.check_neverHalts c2090M c2090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2090t_closed)⟩
noncomputable def c2091M : Machine 4 := unpackMachine4 4787229597
noncomputable def c2091tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f80f10fc43cd3fc00fc00c0cf00fc03fc
noncomputable def c2091tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf3ff83f3333c3fe03fb0fe33fb3fe
noncomputable def c2091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2091tl c2091tr
noncomputable def c2091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2091t⟩
theorem c2091tl_closed : every (GhostNGram.checkLocal c2091M c2091S 1) c2091tl.values = true := by
  decide +kernel
theorem c2091tr_closed : every (GhostNGram.checkLocal c2091M c2091S 1) c2091tr.values = true := by
  decide +kernel
theorem c2091t_closed : every (GhostNGram.checkLocal c2091M c2091S 1) c2091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2091tl c2091tr (by decide +kernel) c2091tl_closed c2091tr_closed
noncomputable def c2091 : VerifiedNonhalting4 := ⟨c2091M,
  GhostNGram.check_neverHalts c2091M c2091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2091t_closed)⟩
noncomputable def c2092M : Machine 4 := unpackMachine4 4787237597
noncomputable def c2092tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfb03e03c43f10f34ff003f0cf000c00f00fc03fc
noncomputable def c2092tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3c3f3033cccf0ffb3fe03fb0fe33f8ffe
noncomputable def c2092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2092tl c2092tr
noncomputable def c2092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2092t⟩
theorem c2092tl_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092tl.values = true := by
  decide +kernel
theorem c2092tr_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092tr.values = true := by
  decide +kernel
theorem c2092t_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2092tl c2092tr (by decide +kernel) c2092tl_closed c2092tr_closed
noncomputable def c2092 : VerifiedNonhalting4 := ⟨c2092M,
  GhostNGram.check_neverHalts c2092M c2092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2092t_closed)⟩
noncomputable def c2093M : Machine 4 := unpackMachine4 4787253597
noncomputable def c2093t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3f3333f0feccf8f3ecffb03e03c43cd3fc00300cc0cf003f0c3e
noncomputable def c2093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2093t⟩
theorem c2093t_closed : every (GhostNGram.checkLocal c2093M c2093S 1) c2093t.values = true := by
  decide +kernel
noncomputable def c2093 : VerifiedNonhalting4 := ⟨c2093M,
  GhostNGram.check_neverHalts c2093M c2093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2093t_closed)⟩
noncomputable def c2094M : Machine 4 := unpackMachine4 4787293597
noncomputable def c2094tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f10ff43fc3ff00f13fc00fc00c0cf00fc0cfc
noncomputable def c2094tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3cffe0fccccf33f83fe30f80fec3fb3fe
noncomputable def c2094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c2094tl c2094tr
noncomputable def c2094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2094t⟩
theorem c2094tl_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094tl.values = true := by
  decide +kernel
theorem c2094tr_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094tr.values = true := by
  decide +kernel
theorem c2094t_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c2094tl c2094tr (by decide +kernel) c2094tl_closed c2094tr_closed
noncomputable def c2094 : VerifiedNonhalting4 := ⟨c2094M,
  GhostNGram.check_neverHalts c2094M c2094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2094t_closed)⟩
noncomputable def c2095M : Machine 4 := unpackMachine4 4787309597
noncomputable def c2095t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3f3333f3fec3f8cfe3ffb03e03c43fd03f003033c0ff00ff0c3e
noncomputable def c2095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2095t⟩
theorem c2095t_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095t.values = true := by
  decide +kernel
noncomputable def c2095 : VerifiedNonhalting4 := ⟨c2095M,
  GhostNGram.check_neverHalts c2095M c2095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2095t_closed)⟩
noncomputable def c2096M : Machine 4 := unpackMachine4 4787317597
noncomputable def c2096t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccfc0f8c3e0fcc0f100c0cf003f03fd
noncomputable def c2096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2096t⟩
theorem c2096t_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096t.values = true := by
  decide +kernel
noncomputable def c2096 : VerifiedNonhalting4 := ⟨c2096M,
  GhostNGram.check_neverHalts c2096M c2096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2096t_closed)⟩
noncomputable def c2097M : Machine 4 := unpackMachine4 4787333597
noncomputable def c2097tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0ff00f10fc4ff000c0cf00fc00fc
noncomputable def c2097tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3f3333f3fe30fb0fe33f8ffe
noncomputable def c2097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c2097tl c2097tr
noncomputable def c2097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2097t⟩
theorem c2097tl_closed : every (GhostNGram.checkLocal c2097M c2097S 1) c2097tl.values = true := by
  decide +kernel
theorem c2097tr_closed : every (GhostNGram.checkLocal c2097M c2097S 1) c2097tr.values = true := by
  decide +kernel
theorem c2097t_closed : every (GhostNGram.checkLocal c2097M c2097S 1) c2097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c2097tl c2097tr (by decide +kernel) c2097tl_closed c2097tr_closed
noncomputable def c2097 : VerifiedNonhalting4 := ⟨c2097M,
  GhostNGram.check_neverHalts c2097M c2097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2097t_closed)⟩
noncomputable def c2098M : Machine 4 := unpackMachine4 4787341597
noncomputable def c2098tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40f10fc40fc00c0cf03fc03fc
noncomputable def c2098tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3f3333f3fe30fb0fe33f8ffe
noncomputable def c2098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c2098tl c2098tr
noncomputable def c2098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2098t⟩
theorem c2098tl_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098tl.values = true := by
  decide +kernel
theorem c2098tr_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098tr.values = true := by
  decide +kernel
theorem c2098t_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c2098tl c2098tr (by decide +kernel) c2098tl_closed c2098tr_closed
noncomputable def c2098 : VerifiedNonhalting4 := ⟨c2098M,
  GhostNGram.check_neverHalts c2098M c2098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2098t_closed)⟩
noncomputable def c2099M : Machine 4 := unpackMachine4 4787357597
noncomputable def c2099t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3f3fe30fb0fe0fcc0f10ff4ff000c0cf003f303e
noncomputable def c2099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2099t⟩
theorem c2099t_closed : every (GhostNGram.checkLocal c2099M c2099S 1) c2099t.values = true := by
  decide +kernel
noncomputable def c2099 : VerifiedNonhalting4 := ⟨c2099M,
  GhostNGram.check_neverHalts c2099M c2099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2099t_closed)⟩
noncomputable def c2100M : Machine 4 := unpackMachine4 9907221597
noncomputable def c2100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf30f83f303c403003f030d
noncomputable def c2100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2100t⟩
theorem c2100t_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100t.values = true := by
  decide +kernel
noncomputable def c2100 : VerifiedNonhalting4 := ⟨c2100M,
  GhostNGram.check_neverHalts c2100M c2100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2100t_closed)⟩
noncomputable def c2101M : Machine 4 := unpackMachine4 9907277597
noncomputable def c2101tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1f738000383bbee0000e0c002800048e39ce0000e0ee738000383000004aa474000425491d0000000060000000096940000000ca04077801095d
noncomputable def c2101tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3c2547cb01de084af4df778000bc3000e04a9f2cefb80107cb01de0026eac003800953700009548e0c0004a923833bee000209c0038212a3f
noncomputable def c2101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1233795) c2101tl c2101tr
noncomputable def c2101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x212a0212002004a80048000), (unpackWindows 9 3 5 0x5df73beefbbc077bee7b9ce739c0038000), c2101t⟩
theorem c2101tl_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101tl.values = true := by
  decide +kernel
theorem c2101tr_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101tr.values = true := by
  decide +kernel
theorem c2101t_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1233795) c2101tl c2101tr (by decide +kernel) c2101tl_closed c2101tr_closed
noncomputable def c2101 : VerifiedNonhalting4 := ⟨c2101M,
  GhostNGram.check_neverHalts c2101M c2101S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2101t_closed)⟩
noncomputable def c2102M : Machine 4 := unpackMachine4 15027205597
noncomputable def c2102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff30f83f303f0030f0f00f1
noncomputable def c2102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2102t⟩
theorem c2102t_closed : every (GhostNGram.checkLocal c2102M c2102S 1) c2102t.values = true := by
  decide +kernel
noncomputable def c2102 : VerifiedNonhalting4 := ⟨c2102M,
  GhostNGram.check_neverHalts c2102M c2102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2102t_closed)⟩
noncomputable def c2103M : Machine 4 := unpackMachine4 16307237597
noncomputable def c2103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffff333ff3f3f0cc3f33fcf033f034c3e03c403003f30fcc3c4c33
noncomputable def c2103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2103t⟩
theorem c2103t_closed : every (GhostNGram.checkLocal c2103M c2103S 1) c2103t.values = true := by
  decide +kernel
noncomputable def c2103 : VerifiedNonhalting4 := ⟨c2103M,
  GhostNGram.check_neverHalts c2103M c2103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2103t_closed)⟩
noncomputable def c2104M : Machine 4 := unpackMachine4 16307269597
noncomputable def c2104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff30f83f303c403003f3c0d
noncomputable def c2104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2104t⟩
theorem c2104t_closed : every (GhostNGram.checkLocal c2104M c2104S 1) c2104t.values = true := by
  decide +kernel
noncomputable def c2104 : VerifiedNonhalting4 := ⟨c2104M,
  GhostNGram.check_neverHalts c2104M c2104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2104t_closed)⟩
noncomputable def c2105M : Machine 4 := unpackMachine4 16307293597
noncomputable def c2105t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff3f4c3e0fcc0f1f0f7c3c00c3c3003f0cfd
noncomputable def c2105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2105t⟩
theorem c2105t_closed : every (GhostNGram.checkLocal c2105M c2105S 1) c2105t.values = true := by
  decide +kernel
noncomputable def c2105 : VerifiedNonhalting4 := ⟨c2105M,
  GhostNGram.check_neverHalts c2105M c2105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2105t_closed)⟩
noncomputable def c2106M : Machine 4 := unpackMachine4 16307317597
noncomputable def c2106t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc330fcfc3d00c00fc03c4c3e
noncomputable def c2106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2106t⟩
theorem c2106t_closed : every (GhostNGram.checkLocal c2106M c2106S 1) c2106t.values = true := by
  decide +kernel
noncomputable def c2106 : VerifiedNonhalting4 := ⟨c2106M,
  GhostNGram.check_neverHalts c2106M c2106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2106t_closed)⟩
noncomputable def c2107M : Machine 4 := unpackMachine4 16307333597
noncomputable def c2107t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffcc3e3ff7ffd0fcccfd03c7c3d0ff003003f0cfc3ff3cfd
noncomputable def c2107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2107t⟩
theorem c2107t_closed : every (GhostNGram.checkLocal c2107M c2107S 1) c2107t.values = true := by
  decide +kernel
noncomputable def c2107 : VerifiedNonhalting4 := ⟨c2107M,
  GhostNGram.check_neverHalts c2107M c2107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2107t_closed)⟩
noncomputable def c2108M : Machine 4 := unpackMachine4 16307341597
noncomputable def c2108tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f40f100c00fc0ff03f1
noncomputable def c2108tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3f333fccfe3ff7ffd30f8ffe
noncomputable def c2108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2108tl c2108tr
noncomputable def c2108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2108t⟩
theorem c2108tl_closed : every (GhostNGram.checkLocal c2108M c2108S 1) c2108tl.values = true := by
  decide +kernel
theorem c2108tr_closed : every (GhostNGram.checkLocal c2108M c2108S 1) c2108tr.values = true := by
  decide +kernel
theorem c2108t_closed : every (GhostNGram.checkLocal c2108M c2108S 1) c2108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2108tl c2108tr (by decide +kernel) c2108tl_closed c2108tr_closed
noncomputable def c2108 : VerifiedNonhalting4 := ⟨c2108M,
  GhostNGram.check_neverHalts c2108M c2108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2108t_closed)⟩
noncomputable def c2109M : Machine 4 := unpackMachine4 16307349597
noncomputable def c2109t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcffe30f8cfe0fcfc3df3f43fc00c00fc03c7ffd
noncomputable def c2109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2109t⟩
theorem c2109t_closed : every (GhostNGram.checkLocal c2109M c2109S 1) c2109t.values = true := by
  decide +kernel
noncomputable def c2109 : VerifiedNonhalting4 := ⟨c2109M,
  GhostNGram.check_neverHalts c2109M c2109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2109t_closed)⟩
noncomputable def c2110M : Machine 4 := unpackMachine4 16307357597
noncomputable def c2110t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff30f83f303c403003f3c3d
noncomputable def c2110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2110t⟩
theorem c2110t_closed : every (GhostNGram.checkLocal c2110M c2110S 1) c2110t.values = true := by
  decide +kernel
noncomputable def c2110 : VerifiedNonhalting4 := ⟨c2110M,
  GhostNGram.check_neverHalts c2110M c2110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2110t_closed)⟩
noncomputable def c2111M : Machine 4 := unpackMachine4 17587205597
noncomputable def c2111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0fffffef3f8ffe0fcfc3e03c4c3e0ff003003f0cfc3ff0cfe
noncomputable def c2111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2111t⟩
theorem c2111t_closed : every (GhostNGram.checkLocal c2111M c2111S 1) c2111t.values = true := by
  decide +kernel
noncomputable def c2111 : VerifiedNonhalting4 := ⟨c2111M,
  GhostNGram.check_neverHalts c2111M c2111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2111t_closed)⟩
noncomputable def c2112M : Machine 4 := unpackMachine4 1203541597
noncomputable def c2112t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303e00fcf300200f34300203f0800f1000340031000c000fc300c400cd
noncomputable def c2112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c2112t⟩
theorem c2112t_closed : every (GhostNGram.checkLocal c2112M c2112S 2) c2112t.values = true := by
  decide +kernel
noncomputable def c2112 : VerifiedNonhalting4 := ⟨c2112M,
  GhostNGram.check_neverHalts c2112M c2112S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2112t_closed)⟩
noncomputable def c2113M : Machine 4 := unpackMachine4 1203549597
noncomputable def c2113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340f10fc40fc00c00f00fc03fc
noncomputable def c2113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fe3ff80fe0f0803e30f8cfe
noncomputable def c2113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2113tl c2113tr
noncomputable def c2113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2113t⟩
theorem c2113tl_closed : every (GhostNGram.checkLocal c2113M c2113S 1) c2113tl.values = true := by
  decide +kernel
theorem c2113tr_closed : every (GhostNGram.checkLocal c2113M c2113S 1) c2113tr.values = true := by
  decide +kernel
theorem c2113t_closed : every (GhostNGram.checkLocal c2113M c2113S 1) c2113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2113tl c2113tr (by decide +kernel) c2113tl_closed c2113tr_closed
noncomputable def c2113 : VerifiedNonhalting4 := ⟨c2113M,
  GhostNGram.check_neverHalts c2113M c2113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2113t_closed)⟩
noncomputable def c2114M : Machine 4 := unpackMachine4 1203581597
noncomputable def c2114tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c43331cccc40f31f00c4f031000c000fc300c7f031
noncomputable def c2114tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f30cf080fc20c0fbf0023033403cdcc008f0c2
noncomputable def c2114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245773) c2114tl c2114tr
noncomputable def c2114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2114t⟩
theorem c2114tl_closed : every (GhostNGram.checkLocal c2114M c2114S 2) c2114tl.values = true := by
  decide +kernel
theorem c2114tr_closed : every (GhostNGram.checkLocal c2114M c2114S 2) c2114tr.values = true := by
  decide +kernel
theorem c2114t_closed : every (GhostNGram.checkLocal c2114M c2114S 2) c2114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245773) c2114tl c2114tr (by decide +kernel) c2114tl_closed c2114tr_closed
noncomputable def c2114 : VerifiedNonhalting4 := ⟨c2114M,
  GhostNGram.check_neverHalts c2114M c2114S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2114t_closed)⟩
noncomputable def c2115M : Machine 4 := unpackMachine4 1203589597
noncomputable def c2115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0fccc3e0c083c233f83f103343fc00c00fc03c43cd
noncomputable def c2115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2115t⟩
theorem c2115t_closed : every (GhostNGram.checkLocal c2115M c2115S 1) c2115t.values = true := by
  decide +kernel
noncomputable def c2115 : VerifiedNonhalting4 := ⟨c2115M,
  GhostNGram.check_neverHalts c2115M c2115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2115t_closed)⟩
noncomputable def c2116M : Machine 4 := unpackMachine4 1203621597
noncomputable def c2116t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0f803f3fc00803fdcc0080fc23c0f7f031003c4c031000c000fcf00c430fd
noncomputable def c2116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2116t⟩
theorem c2116t_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116t.values = true := by
  decide +kernel
noncomputable def c2116 : VerifiedNonhalting4 := ⟨c2116M,
  GhostNGram.check_neverHalts c2116M c2116S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2116t_closed)⟩
noncomputable def c2117M : Machine 4 := unpackMachine4 1203629597
noncomputable def c2117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0fcc3c230f8cfe03c40fd00c00fc0ff03fd
noncomputable def c2117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2117t⟩
theorem c2117t_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117t.values = true := by
  decide +kernel
noncomputable def c2117 : VerifiedNonhalting4 := ⟨c2117M,
  GhostNGram.check_neverHalts c2117M c2117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2117t_closed)⟩
noncomputable def c2118M : Machine 4 := unpackMachine4 15283845597
noncomputable def c2118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc3c230f83f333f0ffc00c0c3c03f00f1
noncomputable def c2118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2118t⟩
theorem c2118t_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118t.values = true := by
  decide +kernel
noncomputable def c2118 : VerifiedNonhalting4 := ⟨c2118M,
  GhostNGram.check_neverHalts c2118M c2118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2118t_closed)⟩
noncomputable def c2119M : Machine 4 := unpackMachine4 17843845597
noncomputable def c2119t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffccfe3ff83f303c43c200c00fc0ff0c3e
noncomputable def c2119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2119t⟩
theorem c2119t_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119t.values = true := by
  decide +kernel
noncomputable def c2119 : VerifiedNonhalting4 := ⟨c2119M,
  GhostNGram.check_neverHalts c2119M c2119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2119t_closed)⟩
noncomputable def c2120M : Machine 4 := unpackMachine4 19123845597
noncomputable def c2120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f83c230f8cfe3ff3ffc00c00fc0ff00f1
noncomputable def c2120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0fccc3ff0fccff
noncomputable def c2120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2120tl c2120tr
noncomputable def c2120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2120t⟩
theorem c2120tl_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120tl.values = true := by
  decide +kernel
theorem c2120tr_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120tr.values = true := by
  decide +kernel
theorem c2120t_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2120tl c2120tr (by decide +kernel) c2120tl_closed c2120tr_closed
noncomputable def c2120 : VerifiedNonhalting4 := ⟨c2120M,
  GhostNGram.check_neverHalts c2120M c2120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2120t_closed)⟩
noncomputable def c2121M : Machine 4 := unpackMachine4 19124965597
noncomputable def c2121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3efff00f10fc83fc00c00fc33f0ffc
noncomputable def c2121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3ff3fbc330fcccff
noncomputable def c2121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2121tl c2121tr
noncomputable def c2121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2121t⟩
theorem c2121tl_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121tl.values = true := by
  decide +kernel
theorem c2121tr_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121tr.values = true := by
  decide +kernel
theorem c2121t_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2121tl c2121tr (by decide +kernel) c2121tl_closed c2121tr_closed
noncomputable def c2121 : VerifiedNonhalting4 := ⟨c2121M,
  GhostNGram.check_neverHalts c2121M c2121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2121t_closed)⟩
noncomputable def c2122M : Machine 4 := unpackMachine4 1205133597
noncomputable def c2122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f10ff33fc03c40fc00c03f0c0f30fc
noncomputable def c2122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff33ff8cf30fcccfe3f343f230f83fe
noncomputable def c2122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2122tl c2122tr
noncomputable def c2122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2122t⟩
theorem c2122tl_closed : every (GhostNGram.checkLocal c2122M c2122S 1) c2122tl.values = true := by
  decide +kernel
theorem c2122tr_closed : every (GhostNGram.checkLocal c2122M c2122S 1) c2122tr.values = true := by
  decide +kernel
theorem c2122t_closed : every (GhostNGram.checkLocal c2122M c2122S 1) c2122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2122tl c2122tr (by decide +kernel) c2122tl_closed c2122tr_closed
noncomputable def c2122 : VerifiedNonhalting4 := ⟨c2122M,
  GhostNGram.check_neverHalts c2122M c2122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2122t_closed)⟩
noncomputable def c2123M : Machine 4 := unpackMachine4 1205141597
noncomputable def c2123tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3cdccf34f3cdf0337000d3033433cd003c4f031fc0c700fc000c000fc000c700f1
noncomputable def c2123tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fcfc3f300fcffff20c0fb03f3cffcbcff20ffcb0ff2fc0c80ff233fc8fff2
noncomputable def c2123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c2123tl c2123tr
noncomputable def c2123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2123t⟩
theorem c2123tl_closed : every (GhostNGram.checkLocal c2123M c2123S 2) c2123tl.values = true := by
  decide +kernel
theorem c2123tr_closed : every (GhostNGram.checkLocal c2123M c2123S 2) c2123tr.values = true := by
  decide +kernel
theorem c2123t_closed : every (GhostNGram.checkLocal c2123M c2123S 2) c2123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c2123tl c2123tr (by decide +kernel) c2123tl_closed c2123tr_closed
noncomputable def c2123 : VerifiedNonhalting4 := ⟨c2123M,
  GhostNGram.check_neverHalts c2123M c2123S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2123t_closed)⟩
noncomputable def c2124M : Machine 4 := unpackMachine4 1205149597
noncomputable def c2124tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf340f10fc4ccd3fc00fc00c0cf00fc03fc
noncomputable def c2124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3fecff8ffe03fb0fe0fcb03e30f8cfe
noncomputable def c2124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2124tl c2124tr
noncomputable def c2124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2124t⟩
theorem c2124tl_closed : every (GhostNGram.checkLocal c2124M c2124S 1) c2124tl.values = true := by
  decide +kernel
theorem c2124tr_closed : every (GhostNGram.checkLocal c2124M c2124S 1) c2124tr.values = true := by
  decide +kernel
theorem c2124t_closed : every (GhostNGram.checkLocal c2124M c2124S 1) c2124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2124tl c2124tr (by decide +kernel) c2124tl_closed c2124tr_closed
noncomputable def c2124 : VerifiedNonhalting4 := ⟨c2124M,
  GhostNGram.check_neverHalts c2124M c2124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2124t_closed)⟩
noncomputable def c2125M : Machine 4 := unpackMachine4 1205221597
noncomputable def c2125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3e0fcfc323ff7ffd0fcbc3d33f7c3100c00fc03c7cfd
noncomputable def c2125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2125t⟩
theorem c2125t_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125t.values = true := by
  decide +kernel
noncomputable def c2125 : VerifiedNonhalting4 := ⟨c2125M,
  GhostNGram.check_neverHalts c2125M c2125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2125t_closed)⟩
noncomputable def c2126M : Machine 4 := unpackMachine4 2485445597
noncomputable def c2126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f10ff33fc03c40fc00c03f0c0f30fc
noncomputable def c2126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0fccff3333cffe30f8cfe0ff8cf3
noncomputable def c2126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2126tl c2126tr
noncomputable def c2126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2126t⟩
theorem c2126tl_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126tl.values = true := by
  decide +kernel
theorem c2126tr_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126tr.values = true := by
  decide +kernel
theorem c2126t_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2126tl c2126tr (by decide +kernel) c2126tl_closed c2126tr_closed
noncomputable def c2126 : VerifiedNonhalting4 := ⟨c2126M,
  GhostNGram.check_neverHalts c2126M c2126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2126t_closed)⟩
noncomputable def c2127M : Machine 4 := unpackMachine4 15285445597
noncomputable def c2127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3f230f83f3f3f3ffc00c3c3c03f00f1
noncomputable def c2127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2127t⟩
theorem c2127t_closed : every (GhostNGram.checkLocal c2127M c2127S 1) c2127t.values = true := by
  decide +kernel
noncomputable def c2127 : VerifiedNonhalting4 := ⟨c2127M,
  GhostNGram.check_neverHalts c2127M c2127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2127t_closed)⟩
noncomputable def c2128M : Machine 4 := unpackMachine4 17845445597
noncomputable def c2128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f80f10fc83fc00c00fc33f0ffc
noncomputable def c2128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0fffffe33fbcfe3ff83f3
noncomputable def c2128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2128tl c2128tr
noncomputable def c2128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2128t⟩
theorem c2128tl_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128tl.values = true := by
  decide +kernel
theorem c2128tr_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128tr.values = true := by
  decide +kernel
theorem c2128t_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2128tl c2128tr (by decide +kernel) c2128tl_closed c2128tr_closed
noncomputable def c2128 : VerifiedNonhalting4 := ⟨c2128M,
  GhostNGram.check_neverHalts c2128M c2128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2128t_closed)⟩
noncomputable def c2129M : Machine 4 := unpackMachine4 19125445597
noncomputable def c2129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe03c43f230f8ffc00c00fc0ff3ffc
noncomputable def c2129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c2129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2129tl c2129tr
noncomputable def c2129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2129t⟩
theorem c2129tl_closed : every (GhostNGram.checkLocal c2129M c2129S 1) c2129tl.values = true := by
  decide +kernel
theorem c2129tr_closed : every (GhostNGram.checkLocal c2129M c2129S 1) c2129tr.values = true := by
  decide +kernel
theorem c2129t_closed : every (GhostNGram.checkLocal c2129M c2129S 1) c2129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2129tl c2129tr (by decide +kernel) c2129tl_closed c2129tr_closed
noncomputable def c2129 : VerifiedNonhalting4 := ⟨c2129M,
  GhostNGram.check_neverHalts c2129M c2129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2129t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part179
