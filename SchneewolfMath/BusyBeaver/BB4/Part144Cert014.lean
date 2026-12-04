import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part144
noncomputable def c1215M : Machine 4 := unpackMachine4 14465588457
noncomputable def c1215tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf030c0310ffc33ff00c0333f300cfc00c30000c33030cf0c333f0
noncomputable def c1215tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0303cfc33c203f083fc2333f40ffd33cc400f1303f4cffd
noncomputable def c1215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c1215tl c1215tr
noncomputable def c1215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1215t⟩
theorem c1215tl_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tl.values = true := by
  decide +kernel
theorem c1215tr_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tr.values = true := by
  decide +kernel
theorem c1215t_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c1215tl c1215tr (by decide +kernel) c1215tl_closed c1215tr_closed
noncomputable def c1215 : VerifiedNonhalting4 := ⟨c1215M,
  GhostNGram.check_neverHalts c1215M c1215S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1215t_closed)⟩
noncomputable def c1216M : Machine 4 := unpackMachine4 14529588457
noncomputable def c1216tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c4300c300c433f0000c330300fcc03ff0
noncomputable def c1216tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc0fc203c0c03c2303f40cfd03ff433c2
noncomputable def c1216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1216tl c1216tr
noncomputable def c1216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1216t⟩
theorem c1216tl_closed : every (GhostNGram.checkLocal c1216M c1216S 2) c1216tl.values = true := by
  decide +kernel
theorem c1216tr_closed : every (GhostNGram.checkLocal c1216M c1216S 2) c1216tr.values = true := by
  decide +kernel
theorem c1216t_closed : every (GhostNGram.checkLocal c1216M c1216S 2) c1216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1216tl c1216tr (by decide +kernel) c1216tl_closed c1216tr_closed
noncomputable def c1216 : VerifiedNonhalting4 := ⟨c1216M,
  GhostNGram.check_neverHalts c1216M c1216S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1216t_closed)⟩
noncomputable def c1217M : Machine 4 := unpackMachine4 14593588457
noncomputable def c1217tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc3133cc43c0ccffc0300c300c433f0ccfc33c30000c33030cfcc03ff0
noncomputable def c1217tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0c0f3f03f083fc20000c0002030080ffd303f4ccfd33ff433c2
noncomputable def c1217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1217tl c1217tr
noncomputable def c1217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1217t⟩
theorem c1217tl_closed : every (GhostNGram.checkLocal c1217M c1217S 2) c1217tl.values = true := by
  decide +kernel
theorem c1217tr_closed : every (GhostNGram.checkLocal c1217M c1217S 2) c1217tr.values = true := by
  decide +kernel
theorem c1217t_closed : every (GhostNGram.checkLocal c1217M c1217S 2) c1217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1217tl c1217tr (by decide +kernel) c1217tl_closed c1217tr_closed
noncomputable def c1217 : VerifiedNonhalting4 := ⟨c1217M,
  GhostNGram.check_neverHalts c1217M c1217S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1217t_closed)⟩
noncomputable def c1218M : Machine 4 := unpackMachine4 14657588457
noncomputable def c1218tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3330c0c3c30cf000c0c303cc0ff0
noncomputable def c1218tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f703dccf70f1c0c733103c73f1
noncomputable def c1218tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1218tll c1218tlr
noncomputable def c1218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccff03f0cfcf030c0f30300ff0033f080030f083fdcff4cc2cf08c03
noncomputable def c1218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1218tl c1218tr
noncomputable def c1218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1218t⟩
theorem c1218tll_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218tll.values = true := by
  decide +kernel
theorem c1218tlr_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218tlr.values = true := by
  decide +kernel
theorem c1218tl_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1218tll c1218tlr (by decide +kernel) c1218tll_closed c1218tlr_closed
theorem c1218tr_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218tr.values = true := by
  decide +kernel
theorem c1218t_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1218tl c1218tr (by decide +kernel) c1218tl_closed c1218tr_closed
noncomputable def c1218 : VerifiedNonhalting4 := ⟨c1218M,
  GhostNGram.check_neverHalts c1218M c1218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1218t_closed)⟩
noncomputable def c1219M : Machine 4 := unpackMachine4 14785588457
noncomputable def c1219t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3303cfc33c2303f40ffd03f08300c300c433f0000c330300ffc000f1
noncomputable def c1219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1219t⟩
theorem c1219t_closed : every (GhostNGram.checkLocal c1219M c1219S 2) c1219t.values = true := by
  decide +kernel
noncomputable def c1219 : VerifiedNonhalting4 := ⟨c1219M,
  GhostNGram.check_neverHalts c1219M c1219S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1219t_closed)⟩
noncomputable def c1220M : Machine 4 := unpackMachine4 14913588457
noncomputable def c1220t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccc0f3f03f080ffd0cf083fc2003c4300c300c433f0000c330300ffc0c0fd
noncomputable def c1220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1220t⟩
theorem c1220t_closed : every (GhostNGram.checkLocal c1220M c1220S 2) c1220t.values = true := by
  decide +kernel
noncomputable def c1220 : VerifiedNonhalting4 := ⟨c1220M,
  GhostNGram.check_neverHalts c1220M c1220S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1220t_closed)⟩
noncomputable def c1221M : Machine 4 := unpackMachine4 15105588457
noncomputable def c1221tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c400f10c03030cc0f3303cf00cfc030f0000c33030033c03ff0
noncomputable def c1221tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc0f3f0cf080fc203ccc0ffd0c308c0fd300f4cf3d00ff43cc2
noncomputable def c1221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c1221tl c1221tr
noncomputable def c1221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1221t⟩
theorem c1221tl_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221tl.values = true := by
  decide +kernel
theorem c1221tr_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221tr.values = true := by
  decide +kernel
theorem c1221t_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c1221tl c1221tr (by decide +kernel) c1221tl_closed c1221tr_closed
noncomputable def c1221 : VerifiedNonhalting4 := ⟨c1221M,
  GhostNGram.check_neverHalts c1221M c1221S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1221t_closed)⟩
noncomputable def c1222M : Machine 4 := unpackMachine4 15169588457
noncomputable def c1222tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300cccfc03ff0cffc330f0000c330300c3c033f0
noncomputable def c1222tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc40cf130fc4c031cc33333cccff3000f1
noncomputable def c1222tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16140) c1222tll c1222tlr
noncomputable def c1222trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0830c2cc3080ffd303f403fd30ff4cffd
noncomputable def c1222trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cfcc33f03cfc0f3303f083fc2cff08033f
noncomputable def c1222tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209858) c1222trl c1222trr
noncomputable def c1222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c1222tl c1222tr
noncomputable def c1222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c1222t⟩
theorem c1222tll_closed : every (GhostNGram.checkLocal c1222M c1222S 2) c1222tll.values = true := by
  decide +kernel
theorem c1222tlr_closed : every (GhostNGram.checkLocal c1222M c1222S 2) c1222tlr.values = true := by
  decide +kernel
theorem c1222tl_closed : every (GhostNGram.checkLocal c1222M c1222S 2) c1222tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16140) c1222tll c1222tlr (by decide +kernel) c1222tll_closed c1222tlr_closed
theorem c1222trl_closed : every (GhostNGram.checkLocal c1222M c1222S 2) c1222trl.values = true := by
  decide +kernel
theorem c1222trr_closed : every (GhostNGram.checkLocal c1222M c1222S 2) c1222trr.values = true := by
  decide +kernel
theorem c1222tr_closed : every (GhostNGram.checkLocal c1222M c1222S 2) c1222tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209858) c1222trl c1222trr (by decide +kernel) c1222trl_closed c1222trr_closed
theorem c1222t_closed : every (GhostNGram.checkLocal c1222M c1222S 2) c1222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c1222tl c1222tr (by decide +kernel) c1222tl_closed c1222tr_closed
noncomputable def c1222 : VerifiedNonhalting4 := ⟨c1222M,
  GhostNGram.check_neverHalts c1222M c1222S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1222t_closed)⟩
noncomputable def c1223M : Machine 4 := unpackMachine4 15233588457
noncomputable def c1223t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3f00ccc0f330cf080ffd033080fc2003c4300c300c433f0000c330300ffc0c0fd
noncomputable def c1223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1223t⟩
theorem c1223t_closed : every (GhostNGram.checkLocal c1223M c1223S 2) c1223t.values = true := by
  decide +kernel
noncomputable def c1223 : VerifiedNonhalting4 := ⟨c1223M,
  GhostNGram.check_neverHalts c1223M c1223S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1223t_closed)⟩
noncomputable def c1224M : Machine 4 := unpackMachine4 15297588457
noncomputable def c1224tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c1224tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdccf40fdc3f73f1ccc40f1c3c703d
noncomputable def c1224tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1224tll c1224tlr
noncomputable def c1224trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3ccccf3303ccfc233083c2cf08333
noncomputable def c1224trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc33f0fcf3f33fcf33f
noncomputable def c1224tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c1224trl c1224trr
noncomputable def c1224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1224tl c1224tr
noncomputable def c1224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1224t⟩
theorem c1224tll_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224tll.values = true := by
  decide +kernel
theorem c1224tlr_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224tlr.values = true := by
  decide +kernel
theorem c1224tl_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1224tll c1224tlr (by decide +kernel) c1224tll_closed c1224tlr_closed
theorem c1224trl_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224trl.values = true := by
  decide +kernel
theorem c1224trr_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224trr.values = true := by
  decide +kernel
theorem c1224tr_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c1224trl c1224trr (by decide +kernel) c1224trl_closed c1224trr_closed
theorem c1224t_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1224tl c1224tr (by decide +kernel) c1224tl_closed c1224tr_closed
noncomputable def c1224 : VerifiedNonhalting4 := ⟨c1224M,
  GhostNGram.check_neverHalts c1224M c1224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1224t_closed)⟩
noncomputable def c1225M : Machine 4 := unpackMachine4 15361588457
noncomputable def c1225tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfc7f3f1fc3c400f13c3c433f1300c4f0ccfc330300c000c33030fc033c031
noncomputable def c1225tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcffff3f03cfcf33ffccfc3f3ffcf0833c23cf08f0c2303f7c0fdfc308333f
noncomputable def c1225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c1225tl c1225tr
noncomputable def c1225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c1225t⟩
theorem c1225tl_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225tl.values = true := by
  decide +kernel
theorem c1225tr_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225tr.values = true := by
  decide +kernel
theorem c1225t_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c1225tl c1225tr (by decide +kernel) c1225tl_closed c1225tr_closed
noncomputable def c1225 : VerifiedNonhalting4 := ⟨c1225M,
  GhostNGram.check_neverHalts c1225M c1225S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1225t_closed)⟩
noncomputable def c1226M : Machine 4 := unpackMachine4 16641588457
noncomputable def c1226t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfcc0fd0cf08c031000c330300c03000f1
noncomputable def c1226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1226t⟩
theorem c1226t_closed : every (GhostNGram.checkLocal c1226M c1226S 2) c1226t.values = true := by
  decide +kernel
noncomputable def c1226 : VerifiedNonhalting4 := ⟨c1226M,
  GhostNGram.check_neverHalts c1226M c1226S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1226t_closed)⟩
noncomputable def c1227M : Machine 4 := unpackMachine4 17985588457
noncomputable def c1227tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3333cc30330cc33303f0cfc00f000c0c30c3c300c
noncomputable def c1227tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3dc0f73f13fc7ff103c70f1ff30031c0c43f1
noncomputable def c1227tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1227tll c1227tlr
noncomputable def c1227trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc2ff0bcc20f0b3c2030b0c2c3f43fdcff4cc2
noncomputable def c1227trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfffc30cff33f330fcc3cc0cf03fc0cfc3
noncomputable def c1227tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c1227trl c1227trr
noncomputable def c1227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1227tl c1227tr
noncomputable def c1227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1227t⟩
theorem c1227tll_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227tll.values = true := by
  decide +kernel
theorem c1227tlr_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227tlr.values = true := by
  decide +kernel
theorem c1227tl_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1227tll c1227tlr (by decide +kernel) c1227tll_closed c1227tlr_closed
theorem c1227trl_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227trl.values = true := by
  decide +kernel
theorem c1227trr_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227trr.values = true := by
  decide +kernel
theorem c1227tr_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c1227trl c1227trr (by decide +kernel) c1227trl_closed c1227trr_closed
theorem c1227t_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1227tl c1227tr (by decide +kernel) c1227tl_closed c1227tr_closed
noncomputable def c1227 : VerifiedNonhalting4 := ⟨c1227M,
  GhostNGram.check_neverHalts c1227M c1227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1227t_closed)⟩
noncomputable def c1228M : Machine 4 := unpackMachine4 18049588457
noncomputable def c1228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f40fdc3c43f1cfc4fccc0c4c0c00c0c3033300f1
noncomputable def c1228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff33f3c0ccc33f0cfc20c0c3c2cff4cc2cf0b303
noncomputable def c1228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1228tl c1228tr
noncomputable def c1228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1228t⟩
theorem c1228tl_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228tl.values = true := by
  decide +kernel
theorem c1228tr_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228tr.values = true := by
  decide +kernel
theorem c1228t_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1228tl c1228tr (by decide +kernel) c1228tl_closed c1228tr_closed
noncomputable def c1228 : VerifiedNonhalting4 := ⟨c1228M,
  GhostNGram.check_neverHalts c1228M c1228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1228t_closed)⟩
noncomputable def c1229M : Machine 4 := unpackMachine4 18177588457
noncomputable def c1229tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c23f080fdc3f43c2c0c40f100c0c3030330f1
noncomputable def c1229tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30cf03fc0c0c3f00c303000f003300f303
noncomputable def c1229tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c1229tll c1229tlr
noncomputable def c1229trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff03f30ffc3f3f0ffc3f30c3c3cf0c03f
noncomputable def c1229trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc3fccff3cfff3f03ffcff
noncomputable def c1229tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13119) c1229trl c1229trr
noncomputable def c1229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c1229tl c1229tr
noncomputable def c1229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1229t⟩
theorem c1229tll_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229tll.values = true := by
  decide +kernel
theorem c1229tlr_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229tlr.values = true := by
  decide +kernel
theorem c1229tl_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c1229tll c1229tlr (by decide +kernel) c1229tll_closed c1229tlr_closed
theorem c1229trl_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229trl.values = true := by
  decide +kernel
theorem c1229trr_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229trr.values = true := by
  decide +kernel
theorem c1229tr_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13119) c1229trl c1229trr (by decide +kernel) c1229trl_closed c1229trr_closed
theorem c1229t_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c1229tl c1229tr (by decide +kernel) c1229tl_closed c1229tr_closed
noncomputable def c1229 : VerifiedNonhalting4 := ⟨c1229M,
  GhostNGram.check_neverHalts c1229M c1229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1229t_closed)⟩
noncomputable def c1230M : Machine 4 := unpackMachine4 18305588457
noncomputable def c1230tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c430cc300c4030c000c330300c0300f0c
noncomputable def c1230tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc33c300cfc33c2300f4c0fd0c30830c3
noncomputable def c1230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c1230tl c1230tr
noncomputable def c1230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1230t⟩
theorem c1230tl_closed : every (GhostNGram.checkLocal c1230M c1230S 2) c1230tl.values = true := by
  decide +kernel
theorem c1230tr_closed : every (GhostNGram.checkLocal c1230M c1230S 2) c1230tr.values = true := by
  decide +kernel
theorem c1230t_closed : every (GhostNGram.checkLocal c1230M c1230S 2) c1230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c1230tl c1230tr (by decide +kernel) c1230tl_closed c1230tr_closed
noncomputable def c1230 : VerifiedNonhalting4 := ⟨c1230M,
  GhostNGram.check_neverHalts c1230M c1230S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1230t_closed)⟩
noncomputable def c1231M : Machine 4 := unpackMachine4 18369588457
noncomputable def c1231tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3d300c40c31003c43f30000c330300ccc0300c
noncomputable def c1231tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc0f030cf0c33c2033f40cc200f080303
noncomputable def c1231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1231tl c1231tr
noncomputable def c1231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c1231t⟩
theorem c1231tl_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231tl.values = true := by
  decide +kernel
theorem c1231tr_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231tr.values = true := by
  decide +kernel
theorem c1231t_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1231tl c1231tr (by decide +kernel) c1231tl_closed c1231tr_closed
noncomputable def c1231 : VerifiedNonhalting4 := ⟨c1231M,
  GhostNGram.check_neverHalts c1231M c1231S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1231t_closed)⟩
noncomputable def c1232M : Machine 4 := unpackMachine4 18497588457
noncomputable def c1232tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c1232tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f733d03f73f1ccc40f1c3c703d
noncomputable def c1232tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1232tll c1232tlr
noncomputable def c1232trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c003c00f3c2cff4cc20f08fc2
noncomputable def c1232trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccff03f0cfcfc3cc0cf03330c03f
noncomputable def c1232tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c1232trl c1232trr
noncomputable def c1232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1232tl c1232tr
noncomputable def c1232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1232t⟩
theorem c1232tll_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232tll.values = true := by
  decide +kernel
theorem c1232tlr_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232tlr.values = true := by
  decide +kernel
theorem c1232tl_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1232tll c1232tlr (by decide +kernel) c1232tll_closed c1232tlr_closed
theorem c1232trl_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232trl.values = true := by
  decide +kernel
theorem c1232trr_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232trr.values = true := by
  decide +kernel
theorem c1232tr_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c1232trl c1232trr (by decide +kernel) c1232trl_closed c1232trr_closed
theorem c1232t_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1232tl c1232tr (by decide +kernel) c1232tl_closed c1232tr_closed
noncomputable def c1232 : VerifiedNonhalting4 := ⟨c1232M,
  GhostNGram.check_neverHalts c1232M c1232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1232t_closed)⟩
noncomputable def c1233M : Machine 4 := unpackMachine4 18625588457
noncomputable def c1233tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c30bf0c2303f400f1f00f7c0fd300c4f0ccfc330300c000c33030fc033c031
noncomputable def c1233tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcffff3f03cfcf33ffccfc3f3ffcfcc33f33cfccf0f33cf0bf3c2fc3cc333f
noncomputable def c1233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13250) c1233tl c1233tr
noncomputable def c1233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c1233t⟩
theorem c1233tl_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233tl.values = true := by
  decide +kernel
theorem c1233tr_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233tr.values = true := by
  decide +kernel
theorem c1233t_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13250) c1233tl c1233tr (by decide +kernel) c1233tl_closed c1233tr_closed
noncomputable def c1233 : VerifiedNonhalting4 := ⟨c1233M,
  GhostNGram.check_neverHalts c1233M c1233S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1233t_closed)⟩
noncomputable def c1234M : Machine 4 := unpackMachine4 18817588457
noncomputable def c1234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cc3333f083c2cf0bfc203f40f1c3c4c0c00c0c30c0c70fd
noncomputable def c1234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcf3f0cff33ffcfcff3ffcccf33ccff33f3cfc3f
noncomputable def c1234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c1234tl c1234tr
noncomputable def c1234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1234t⟩
theorem c1234tl_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tl.values = true := by
  decide +kernel
theorem c1234tr_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tr.values = true := by
  decide +kernel
theorem c1234t_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c1234tl c1234tr (by decide +kernel) c1234tl_closed c1234tr_closed
noncomputable def c1234 : VerifiedNonhalting4 := ⟨c1234M,
  GhostNGram.check_neverHalts c1234M c1234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1234t_closed)⟩
noncomputable def c1235M : Machine 4 := unpackMachine4 18945588457
noncomputable def c1235tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0fd33cf400fd00fc4c031003c4c03d00f3030cc0f3300cf0000c330300c0300fcc
noncomputable def c1235tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfc0f3f0cfcc30f30f3cc3ff303f0803c20cf0830c200ff40ffd0f3080f33
noncomputable def c1235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c1235tl c1235tr
noncomputable def c1235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1235t⟩
theorem c1235tl_closed : every (GhostNGram.checkLocal c1235M c1235S 2) c1235tl.values = true := by
  decide +kernel
theorem c1235tr_closed : every (GhostNGram.checkLocal c1235M c1235S 2) c1235tr.values = true := by
  decide +kernel
theorem c1235t_closed : every (GhostNGram.checkLocal c1235M c1235S 2) c1235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c1235tl c1235tr (by decide +kernel) c1235tl_closed c1235tr_closed
noncomputable def c1235 : VerifiedNonhalting4 := ⟨c1235M,
  GhostNGram.check_neverHalts c1235M c1235S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1235t_closed)⟩
noncomputable def c1236M : Machine 4 := unpackMachine4 19009588457
noncomputable def c1236tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1ccf333fcc300c43f0c000c330300c03330cc
noncomputable def c1236tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ff4c3fd03ff4c0fd30fc4cff1300f403fd
noncomputable def c1236tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c1236tll c1236tlr
noncomputable def c1236trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3cf3fc203ccc0fc2cc30833c2ccf083fc2
noncomputable def c1236trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cfcc33f03cff3ff30cfcf33f30ffcc033f
noncomputable def c1236tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209139) c1236trl c1236trr
noncomputable def c1236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c1236tl c1236tr
noncomputable def c1236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c1236t⟩
theorem c1236tll_closed : every (GhostNGram.checkLocal c1236M c1236S 2) c1236tll.values = true := by
  decide +kernel
theorem c1236tlr_closed : every (GhostNGram.checkLocal c1236M c1236S 2) c1236tlr.values = true := by
  decide +kernel
theorem c1236tl_closed : every (GhostNGram.checkLocal c1236M c1236S 2) c1236tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c1236tll c1236tlr (by decide +kernel) c1236tll_closed c1236tlr_closed
theorem c1236trl_closed : every (GhostNGram.checkLocal c1236M c1236S 2) c1236trl.values = true := by
  decide +kernel
theorem c1236trr_closed : every (GhostNGram.checkLocal c1236M c1236S 2) c1236trr.values = true := by
  decide +kernel
theorem c1236tr_closed : every (GhostNGram.checkLocal c1236M c1236S 2) c1236tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209139) c1236trl c1236trr (by decide +kernel) c1236trl_closed c1236trr_closed
theorem c1236t_closed : every (GhostNGram.checkLocal c1236M c1236S 2) c1236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c1236tl c1236tr (by decide +kernel) c1236tl_closed c1236tr_closed
noncomputable def c1236 : VerifiedNonhalting4 := ⟨c1236M,
  GhostNGram.check_neverHalts c1236M c1236S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1236t_closed)⟩
noncomputable def c1237M : Machine 4 := unpackMachine4 19137588457
noncomputable def c1237tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf1c3c70313330fccccc4ff03030f3000c0c3033c0f0c
noncomputable def c1237tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0bfc2f3083c2cf083fdcff40fdc0f733dc3f4cc2
noncomputable def c1237tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1237tll c1237tlr
noncomputable def c1237trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff330ff3f3f3cc3f33fcc0f3c3ccf330ccf333fccccf3
noncomputable def c1237trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffc0ffc3fcf3f0cff33ffcfccff
noncomputable def c1237tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c1237trl c1237trr
noncomputable def c1237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1237tl c1237tr
noncomputable def c1237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1237t⟩
theorem c1237tll_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tll.values = true := by
  decide +kernel
theorem c1237tlr_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tlr.values = true := by
  decide +kernel
theorem c1237tl_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1237tll c1237tlr (by decide +kernel) c1237tll_closed c1237tlr_closed
theorem c1237trl_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237trl.values = true := by
  decide +kernel
theorem c1237trr_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237trr.values = true := by
  decide +kernel
theorem c1237tr_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c1237trl c1237trr (by decide +kernel) c1237trl_closed c1237trr_closed
theorem c1237t_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1237tl c1237tr (by decide +kernel) c1237tl_closed c1237tr_closed
noncomputable def c1237 : VerifiedNonhalting4 := ⟨c1237M,
  GhostNGram.check_neverHalts c1237M c1237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1237t_closed)⟩
noncomputable def c1238M : Machine 4 := unpackMachine4 20481588457
noncomputable def c1238tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f10f330c031003c4300c000c33030033c030cc
noncomputable def c1238tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc33c200cfc30c230cf4cf3d303f43cc2
noncomputable def c1238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c1238tl c1238tr
noncomputable def c1238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c1238t⟩
theorem c1238tl_closed : every (GhostNGram.checkLocal c1238M c1238S 2) c1238tl.values = true := by
  decide +kernel
theorem c1238tr_closed : every (GhostNGram.checkLocal c1238M c1238S 2) c1238tr.values = true := by
  decide +kernel
theorem c1238t_closed : every (GhostNGram.checkLocal c1238M c1238S 2) c1238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c1238tl c1238tr (by decide +kernel) c1238tl_closed c1238tr_closed
noncomputable def c1238 : VerifiedNonhalting4 := ⟨c1238M,
  GhostNGram.check_neverHalts c1238M c1238S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1238t_closed)⟩
noncomputable def c1239M : Machine 4 := unpackMachine4 21761588457
noncomputable def c1239tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x16b5812cb44000a37b2d1176a800393c015604b2d10ab5812cb44000a0000c3176a800092400000000600a628000180ac8a0000600b6a800393c
noncomputable def c1239tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xabb0009ab15aec0026ac6d59000048d014c000de56d590003795b5640000a0400000032812ad637b2d116b58decb44014c0000a040003d91281
noncomputable def c1239tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22965832516) c1239tll c1239tlr
noncomputable def c1239trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x16b5bd915d9000a01bd868002bd915d90156f645764ab5bd915d901569645764ab5a5915d92aec01beac56bb006fab1000a96457656b5a5915d9
noncomputable def c1239trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5aec37b235d6bb012c8d7016c37b235cabb0dec8d7000037b225c05b012c8d75daa0025928b6a806f64a5daa01bd928abb012c8d7
noncomputable def c1239tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 784502658634) c1239trl c1239trr
noncomputable def c1239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24428083889) c1239tl c1239tr
noncomputable def c1239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x378dec025800240018000), (unpackWindows 12 3 5 0x5aec55d805b2ed52dab6ac96b5956b015602980028000), c1239t⟩
theorem c1239tll_closed : every (GhostNGram.checkLocal c1239M c1239S 2) c1239tll.values = true := by
  decide +kernel
theorem c1239tlr_closed : every (GhostNGram.checkLocal c1239M c1239S 2) c1239tlr.values = true := by
  decide +kernel
theorem c1239tl_closed : every (GhostNGram.checkLocal c1239M c1239S 2) c1239tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22965832516) c1239tll c1239tlr (by decide +kernel) c1239tll_closed c1239tlr_closed
theorem c1239trl_closed : every (GhostNGram.checkLocal c1239M c1239S 2) c1239trl.values = true := by
  decide +kernel
theorem c1239trr_closed : every (GhostNGram.checkLocal c1239M c1239S 2) c1239trr.values = true := by
  decide +kernel
theorem c1239tr_closed : every (GhostNGram.checkLocal c1239M c1239S 2) c1239tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 784502658634) c1239trl c1239trr (by decide +kernel) c1239trl_closed c1239trr_closed
theorem c1239t_closed : every (GhostNGram.checkLocal c1239M c1239S 2) c1239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24428083889) c1239tl c1239tr (by decide +kernel) c1239tl_closed c1239tr_closed
noncomputable def c1239 : VerifiedNonhalting4 := ⟨c1239M,
  GhostNGram.check_neverHalts c1239M c1239S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1239t_closed)⟩
noncomputable def c1240M : Machine 4 := unpackMachine4 23105588457
noncomputable def c1240tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc43ccc300c400f1033c0300c000c33030003c030cc
noncomputable def c1240tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc33c200c0c033f0c3080cc230cf4cf3d303f43cc2
noncomputable def c1240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c1240tl c1240tr
noncomputable def c1240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c1240t⟩
theorem c1240tl_closed : every (GhostNGram.checkLocal c1240M c1240S 2) c1240tl.values = true := by
  decide +kernel
theorem c1240tr_closed : every (GhostNGram.checkLocal c1240M c1240S 2) c1240tr.values = true := by
  decide +kernel
theorem c1240t_closed : every (GhostNGram.checkLocal c1240M c1240S 2) c1240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c1240tl c1240tr (by decide +kernel) c1240tl_closed c1240tr_closed
noncomputable def c1240 : VerifiedNonhalting4 := ⟨c1240M,
  GhostNGram.check_neverHalts c1240M c1240S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1240t_closed)⟩
noncomputable def c1241M : Machine 4 := unpackMachine4 23169588457
noncomputable def c1241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0f43f1cfc40f1c0c7331c3c4ccc3030f0c33c003030c0f303fc0fcc
noncomputable def c1241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333f3c0c33f0c0f3c23f0b30333080c2c3083fd03f70fdcff43c2
noncomputable def c1241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c1241tl c1241tr
noncomputable def c1241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1241t⟩
theorem c1241tl_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241tl.values = true := by
  decide +kernel
theorem c1241tr_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241tr.values = true := by
  decide +kernel
theorem c1241t_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c1241tl c1241tr (by decide +kernel) c1241tl_closed c1241tr_closed
noncomputable def c1241 : VerifiedNonhalting4 := ⟨c1241M,
  GhostNGram.check_neverHalts c1241M c1241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1241t_closed)⟩
noncomputable def c1242M : Machine 4 := unpackMachine4 23233588457
noncomputable def c1242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303dc3c73f1ccc4fccc0c40f13c30ff03030f3000c0c3033c0ccc
noncomputable def c1242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333f3c0c33f0c0f3c23f0b30333080c2c3083fd03f70fdcff43c2
noncomputable def c1242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c1242tl c1242tr
noncomputable def c1242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1242t⟩
theorem c1242tl_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242tl.values = true := by
  decide +kernel
theorem c1242tr_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242tr.values = true := by
  decide +kernel
theorem c1242t_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c1242tl c1242tr (by decide +kernel) c1242tl_closed c1242tr_closed
noncomputable def c1242 : VerifiedNonhalting4 := ⟨c1242M,
  GhostNGram.check_neverHalts c1242M c1242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1242t_closed)⟩
noncomputable def c1243M : Machine 4 := unpackMachine4 23297588457
noncomputable def c1243tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c1243tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdccf40fdc3f73f1ccc40f1c3c703d
noncomputable def c1243tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1243tll c1243tlr
noncomputable def c1243trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf033f08303cc0c3c2030b0c2330b3c2
noncomputable def c1243trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff33f03fc03fc30c3c3cf0c33f
noncomputable def c1243tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c1243trl c1243trr
noncomputable def c1243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1243tl c1243tr
noncomputable def c1243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1243t⟩
theorem c1243tll_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tll.values = true := by
  decide +kernel
theorem c1243tlr_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tlr.values = true := by
  decide +kernel
theorem c1243tl_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1243tll c1243tlr (by decide +kernel) c1243tll_closed c1243tlr_closed
theorem c1243trl_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243trl.values = true := by
  decide +kernel
theorem c1243trr_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243trr.values = true := by
  decide +kernel
theorem c1243tr_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c1243trl c1243trr (by decide +kernel) c1243trl_closed c1243trr_closed
theorem c1243t_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1243tl c1243tr (by decide +kernel) c1243tl_closed c1243tr_closed
noncomputable def c1243 : VerifiedNonhalting4 := ⟨c1243M,
  GhostNGram.check_neverHalts c1243M c1243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1243t_closed)⟩
noncomputable def c1244M : Machine 4 := unpackMachine4 23425588457
noncomputable def c1244tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0c300c73ff0cf3c333f00c0333330cfcc00c30000c33030cf0c330f0
noncomputable def c1244tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c0f3f0330833c20ff08ccfd30ff400f130cc4cf31303f4cffd
noncomputable def c1244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c1244tl c1244tr
noncomputable def c1244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1244t⟩
theorem c1244tl_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244tl.values = true := by
  decide +kernel
theorem c1244tr_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244tr.values = true := by
  decide +kernel
theorem c1244t_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c1244tl c1244tr (by decide +kernel) c1244tl_closed c1244tr_closed
noncomputable def c1244 : VerifiedNonhalting4 := ⟨c1244M,
  GhostNGram.check_neverHalts c1244M c1244S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1244t_closed)⟩
noncomputable def c1245M : Machine 4 := unpackMachine4 23489588457
noncomputable def c1245t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cfc030303c0c03c2033f40cc20cf0800f1300c40c310fcc00030cc0c033300c030c0fd
noncomputable def c1245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c1245t⟩
theorem c1245t_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245t.values = true := by
  decide +kernel
noncomputable def c1245 : VerifiedNonhalting4 := ⟨c1245M,
  GhostNGram.check_neverHalts c1245M c1245S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1245t_closed)⟩
noncomputable def c1246M : Machine 4 := unpackMachine4 23553588457
noncomputable def c1246tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330c4c3310f0333ff00c030c031cf3c33f30cc3c33c30000c33030cccc333f0
noncomputable def c1246tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30303cfc3fc20330833c20000ccffd00008ccfd003c4c0fd30ff40c02
noncomputable def c1246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c1246tl c1246tr
noncomputable def c1246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1246t⟩
theorem c1246tl_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246tl.values = true := by
  decide +kernel
theorem c1246tr_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246tr.values = true := by
  decide +kernel
theorem c1246t_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c1246tl c1246tr (by decide +kernel) c1246tl_closed c1246tr_closed
noncomputable def c1246 : VerifiedNonhalting4 := ⟨c1246M,
  GhostNGram.check_neverHalts c1246M c1246S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1246t_closed)⟩
noncomputable def c1247M : Machine 4 := unpackMachine4 23617588457
noncomputable def c1247tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c1247tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f733d03f73f1ccc40f1c3c703d
noncomputable def c1247tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1247tll c1247tlr
noncomputable def c1247trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c23f08cc2cff40c2c3083c2
noncomputable def c1247trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccff03f0cfcf03300c303cc0c03f
noncomputable def c1247tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c1247trl c1247trr
noncomputable def c1247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1247tl c1247tr
noncomputable def c1247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1247t⟩
theorem c1247tll_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247tll.values = true := by
  decide +kernel
theorem c1247tlr_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247tlr.values = true := by
  decide +kernel
theorem c1247tl_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1247tll c1247tlr (by decide +kernel) c1247tll_closed c1247tlr_closed
theorem c1247trl_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247trl.values = true := by
  decide +kernel
theorem c1247trr_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247trr.values = true := by
  decide +kernel
theorem c1247tr_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c1247trl c1247trr (by decide +kernel) c1247trl_closed c1247trr_closed
theorem c1247t_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1247tl c1247tr (by decide +kernel) c1247tl_closed c1247tr_closed
noncomputable def c1247 : VerifiedNonhalting4 := ⟨c1247M,
  GhostNGram.check_neverHalts c1247M c1247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1247t_closed)⟩
noncomputable def c1248M : Machine 4 := unpackMachine4 23745588457
noncomputable def c1248tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf10ffc0300c300c43cf0000c330300c3c033f0
noncomputable def c1248tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc033303ccc33c200ff40ffd033080fc2
noncomputable def c1248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1248tl c1248tr
noncomputable def c1248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1248t⟩
theorem c1248tl_closed : every (GhostNGram.checkLocal c1248M c1248S 2) c1248tl.values = true := by
  decide +kernel
theorem c1248tr_closed : every (GhostNGram.checkLocal c1248M c1248S 2) c1248tr.values = true := by
  decide +kernel
theorem c1248t_closed : every (GhostNGram.checkLocal c1248M c1248S 2) c1248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1248tl c1248tr (by decide +kernel) c1248tl_closed c1248tr_closed
noncomputable def c1248 : VerifiedNonhalting4 := ⟨c1248M,
  GhostNGram.check_neverHalts c1248M c1248S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1248t_closed)⟩
noncomputable def c1249M : Machine 4 := unpackMachine4 23873588457
noncomputable def c1249t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f03cfc33c2033083cc200ccc00f1303f4300c000c33030300c430c2
noncomputable def c1249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c1249t⟩
theorem c1249t_closed : every (GhostNGram.checkLocal c1249M c1249S 2) c1249t.values = true := by
  decide +kernel
noncomputable def c1249 : VerifiedNonhalting4 := ⟨c1249M,
  GhostNGram.check_neverHalts c1249M c1249S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1249t_closed)⟩
noncomputable def c1250M : Machine 4 := unpackMachine4 24065588457
noncomputable def c1250tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300f4c031003c403f10c03030cc000c33030033c03ccc
noncomputable def c1250tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f0cf08033300cfc0cc233cf4c0fd0c3083cc2
noncomputable def c1250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c1250tl c1250tr
noncomputable def c1250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c1250t⟩
theorem c1250tl_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250tl.values = true := by
  decide +kernel
theorem c1250tr_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250tr.values = true := by
  decide +kernel
theorem c1250t_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c1250tl c1250tr (by decide +kernel) c1250tl_closed c1250tr_closed
noncomputable def c1250 : VerifiedNonhalting4 := ⟨c1250M,
  GhostNGram.check_neverHalts c1250M c1250S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1250t_closed)⟩
noncomputable def c1251M : Machine 4 := unpackMachine4 24129588457
noncomputable def c1251tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30fc40cf1333c400f1cf330c031303c73f0cccc303f0ccc0300030cc0c0300c0cc3330cc
noncomputable def c1251tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf3f30cfc0f3f00ccc33c2ccf08033f0f30b30c203308c0fd30cf4cf3d0c30b3cc2
noncomputable def c1251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c1251tl c1251tr
noncomputable def c1251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1251t⟩
theorem c1251tl_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251tl.values = true := by
  decide +kernel
theorem c1251tr_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251tr.values = true := by
  decide +kernel
theorem c1251t_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c1251tl c1251tr (by decide +kernel) c1251tl_closed c1251tr_closed
noncomputable def c1251 : VerifiedNonhalting4 := ⟨c1251M,
  GhostNGram.check_neverHalts c1251M c1251S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1251t_closed)⟩
noncomputable def c1252M : Machine 4 := unpackMachine4 24193588457
noncomputable def c1252t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc0cc20cf080333300c400f1000c330300c030c0fd
noncomputable def c1252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c1252t⟩
theorem c1252t_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252t.values = true := by
  decide +kernel
noncomputable def c1252 : VerifiedNonhalting4 := ⟨c1252M,
  GhostNGram.check_neverHalts c1252M c1252S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1252t_closed)⟩
noncomputable def c1253M : Machine 4 := unpackMachine4 24257588457
noncomputable def c1253tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c1253tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd03f70fd0ff703d03c70f1cfc733d
noncomputable def c1253tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c1253tll c1253tlr
noncomputable def c1253trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cf3333ccc0f3cf08fc2c308cc20f08333
noncomputable def c1253trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc33f0fcf3f33fcf33f
noncomputable def c1253tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c1253trl c1253trr
noncomputable def c1253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1253tl c1253tr
noncomputable def c1253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1253t⟩
theorem c1253tll_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tll.values = true := by
  decide +kernel
theorem c1253tlr_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tlr.values = true := by
  decide +kernel
theorem c1253tl_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c1253tll c1253tlr (by decide +kernel) c1253tll_closed c1253tlr_closed
theorem c1253trl_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253trl.values = true := by
  decide +kernel
theorem c1253trr_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253trr.values = true := by
  decide +kernel
theorem c1253tr_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c1253trl c1253trr (by decide +kernel) c1253trl_closed c1253trr_closed
theorem c1253t_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1253tl c1253tr (by decide +kernel) c1253tl_closed c1253tr_closed
noncomputable def c1253 : VerifiedNonhalting4 := ⟨c1253M,
  GhostNGram.check_neverHalts c1253M c1253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1253t_closed)⟩
noncomputable def c1254M : Machine 4 := unpackMachine4 24385588457
noncomputable def c1254tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff033c03f0cfc00f000c0c303cc30f0
noncomputable def c1254tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33300ccc33330cc030c0c0c30f0c
noncomputable def c1254tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12) c1254tlll c1254tllr
noncomputable def c1254tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc70310cc7fcc0f333cc3f30031
noncomputable def c1254tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf403dc0f4ff1c3c43f1cfc7ff1
noncomputable def c1254tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1254tlrl c1254tlrr
noncomputable def c1254tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c1254tll c1254tlr
noncomputable def c1254trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c2c308cc2f30b3fd03f70fd0ff40c2
noncomputable def c1254trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30ff03030f3033f0bfc20c0cf03
noncomputable def c1254trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1254trll c1254trlr
noncomputable def c1254trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc33fccfcfc3f30c3c3cf0ffc3
noncomputable def c1254trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c1254trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16191) c1254trrl c1254trrr
noncomputable def c1254tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c1254trl c1254trr
noncomputable def c1254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c1254tl c1254tr
noncomputable def c1254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1254t⟩
theorem c1254tlll_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254tlll.values = true := by
  decide +kernel
theorem c1254tllr_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254tllr.values = true := by
  decide +kernel
theorem c1254tll_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12) c1254tlll c1254tllr (by decide +kernel) c1254tlll_closed c1254tllr_closed
theorem c1254tlrl_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254tlrl.values = true := by
  decide +kernel
theorem c1254tlrr_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254tlrr.values = true := by
  decide +kernel
theorem c1254tlr_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1254tlrl c1254tlrr (by decide +kernel) c1254tlrl_closed c1254tlrr_closed
theorem c1254tl_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c1254tll c1254tlr (by decide +kernel) c1254tll_closed c1254tlr_closed
theorem c1254trll_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254trll.values = true := by
  decide +kernel
theorem c1254trlr_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254trlr.values = true := by
  decide +kernel
theorem c1254trl_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1254trll c1254trlr (by decide +kernel) c1254trll_closed c1254trlr_closed
theorem c1254trrl_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254trrl.values = true := by
  decide +kernel
theorem c1254trrr_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254trrr.values = true := by
  decide +kernel
theorem c1254trr_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16191) c1254trrl c1254trrr (by decide +kernel) c1254trrl_closed c1254trrr_closed
theorem c1254tr_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c1254trl c1254trr (by decide +kernel) c1254trl_closed c1254trr_closed
theorem c1254t_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c1254tl c1254tr (by decide +kernel) c1254tl_closed c1254tr_closed
noncomputable def c1254 : VerifiedNonhalting4 := ⟨c1254M,
  GhostNGram.check_neverHalts c1254M c1254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1254t_closed)⟩
noncomputable def c1255M : Machine 4 := unpackMachine4 24449588457
noncomputable def c1255tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c1255tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf403dc0f43f1ccc40f1c3c73f1
noncomputable def c1255tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1255tll c1255tlr
noncomputable def c1255trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c2c308cc20f0b3fd03f70fd0ff40c2
noncomputable def c1255trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccfccc30cfc0c30c0f3033c0f0c3
noncomputable def c1255tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1255trl c1255trr
noncomputable def c1255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c1255tl c1255tr
noncomputable def c1255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1255t⟩
theorem c1255tll_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255tll.values = true := by
  decide +kernel
theorem c1255tlr_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255tlr.values = true := by
  decide +kernel
theorem c1255tl_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1255tll c1255tlr (by decide +kernel) c1255tll_closed c1255tlr_closed
theorem c1255trl_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255trl.values = true := by
  decide +kernel
theorem c1255trr_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255trr.values = true := by
  decide +kernel
theorem c1255tr_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1255trl c1255trr (by decide +kernel) c1255trl_closed c1255trr_closed
theorem c1255t_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c1255tl c1255tr (by decide +kernel) c1255tl_closed c1255tr_closed
noncomputable def c1255 : VerifiedNonhalting4 := ⟨c1255M,
  GhostNGram.check_neverHalts c1255M c1255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1255t_closed)⟩
noncomputable def c1256M : Machine 4 := unpackMachine4 24577588457
noncomputable def c1256tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c1256tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdccf40fdc3f73f1ccc40f1c3c703d
noncomputable def c1256tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1256tll c1256tlr
noncomputable def c1256trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c3cc0cf03030cfc233083c2cf08303
noncomputable def c1256trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff33f03ff03f0f0f3c300fc33f
noncomputable def c1256tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c1256trl c1256trr
noncomputable def c1256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1256tl c1256tr
noncomputable def c1256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1256t⟩
theorem c1256tll_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256tll.values = true := by
  decide +kernel
theorem c1256tlr_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256tlr.values = true := by
  decide +kernel
theorem c1256tl_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1256tll c1256tlr (by decide +kernel) c1256tll_closed c1256tlr_closed
theorem c1256trl_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256trl.values = true := by
  decide +kernel
theorem c1256trr_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256trr.values = true := by
  decide +kernel
theorem c1256tr_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c1256trl c1256trr (by decide +kernel) c1256trl_closed c1256trr_closed
theorem c1256t_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1256tl c1256tr (by decide +kernel) c1256tl_closed c1256tr_closed
noncomputable def c1256 : VerifiedNonhalting4 := ⟨c1256M,
  GhostNGram.check_neverHalts c1256M c1256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1256t_closed)⟩
noncomputable def c1257M : Machine 4 := unpackMachine4 24705588457
noncomputable def c1257tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xa8d8e6ce54443639b395110d816ce54df32000ed30a8d816ce54843605b3950002800040c000aca99033362800018000000000600a8280001800000ca986037cc8000b2c
noncomputable def c1257tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe66c000e6540542d95d990001530ca0799b000058d0150000e6540540000281e66c0000a0510832ae86c0150caba1b0a8832ae86c8420caba1b00000003281
noncomputable def c1257tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2271381737044) c1257tll c1257tlr
noncomputable def c1257trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa01cd88b7cc800b65a2a2136576e51084d95db9842136576e4a882d95db94420b6576e51be0073cb146f8002f2c61be000bcb186f801cf2c61082d95db9
noncomputable def c1257trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x44373655dce10dcd957734436b655dce10dad957732a373655dcd1be0e6cae786f839b2b9d1be016cae700013654c0c0000e6ca9786f805b2b9ca8dad95773
noncomputable def c1257tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3834466743898) c1257trl c1257trr
noncomputable def c1257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22629932441) c1257tl c1257tr
noncomputable def c1257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4d955b2a01cc736016c0016ca980018000), (unpackWindows 13 3 5 0x437c46f9086d10d951bdf33ccda10822102a2002a00028000), c1257t⟩
theorem c1257tll_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257tll.values = true := by
  decide +kernel
theorem c1257tlr_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257tlr.values = true := by
  decide +kernel
theorem c1257tl_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2271381737044) c1257tll c1257tlr (by decide +kernel) c1257tll_closed c1257tlr_closed
theorem c1257trl_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257trl.values = true := by
  decide +kernel
theorem c1257trr_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257trr.values = true := by
  decide +kernel
theorem c1257tr_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3834466743898) c1257trl c1257trr (by decide +kernel) c1257trl_closed c1257trr_closed
theorem c1257t_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22629932441) c1257tl c1257tr (by decide +kernel) c1257tl_closed c1257tr_closed
noncomputable def c1257 : VerifiedNonhalting4 := ⟨c1257M,
  GhostNGram.check_neverHalts c1257M c1257S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1257t_closed)⟩
noncomputable def c1258M : Machine 4 := unpackMachine4 24769588457
noncomputable def c1258tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3310c030c031030c430f0000c330300fcc03cf0
noncomputable def c1258tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f03f080f030330c03c2303f40cfd00ff433c2
noncomputable def c1258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1258tl c1258tr
noncomputable def c1258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1258t⟩
theorem c1258tl_closed : every (GhostNGram.checkLocal c1258M c1258S 2) c1258tl.values = true := by
  decide +kernel
theorem c1258tr_closed : every (GhostNGram.checkLocal c1258M c1258S 2) c1258tr.values = true := by
  decide +kernel
theorem c1258t_closed : every (GhostNGram.checkLocal c1258M c1258S 2) c1258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1258tl c1258tr (by decide +kernel) c1258tl_closed c1258tr_closed
noncomputable def c1258 : VerifiedNonhalting4 := ⟨c1258M,
  GhostNGram.check_neverHalts c1258M c1258S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1258t_closed)⟩
noncomputable def c1259M : Machine 4 := unpackMachine4 24833588457
noncomputable def c1259tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330c4c3310f0333ff00c030c031cf3c33f30cc3c33c30000c33030cccc333f0
noncomputable def c1259tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc303cfc00030cf083fc20300ccffd00008ccfd003c4c0fd30ff40302
noncomputable def c1259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c1259tl c1259tr
noncomputable def c1259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1259t⟩
theorem c1259tl_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259tl.values = true := by
  decide +kernel
theorem c1259tr_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259tr.values = true := by
  decide +kernel
theorem c1259t_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c1259tl c1259tr (by decide +kernel) c1259tl_closed c1259tr_closed
noncomputable def c1259 : VerifiedNonhalting4 := ⟨c1259M,
  GhostNGram.check_neverHalts c1259M c1259S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1259t_closed)⟩
noncomputable def c1260M : Machine 4 := unpackMachine4 24897588457
noncomputable def c1260tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c1260tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f733d03f73f1ccc40f1c3c703d
noncomputable def c1260tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1260tll c1260tlr
noncomputable def c1260trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303000f003300f3c2cff4cc20f08fc2
noncomputable def c1260trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccff03f0cfccc33c0c0c3c30c03f
noncomputable def c1260tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13059) c1260trl c1260trr
noncomputable def c1260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1260tl c1260tr
noncomputable def c1260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1260t⟩
theorem c1260tll_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tll.values = true := by
  decide +kernel
theorem c1260tlr_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tlr.values = true := by
  decide +kernel
theorem c1260tl_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1260tll c1260tlr (by decide +kernel) c1260tll_closed c1260tlr_closed
theorem c1260trl_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260trl.values = true := by
  decide +kernel
theorem c1260trr_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260trr.values = true := by
  decide +kernel
theorem c1260tr_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13059) c1260trl c1260trr (by decide +kernel) c1260trl_closed c1260trr_closed
theorem c1260t_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1260tl c1260tr (by decide +kernel) c1260tl_closed c1260tr_closed
noncomputable def c1260 : VerifiedNonhalting4 := ⟨c1260M,
  GhostNGram.check_neverHalts c1260M c1260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1260t_closed)⟩
noncomputable def c1261M : Machine 4 := unpackMachine4 25025588457
noncomputable def c1261tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33330cc3fc303f0ccfc33ff0c3cc30330cccc30300c000c33030cc033f30c
noncomputable def c1261tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfff30c031cff33f3cc0ff30ffccccf33fccc0cf333cccfc3303ccc3f330f3cc
noncomputable def c1261tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61644) c1261tlll c1261tllr
noncomputable def c1261tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33cf7cf3d30cf4c03df00f7c33d33fc4c3f1f0fc4ccf1303c7c0f1f33c7cff1
noncomputable def c1261tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf308fcc2fc30b30c23c3083cc2f3ff7c3fd33ff7ccfdf03f4ccfd30ff430c2
noncomputable def c1261tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1261tlrl c1261tlrr
noncomputable def c1261tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1261tll c1261tlr
noncomputable def c1261trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff3cc03f3cf3cc0cf30f3ccfcf33ff083fc2cff08f3c20cf0b33c2fcf0bffc2
noncomputable def c1261trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcccfcf33ff0cfc033f30cfc333f3ffcc3ff3cffcff3f3ccfccf3f303fcffff3
noncomputable def c1261trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c1261trll c1261trlr
noncomputable def c1261trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3fffcff0f3fcccfff33ff3cffffcff3f3f3fcffcf3f03cfccf3f0fcfc0cff
noncomputable def c1261trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffffffffc3fff33fffcfffcfffcf3fffcffc33ff30fffc3ffccffc0fff
noncomputable def c1261trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1023) c1261trrl c1261trrr
noncomputable def c1261tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258879) c1261trl c1261trr
noncomputable def c1261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261314) c1261tl c1261tr
noncomputable def c1261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 7 3 2 0x3f3f30fc300), c1261t⟩
theorem c1261tlll_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261tlll.values = true := by
  decide +kernel
theorem c1261tllr_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261tllr.values = true := by
  decide +kernel
theorem c1261tll_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61644) c1261tlll c1261tllr (by decide +kernel) c1261tlll_closed c1261tllr_closed
theorem c1261tlrl_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261tlrl.values = true := by
  decide +kernel
theorem c1261tlrr_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261tlrr.values = true := by
  decide +kernel
theorem c1261tlr_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1261tlrl c1261tlrr (by decide +kernel) c1261tlrl_closed c1261tlrr_closed
theorem c1261tl_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1261tll c1261tlr (by decide +kernel) c1261tll_closed c1261tlr_closed
theorem c1261trll_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261trll.values = true := by
  decide +kernel
theorem c1261trlr_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261trlr.values = true := by
  decide +kernel
theorem c1261trl_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c1261trll c1261trlr (by decide +kernel) c1261trll_closed c1261trlr_closed
theorem c1261trrl_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261trrl.values = true := by
  decide +kernel
theorem c1261trrr_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261trrr.values = true := by
  decide +kernel
theorem c1261trr_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1023) c1261trrl c1261trrr (by decide +kernel) c1261trrl_closed c1261trrr_closed
theorem c1261tr_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258879) c1261trl c1261trr (by decide +kernel) c1261trl_closed c1261trr_closed
theorem c1261t_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261314) c1261tl c1261tr (by decide +kernel) c1261tl_closed c1261tr_closed
noncomputable def c1261 : VerifiedNonhalting4 := ⟨c1261M,
  GhostNGram.check_neverHalts c1261M c1261S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1261t_closed)⟩
noncomputable def c1262M : Machine 4 := unpackMachine4 25217588457
noncomputable def c1262tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf1c3c70313330fccccc4ff03030f3000c0c3033c0f0c
noncomputable def c1262tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0bfc2f3083c2cf083fdcff40fdc0f733dc3f4cc2
noncomputable def c1262tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1262tll c1262tlr
noncomputable def c1262trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffccc3f0fcf3f33fcf0f333cff33ccccf3303cfcf3
noncomputable def c1262trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffc0ffc3fcf3f0cff33ffcfccff
noncomputable def c1262tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c1262trl c1262trr
noncomputable def c1262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c1262tl c1262tr
noncomputable def c1262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1262t⟩
theorem c1262tll_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262tll.values = true := by
  decide +kernel
theorem c1262tlr_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262tlr.values = true := by
  decide +kernel
theorem c1262tl_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1262tll c1262tlr (by decide +kernel) c1262tll_closed c1262tlr_closed
theorem c1262trl_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262trl.values = true := by
  decide +kernel
theorem c1262trr_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262trr.values = true := by
  decide +kernel
theorem c1262tr_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c1262trl c1262trr (by decide +kernel) c1262trl_closed c1262trr_closed
theorem c1262t_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c1262tl c1262tr (by decide +kernel) c1262tl_closed c1262tr_closed
noncomputable def c1262 : VerifiedNonhalting4 := ⟨c1262M,
  GhostNGram.check_neverHalts c1262M c1262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1262t_closed)⟩
noncomputable def c1263M : Machine 4 := unpackMachine4 25345588457
noncomputable def c1263t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf303cfcccfd03fc4c0fd0cf0833cc300c403f0000c330300c03000f1
noncomputable def c1263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c1263t⟩
theorem c1263t_closed : every (GhostNGram.checkLocal c1263M c1263S 2) c1263t.values = true := by
  decide +kernel
noncomputable def c1263 : VerifiedNonhalting4 := ⟨c1263M,
  GhostNGram.check_neverHalts c1263M c1263S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1263t_closed)⟩
noncomputable def c1264M : Machine 4 := unpackMachine4 25409588457
noncomputable def c1264tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03d300c400f100fc430cc000c330300c0303ccc
noncomputable def c1264tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc0cf300cfc3cc233cf4c0fd0c30833c2
noncomputable def c1264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c1264tl c1264tr
noncomputable def c1264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c1264t⟩
theorem c1264tl_closed : every (GhostNGram.checkLocal c1264M c1264S 2) c1264tl.values = true := by
  decide +kernel
theorem c1264tr_closed : every (GhostNGram.checkLocal c1264M c1264S 2) c1264tr.values = true := by
  decide +kernel
theorem c1264t_closed : every (GhostNGram.checkLocal c1264M c1264S 2) c1264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c1264tl c1264tr (by decide +kernel) c1264tl_closed c1264tr_closed
noncomputable def c1264 : VerifiedNonhalting4 := ⟨c1264M,
  GhostNGram.check_neverHalts c1264M c1264S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1264t_closed)⟩
noncomputable def c1265M : Machine 4 := unpackMachine4 25473588457
noncomputable def c1265t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf303cfc033300f0833c203ccc00f1303f4300c000c33030300c40cc2
noncomputable def c1265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c1265t⟩
theorem c1265t_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265t.values = true := by
  decide +kernel
noncomputable def c1265 : VerifiedNonhalting4 := ⟨c1265M,
  GhostNGram.check_neverHalts c1265M c1265S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1265t_closed)⟩
noncomputable def c1266M : Machine 4 := unpackMachine4 25537588457
noncomputable def c1266tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c1266tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdccf40fdc3f73f1ccc40f1c3c703d
noncomputable def c1266tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1266tll c1266tlr
noncomputable def c1266trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3ccccf3303ccfc233083c2cf08333
noncomputable def c1266trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc33f0fcf3f33fcf33f
noncomputable def c1266tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c1266trl c1266trr
noncomputable def c1266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1266tl c1266tr
noncomputable def c1266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1266t⟩
theorem c1266tll_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266tll.values = true := by
  decide +kernel
theorem c1266tlr_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266tlr.values = true := by
  decide +kernel
theorem c1266tl_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1266tll c1266tlr (by decide +kernel) c1266tll_closed c1266tlr_closed
theorem c1266trl_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266trl.values = true := by
  decide +kernel
theorem c1266trr_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266trr.values = true := by
  decide +kernel
theorem c1266tr_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c1266trl c1266trr (by decide +kernel) c1266trl_closed c1266trr_closed
theorem c1266t_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1266tl c1266tr (by decide +kernel) c1266tl_closed c1266tr_closed
noncomputable def c1266 : VerifiedNonhalting4 := ⟨c1266M,
  GhostNGram.check_neverHalts c1266M c1266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1266t_closed)⟩
noncomputable def c1267M : Machine 4 := unpackMachine4 1908457
noncomputable def c1267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1f33303103c7c0c00c0c303030ccc
noncomputable def c1267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcb3f23fcbcf203f70fd33c83f2
noncomputable def c1267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1267tl c1267tr
noncomputable def c1267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1267t⟩
theorem c1267tl_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267tl.values = true := by
  decide +kernel
theorem c1267tr_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267tr.values = true := by
  decide +kernel
theorem c1267t_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1267tl c1267tr (by decide +kernel) c1267tl_closed c1267tr_closed
noncomputable def c1267 : VerifiedNonhalting4 := ⟨c1267M,
  GhostNGram.check_neverHalts c1267M c1267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1267t_closed)⟩
noncomputable def c1268M : Machine 4 := unpackMachine4 1310868457
noncomputable def c1268t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ce03c3cf0fd03fc4c0fd0cfc833cc300c403f0000c330300c03000f1
noncomputable def c1268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1268t⟩
theorem c1268t_closed : every (GhostNGram.checkLocal c1268M c1268S 2) c1268t.values = true := by
  decide +kernel
noncomputable def c1268 : VerifiedNonhalting4 := ⟨c1268M,
  GhostNGram.check_neverHalts c1268M c1268S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1268t_closed)⟩
noncomputable def c1269M : Machine 4 := unpackMachine4 2590868457
noncomputable def c1269tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300f400f100fc430cc000c330300c030c031
noncomputable def c1269tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c33ce00c3c33f2303f4f0fd0c3c830ce
noncomputable def c1269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c1269tl c1269tr
noncomputable def c1269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1269t⟩
theorem c1269tl_closed : every (GhostNGram.checkLocal c1269M c1269S 2) c1269tl.values = true := by
  decide +kernel
theorem c1269tr_closed : every (GhostNGram.checkLocal c1269M c1269S 2) c1269tr.values = true := by
  decide +kernel
theorem c1269t_closed : every (GhostNGram.checkLocal c1269M c1269S 2) c1269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c1269tl c1269tr (by decide +kernel) c1269tl_closed c1269tr_closed
noncomputable def c1269 : VerifiedNonhalting4 := ⟨c1269M,
  GhostNGram.check_neverHalts c1269M c1269S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1269t_closed)⟩
noncomputable def c1270M : Machine 4 := unpackMachine4 7710868457
noncomputable def c1270tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330c4cf310c0303c0c300c73f30ccfc00c30000c33030cf0c33ff0
noncomputable def c1270tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff380f0f0cfc83ff20cf38f3fd33ff4ccfd303f4f0fd3f3f4fffd
noncomputable def c1270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1270tl c1270tr
noncomputable def c1270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1270t⟩
theorem c1270tl_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270tl.values = true := by
  decide +kernel
theorem c1270tr_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270tr.values = true := by
  decide +kernel
theorem c1270t_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1270tl c1270tr (by decide +kernel) c1270tl_closed c1270tr_closed
noncomputable def c1270 : VerifiedNonhalting4 := ⟨c1270M,
  GhostNGram.check_neverHalts c1270M c1270S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1270t_closed)⟩
noncomputable def c1271M : Machine 4 := unpackMachine4 15390868457
noncomputable def c1271tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1fc330c031f00c7f00c000c330300c030f0cc
noncomputable def c1271tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03f7f03d303f7f3f1fc3c433f13cfc7c03d
noncomputable def c1271tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c1271tll c1271tlr
noncomputable def c1271trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cefcfc8f0cefc33833f2fc3f4f0f2fc3c8f3f2
noncomputable def c1271trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcfc3f3f3fcfff33ffcf38333f3ccfc0f3f
noncomputable def c1271tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c1271trl c1271trr
noncomputable def c1271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c1271tl c1271tr
noncomputable def c1271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c1271t⟩
theorem c1271tll_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271tll.values = true := by
  decide +kernel
theorem c1271tlr_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271tlr.values = true := by
  decide +kernel
theorem c1271tl_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c1271tll c1271tlr (by decide +kernel) c1271tll_closed c1271tlr_closed
theorem c1271trl_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271trl.values = true := by
  decide +kernel
theorem c1271trr_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271trr.values = true := by
  decide +kernel
theorem c1271tr_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c1271trl c1271trr (by decide +kernel) c1271trl_closed c1271trr_closed
theorem c1271t_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c1271tl c1271tr (by decide +kernel) c1271tl_closed c1271tr_closed
noncomputable def c1271 : VerifiedNonhalting4 := ⟨c1271M,
  GhostNGram.check_neverHalts c1271M c1271S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1271t_closed)⟩
noncomputable def c1272M : Machine 4 := unpackMachine4 16670868457
noncomputable def c1272t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfcf0fd0cfc833ce300c400f1000c330300c030c0fd
noncomputable def c1272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1272t⟩
theorem c1272t_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272t.values = true := by
  decide +kernel
noncomputable def c1272 : VerifiedNonhalting4 := ⟨c1272M,
  GhostNGram.check_neverHalts c1272M c1272S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1272t_closed)⟩
noncomputable def c1273M : Machine 4 := unpackMachine4 20510868457
noncomputable def c1273tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33d3ccf4c03d003c403f13c0f430cc0f3300cf0000c330300c030c031
noncomputable def c1273tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc0f3f0c3383cce0cf3830f20f3c8f0fd3fcf4c0fd3f3f433f2
noncomputable def c1273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c1273tl c1273tr
noncomputable def c1273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c1273t⟩
theorem c1273tl_closed : every (GhostNGram.checkLocal c1273M c1273S 2) c1273tl.values = true := by
  decide +kernel
theorem c1273tr_closed : every (GhostNGram.checkLocal c1273M c1273S 2) c1273tr.values = true := by
  decide +kernel
theorem c1273t_closed : every (GhostNGram.checkLocal c1273M c1273S 2) c1273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c1273tl c1273tr (by decide +kernel) c1273tl_closed c1273tr_closed
noncomputable def c1273 : VerifiedNonhalting4 := ⟨c1273M,
  GhostNGram.check_neverHalts c1273M c1273S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1273t_closed)⟩
noncomputable def c1274M : Machine 4 := unpackMachine4 21790868457
noncomputable def c1274tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x16b58eb6d442eb200025500558eb6d445ad60adb5100028eb6d442ad63adb51000282b6d4401560adb513322800018000000000600a628000180000a0000c30ab582b6d44
noncomputable def c1274tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15a000eaf75968003abd014c000de575990003795d65a0002a94000000328100015b44a0405300002812eb2000e5517ac8003954d6640000a07599000048d
noncomputable def c1274tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1626853083476) c1274tll c1274tlr
noncomputable def c1274trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x17ac8015b36000a01d6cd8002806f69a2ad75b457a56b5d6d15e92eb20056cd96bd0075cd9000b5b457a405d0075cd92af400573656bd0015cd92af401d7364055d6d15e9
noncomputable def c1274trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2af43ada39d6bd0eb68e72af40ada39d6bd02b68e701743ada39d7ac806f6ca00003ada25d7ac80096ca5eb201d6cd8bac80096ca2eb201bdb2805d02b68e7
noncomputable def c1274tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 802219842358) c1274trl c1274trr
noncomputable def c1274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24964586713) c1274tl c1274tr
noncomputable def c1274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x75b02b600ea00540018000), (unpackWindows 12 3 5 0x5af455e805d2f592eb3acc96b5956b015602980028000), c1274t⟩
theorem c1274tll_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274tll.values = true := by
  decide +kernel
theorem c1274tlr_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274tlr.values = true := by
  decide +kernel
theorem c1274tl_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1626853083476) c1274tll c1274tlr (by decide +kernel) c1274tll_closed c1274tlr_closed
theorem c1274trl_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274trl.values = true := by
  decide +kernel
theorem c1274trr_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274trr.values = true := by
  decide +kernel
theorem c1274tr_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 802219842358) c1274trl c1274trr (by decide +kernel) c1274trl_closed c1274trr_closed
theorem c1274t_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24964586713) c1274tl c1274tr (by decide +kernel) c1274tl_closed c1274tr_closed
noncomputable def c1274 : VerifiedNonhalting4 := ⟨c1274M,
  GhostNGram.check_neverHalts c1274M c1274S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1274t_closed)⟩
noncomputable def c1275M : Machine 4 := unpackMachine4 14142868457
noncomputable def c1275t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fe03ffcc0fd3c3f433f20cf30c031000c330300c03000f1
noncomputable def c1275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1275t⟩
theorem c1275t_closed : every (GhostNGram.checkLocal c1275M c1275S 2) c1275t.values = true := by
  decide +kernel
noncomputable def c1275 : VerifiedNonhalting4 := ⟨c1275M,
  GhostNGram.check_neverHalts c1275M c1275S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1275t_closed)⟩
noncomputable def c1276M : Machine 4 := unpackMachine4 16702868457
noncomputable def c1276t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffcf0fd0cfc833fe300c400f1000c330300c030c0fd
noncomputable def c1276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1276t⟩
theorem c1276t_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276t.values = true := by
  decide +kernel
noncomputable def c1276 : VerifiedNonhalting4 := ⟨c1276M,
  GhostNGram.check_neverHalts c1276M c1276S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1276t_closed)⟩
noncomputable def c1277M : Machine 4 := unpackMachine4 20542868457
noncomputable def c1277tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f4c031003c40ff10c03033cc000c3303003fc03fcc
noncomputable def c1277tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff0ffc833fe0fff8fffd30ff4f3fd33ff433f2
noncomputable def c1277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c1277tl c1277tr
noncomputable def c1277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1277t⟩
theorem c1277tl_closed : every (GhostNGram.checkLocal c1277M c1277S 2) c1277tl.values = true := by
  decide +kernel
theorem c1277tr_closed : every (GhostNGram.checkLocal c1277M c1277S 2) c1277tr.values = true := by
  decide +kernel
theorem c1277t_closed : every (GhostNGram.checkLocal c1277M c1277S 2) c1277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c1277tl c1277tr (by decide +kernel) c1277tl_closed c1277tr_closed
noncomputable def c1277 : VerifiedNonhalting4 := ⟨c1277M,
  GhostNGram.check_neverHalts c1277M c1277S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1277t_closed)⟩
noncomputable def c1278M : Machine 4 := unpackMachine4 21822868457
noncomputable def c1278tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fd300c400f103fc433cc000c330300c0303fcc
noncomputable def c1278tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff0ffc833fe0fff8fffd30ff4f3fd33ff433f2
noncomputable def c1278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c1278tl c1278tr
noncomputable def c1278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1278t⟩
theorem c1278tl_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278tl.values = true := by
  decide +kernel
theorem c1278tr_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278tr.values = true := by
  decide +kernel
theorem c1278t_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c1278tl c1278tr (by decide +kernel) c1278tl_closed c1278tr_closed
noncomputable def c1278 : VerifiedNonhalting4 := ⟨c1278M,
  GhostNGram.check_neverHalts c1278M c1278S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1278t_closed)⟩
noncomputable def c1279M : Machine 4 := unpackMachine4 1295028457
noncomputable def c1279t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f333bcce3fc83f2cfcbff203f40f1c3c4c0c00c0c30c0c70fd
noncomputable def c1279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1279t⟩
theorem c1279t_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279t.values = true := by
  decide +kernel
noncomputable def c1279 : VerifiedNonhalting4 := ⟨c1279M,
  GhostNGram.check_neverHalts c1279M c1279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1279t_closed)⟩
noncomputable def c1280M : Machine 4 := unpackMachine4 2575028457
noncomputable def c1280t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03cccef338ff20fcb3f2ffc80fd03c70f100c403030c0c0cc0c70fd
noncomputable def c1280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1280t⟩
theorem c1280t_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280t.values = true := by
  decide +kernel
noncomputable def c1280 : VerifiedNonhalting4 := ⟨c1280M,
  GhostNGram.check_neverHalts c1280M c1280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1280t_closed)⟩
noncomputable def c1281M : Machine 4 := unpackMachine4 3855028457
noncomputable def c1281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3c40fdc3f703100c0c3030300f1
noncomputable def c1281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cccef338ff2f0c83f2cfcbff2
noncomputable def c1281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1281tl c1281tr
noncomputable def c1281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1281t⟩
theorem c1281tl_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281tl.values = true := by
  decide +kernel
theorem c1281tr_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281tr.values = true := by
  decide +kernel
theorem c1281t_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1281tl c1281tr (by decide +kernel) c1281tl_closed c1281tr_closed
noncomputable def c1281 : VerifiedNonhalting4 := ⟨c1281M,
  GhostNGram.check_neverHalts c1281M c1281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1281t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part144
