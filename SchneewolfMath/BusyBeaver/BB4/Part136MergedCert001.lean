import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part136
noncomputable def c1215M : Machine 4 := unpackMachine4 830755217
noncomputable def c1215tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300fbf00d0cc3403320c307300d000c3300100304f00d
noncomputable def c1215tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3cc3ccf0f3fc3ccc0f300cf8c033f00cc30f3
noncomputable def c1215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245822) c1215tl c1215tr
noncomputable def c1215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1215t⟩
theorem c1215tl_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tl.values = true := by
  decide +kernel
theorem c1215tr_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tr.values = true := by
  decide +kernel
theorem c1215t_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245822) c1215tl c1215tr (by decide +kernel) c1215tl_closed c1215tr_closed
noncomputable def c1215 : VerifiedNonhalting4 := ⟨c1215M,
  GhostNGram.check_neverHalts c1215M c1215S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1215t_closed)⟩
noncomputable def c1216M : Machine 4 := unpackMachine4 830811277
noncomputable def c1216tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf400c10c307f03dfc030f0cc000c3f0303c3c33001
noncomputable def c1216tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf300cf8f0f3fc3cc0332fc3f433fdf00cbc03e
noncomputable def c1216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c1216tl c1216tr
noncomputable def c1216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c1216t⟩
theorem c1216tl_closed : every (GhostNGram.checkLocal c1216M c1216S 2) c1216tl.values = true := by
  decide +kernel
theorem c1216tr_closed : every (GhostNGram.checkLocal c1216M c1216S 2) c1216tr.values = true := by
  decide +kernel
theorem c1216t_closed : every (GhostNGram.checkLocal c1216M c1216S 2) c1216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c1216tl c1216tr (by decide +kernel) c1216tl_closed c1216tr_closed
noncomputable def c1216 : VerifiedNonhalting4 := ⟨c1216M,
  GhostNGram.check_neverHalts c1216M c1216S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1216t_closed)⟩
noncomputable def c1217M : Machine 4 := unpackMachine4 830811337
noncomputable def c1217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0c3033c0c3c33cf000c3c30fcc000c
noncomputable def c1217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33ff43320cf8f3d0304cc130f4cfd
noncomputable def c1217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c1217tl c1217tr
noncomputable def c1217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1217t⟩
theorem c1217tl_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217tl.values = true := by
  decide +kernel
theorem c1217tr_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217tr.values = true := by
  decide +kernel
theorem c1217t_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c1217tl c1217tr (by decide +kernel) c1217tl_closed c1217tr_closed
noncomputable def c1217 : VerifiedNonhalting4 := ⟨c1217M,
  GhostNGram.check_neverHalts c1217M c1217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1217t_closed)⟩
noncomputable def c1218M : Machine 4 := unpackMachine4 830811537
noncomputable def c1218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff0ffcfcf0cfcf3f03f0ffc3f3000c3c30f3c3c3c
noncomputable def c1218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33e03cccfd3ff43323f04c3d0304cc10f04f3d
noncomputable def c1218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1218tl c1218tr
noncomputable def c1218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1218t⟩
theorem c1218tl_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218tl.values = true := by
  decide +kernel
theorem c1218tr_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218tr.values = true := by
  decide +kernel
theorem c1218t_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1218tl c1218tr (by decide +kernel) c1218tl_closed c1218tr_closed
noncomputable def c1218 : VerifiedNonhalting4 := ⟨c1218M,
  GhostNGram.check_neverHalts c1218M c1218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1218t_closed)⟩
noncomputable def c1219M : Machine 4 := unpackMachine4 8510819217
noncomputable def c1219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf3cf80f330f8f3d0cc833ef3040c13307c0100c0330fc04c3d
noncomputable def c1219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1219t⟩
theorem c1219t_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219t.values = true := by
  decide +kernel
noncomputable def c1219 : VerifiedNonhalting4 := ⟨c1219M,
  GhostNGram.check_neverHalts c1219M c1219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1219t_closed)⟩
noncomputable def c1220M : Machine 4 := unpackMachine4 21310819217
noncomputable def c1220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc13307cc10f07f0100c03f0f0040c1
noncomputable def c1220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf3e03ccc3e30f4f3d0cc833e
noncomputable def c1220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1220tl c1220tr
noncomputable def c1220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1220t⟩
theorem c1220tl_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220tl.values = true := by
  decide +kernel
theorem c1220tr_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220tr.values = true := by
  decide +kernel
theorem c1220t_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1220tl c1220tr (by decide +kernel) c1220tl_closed c1220tr_closed
noncomputable def c1220 : VerifiedNonhalting4 := ⟨c1220M,
  GhostNGram.check_neverHalts c1220M c1220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1220t_closed)⟩
noncomputable def c1221M : Machine 4 := unpackMachine4 830851437
noncomputable def c1221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfc0ff00fc3cf3f3c33f3ff030f3f3000c3c30f3c3c3c
noncomputable def c1221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33e03cfffdf3f4ffd0cc8c3d3cf4cc1fff00c13f04cfd
noncomputable def c1221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1221tl c1221tr
noncomputable def c1221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1221t⟩
theorem c1221tl_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221tl.values = true := by
  decide +kernel
theorem c1221tr_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221tr.values = true := by
  decide +kernel
theorem c1221t_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1221tl c1221tr (by decide +kernel) c1221tl_closed c1221tr_closed
noncomputable def c1221 : VerifiedNonhalting4 := ⟨c1221M,
  GhostNGram.check_neverHalts c1221M c1221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1221t_closed)⟩
noncomputable def c1222M : Machine 4 := unpackMachine4 2174723257
noncomputable def c1222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3043013c0400100c000c0c30c01
noncomputable def c1222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf3e03ccc3e00c833200f833e
noncomputable def c1222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1222tl c1222tr
noncomputable def c1222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1222t⟩
theorem c1222tl_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222tl.values = true := by
  decide +kernel
theorem c1222tr_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222tr.values = true := by
  decide +kernel
theorem c1222t_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1222tl c1222tr (by decide +kernel) c1222tl_closed c1222tr_closed
noncomputable def c1222 : VerifiedNonhalting4 := ⟨c1222M,
  GhostNGram.check_neverHalts c1222M c1222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1222t_closed)⟩
noncomputable def c1223M : Machine 4 := unpackMachine4 2174723297
noncomputable def c1223t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333c0cf30033c003300cf8333e003cc03320c30430323c004003000030030c00304303e
noncomputable def c1223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c1223t⟩
theorem c1223t_closed : every (GhostNGram.checkLocal c1223M c1223S 2) c1223t.values = true := by
  decide +kernel
noncomputable def c1223 : VerifiedNonhalting4 := ⟨c1223M,
  GhostNGram.check_neverHalts c1223M c1223S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1223t_closed)⟩
noncomputable def c1224M : Machine 4 := unpackMachine4 2174723397
noncomputable def c1224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3040c13307c0100c000c0c33f01
noncomputable def c1224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03303cc33e0cc8f3230f8f3e
noncomputable def c1224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1224tl c1224tr
noncomputable def c1224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1224t⟩
theorem c1224tl_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224tl.values = true := by
  decide +kernel
theorem c1224tr_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224tr.values = true := by
  decide +kernel
theorem c1224t_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1224tl c1224tr (by decide +kernel) c1224tl_closed c1224tr_closed
noncomputable def c1224 : VerifiedNonhalting4 := ⟨c1224M,
  GhostNGram.check_neverHalts c1224M c1224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1224t_closed)⟩
noncomputable def c1225M : Machine 4 := unpackMachine4 2174723457
noncomputable def c1225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0cf0cf803e30f8f3e3304f01030433c00c003c3004332
noncomputable def c1225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1225t⟩
theorem c1225t_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225t.values = true := by
  decide +kernel
noncomputable def c1225 : VerifiedNonhalting4 := ⟨c1225M,
  GhostNGram.check_neverHalts c1225M c1225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1225t_closed)⟩
noncomputable def c1226M : Machine 4 := unpackMachine4 2174723497
noncomputable def c1226tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc830c13c0cbf001000c0c03c00cf000c1
noncomputable def c1226tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c30cfcc33c30f300cf8333ecc0cc0cf3
noncomputable def c1226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c1226tl c1226tr
noncomputable def c1226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3300), c1226t⟩
theorem c1226tl_closed : every (GhostNGram.checkLocal c1226M c1226S 2) c1226tl.values = true := by
  decide +kernel
theorem c1226tr_closed : every (GhostNGram.checkLocal c1226M c1226S 2) c1226tr.values = true := by
  decide +kernel
theorem c1226t_closed : every (GhostNGram.checkLocal c1226M c1226S 2) c1226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c1226tl c1226tr (by decide +kernel) c1226tl_closed c1226tr_closed
noncomputable def c1226 : VerifiedNonhalting4 := ⟨c1226M,
  GhostNGram.check_neverHalts c1226M c1226S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1226t_closed)⟩
noncomputable def c1227M : Machine 4 := unpackMachine4 3454731217
noncomputable def c1227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cf3e03ccc3e0c343320cf8fc133043c10fc00300cc00f0030400d
noncomputable def c1227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1227t⟩
theorem c1227t_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227t.values = true := by
  decide +kernel
noncomputable def c1227 : VerifiedNonhalting4 := ⟨c1227M,
  GhostNGram.check_neverHalts c1227M c1227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1227t_closed)⟩
noncomputable def c1228M : Machine 4 := unpackMachine4 6014723217
noncomputable def c1228t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333c030f0033c0cf3000cc00f30003c033e00cc8303e0c30400303c00400c10c0c8333e
noncomputable def c1228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c1228t⟩
theorem c1228t_closed : every (GhostNGram.checkLocal c1228M c1228S 2) c1228t.values = true := by
  decide +kernel
noncomputable def c1228 : VerifiedNonhalting4 := ⟨c1228M,
  GhostNGram.check_neverHalts c1228M c1228S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1228t_closed)⟩
noncomputable def c1229M : Machine 4 := unpackMachine4 12414731217
noncomputable def c1229tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf04ffc10c304f0c10f307c3f0f3fc3c0f0000c3c030f33c000c1
noncomputable def c1229tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf30333c333e0fcf803330c3c83cf23cc34ff0d00cc8033e
noncomputable def c1229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c1229tl c1229tr
noncomputable def c1229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1229t⟩
theorem c1229tl_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229tl.values = true := by
  decide +kernel
theorem c1229tr_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229tr.values = true := by
  decide +kernel
theorem c1229t_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c1229tl c1229tr (by decide +kernel) c1229tl_closed c1229tr_closed
noncomputable def c1229 : VerifiedNonhalting4 := ⟨c1229M,
  GhostNGram.check_neverHalts c1229M c1229S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1229t_closed)⟩
noncomputable def c1230M : Machine 4 := unpackMachine4 14974723257
noncomputable def c1230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1cc07f01030700100c0c0c3c33c01
noncomputable def c1230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0cf8f3e03ccf32f304c320cc8c3e
noncomputable def c1230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1230tl c1230tr
noncomputable def c1230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1230t⟩
theorem c1230tl_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230tl.values = true := by
  decide +kernel
theorem c1230tr_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230tr.values = true := by
  decide +kernel
theorem c1230t_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1230tl c1230tr (by decide +kernel) c1230tl_closed c1230tr_closed
noncomputable def c1230 : VerifiedNonhalting4 := ⟨c1230M,
  GhostNGram.check_neverHalts c1230M c1230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1230t_closed)⟩
noncomputable def c1231M : Machine 4 := unpackMachine4 14974723297
noncomputable def c1231tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3320030430c1cc0c8330c000c0300ccc030f001
noncomputable def c1231tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff033cc00ff303fcc033cc0f8033e0ccf8c0f3
noncomputable def c1231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c1231tl c1231tr
noncomputable def c1231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1231t⟩
theorem c1231tl_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231tl.values = true := by
  decide +kernel
theorem c1231tr_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231tr.values = true := by
  decide +kernel
theorem c1231t_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c1231tl c1231tr (by decide +kernel) c1231tl_closed c1231tr_closed
noncomputable def c1231 : VerifiedNonhalting4 := ⟨c1231M,
  GhostNGram.check_neverHalts c1231M c1231S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1231t_closed)⟩
noncomputable def c1232M : Machine 4 := unpackMachine4 14974723457
noncomputable def c1232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0ff0cf833230f8f3e3307f010304f3c00c0c3cf007cc1
noncomputable def c1232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1232t⟩
theorem c1232t_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232t.values = true := by
  decide +kernel
noncomputable def c1232 : VerifiedNonhalting4 := ⟨c1232M,
  GhostNGram.check_neverHalts c1232M c1232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1232t_closed)⟩
noncomputable def c1233M : Machine 4 := unpackMachine4 14974723497
noncomputable def c1233tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0f830c1fc0c803320ccf3f001000c0f03cfc0f000c1
noncomputable def c1233tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff0c3fcf0fffc3fcf0f300cf8333efc0cc0cf3
noncomputable def c1233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c1233tl c1233tr
noncomputable def c1233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1233t⟩
theorem c1233tl_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233tl.values = true := by
  decide +kernel
theorem c1233tr_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233tr.values = true := by
  decide +kernel
theorem c1233t_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c1233tl c1233tr (by decide +kernel) c1233tl_closed c1233tr_closed
noncomputable def c1233 : VerifiedNonhalting4 := ⟨c1233M,
  GhostNGram.check_neverHalts c1233M c1233S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1233t_closed)⟩
noncomputable def c1234M : Machine 4 := unpackMachine4 16254731217
noncomputable def c1234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcf3e03ccc3e3c343320cf8fc10304cc1c3c0030c0c3330cfc0c0d
noncomputable def c1234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1234t⟩
theorem c1234t_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234t.values = true := by
  decide +kernel
noncomputable def c1234 : VerifiedNonhalting4 := ⟨c1234M,
  GhostNGram.check_neverHalts c1234M c1234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1234t_closed)⟩
noncomputable def c1235M : Machine 4 := unpackMachine4 18814723217
noncomputable def c1235tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf8f03efc0f8033e0c307f032000c3f001003040332
noncomputable def c1235tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff0c3fcf0fffc3fff03f3c3cc0cf33c0fc333f
noncomputable def c1235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c1235tl c1235tr
noncomputable def c1235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1235t⟩
theorem c1235tl_closed : every (GhostNGram.checkLocal c1235M c1235S 2) c1235tl.values = true := by
  decide +kernel
theorem c1235tr_closed : every (GhostNGram.checkLocal c1235M c1235S 2) c1235tr.values = true := by
  decide +kernel
theorem c1235t_closed : every (GhostNGram.checkLocal c1235M c1235S 2) c1235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c1235tl c1235tr (by decide +kernel) c1235tl_closed c1235tr_closed
noncomputable def c1235 : VerifiedNonhalting4 := ⟨c1235M,
  GhostNGram.check_neverHalts c1235M c1235S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1235t_closed)⟩
noncomputable def c1236M : Machine 4 := unpackMachine4 2238723217
noncomputable def c1236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3c33e3f0433203cf3f0030733000c3030c3c0cc1
noncomputable def c1236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1236t⟩
theorem c1236t_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236t.values = true := by
  decide +kernel
noncomputable def c1236 : VerifiedNonhalting4 := ⟨c1236M,
  GhostNGram.check_neverHalts c1236M c1236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1236t_closed)⟩
noncomputable def c1237M : Machine 4 := unpackMachine4 3518731217
noncomputable def c1237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf073c133040c1c307cc1cc07001f0040f000c03300fc3f01
noncomputable def c1237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0f033c0f30cf8f3e303c3323cc830dff0400d30c8c3e
noncomputable def c1237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1237tl c1237tr
noncomputable def c1237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1237t⟩
theorem c1237tl_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tl.values = true := by
  decide +kernel
theorem c1237tr_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tr.values = true := by
  decide +kernel
theorem c1237t_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1237tl c1237tr (by decide +kernel) c1237tl_closed c1237tr_closed
noncomputable def c1237 : VerifiedNonhalting4 := ⟨c1237M,
  GhostNGram.check_neverHalts c1237M c1237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1237t_closed)⟩
noncomputable def c1238M : Machine 4 := unpackMachine4 3518771217
noncomputable def c1238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x370c13307cc1cc07f0100c3001f0040c1
noncomputable def c1238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0f3303cf0f30f833e30c83323cc8f3e
noncomputable def c1238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1238tl c1238tr
noncomputable def c1238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1238t⟩
theorem c1238tl_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tl.values = true := by
  decide +kernel
theorem c1238tr_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tr.values = true := by
  decide +kernel
theorem c1238t_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1238tl c1238tr (by decide +kernel) c1238tl_closed c1238tr_closed
noncomputable def c1238 : VerifiedNonhalting4 := ⟨c1238M,
  GhostNGram.check_neverHalts c1238M c1238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1238t_closed)⟩
noncomputable def c1239M : Machine 4 := unpackMachine4 3518851217
noncomputable def c1239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c13f07cc1c304cc10f07301fc0700100c00f0f0040c1
noncomputable def c1239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3c0cf3cf80f3303cf3230f8c3200f433d0cc833e
noncomputable def c1239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1239tl c1239tr
noncomputable def c1239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1239t⟩
theorem c1239tl_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239tl.values = true := by
  decide +kernel
theorem c1239tr_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239tr.values = true := by
  decide +kernel
theorem c1239t_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1239tl c1239tr (by decide +kernel) c1239tl_closed c1239tr_closed
noncomputable def c1239 : VerifiedNonhalting4 := ⟨c1239M,
  GhostNGram.check_neverHalts c1239M c1239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1239t_closed)⟩
noncomputable def c1240M : Machine 4 := unpackMachine4 4798731217
noncomputable def c1240tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf80332303cbc0f20c30730c1000c0c03000307300d
noncomputable def c1240tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f30fff3cc330f3cc3f3cf3f0cf80cf30f3ccfcf3
noncomputable def c1240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49982) c1240tl c1240tr
noncomputable def c1240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1240t⟩
theorem c1240tl_closed : every (GhostNGram.checkLocal c1240M c1240S 2) c1240tl.values = true := by
  decide +kernel
theorem c1240tr_closed : every (GhostNGram.checkLocal c1240M c1240S 2) c1240tr.values = true := by
  decide +kernel
theorem c1240t_closed : every (GhostNGram.checkLocal c1240M c1240S 2) c1240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49982) c1240tl c1240tr (by decide +kernel) c1240tl_closed c1240tr_closed
noncomputable def c1240 : VerifiedNonhalting4 := ⟨c1240M,
  GhostNGram.check_neverHalts c1240M c1240S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1240t_closed)⟩
noncomputable def c1241M : Machine 4 := unpackMachine4 8638723277
noncomputable def c1241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3c33e0cc803e03cc0c13304c0100c000c3c04032
noncomputable def c1241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1241t⟩
theorem c1241t_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241t.values = true := by
  decide +kernel
noncomputable def c1241 : VerifiedNonhalting4 := ⟨c1241M,
  GhostNGram.check_neverHalts c1241M c1241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1241t_closed)⟩
noncomputable def c1242M : Machine 4 := unpackMachine4 8638723397
noncomputable def c1242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc3320cf8033f0300c100c000c3030cc1
noncomputable def c1242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f303fc0f3c3fcf33ccff3303cc00f
noncomputable def c1242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1242tl c1242tr
noncomputable def c1242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1242t⟩
theorem c1242tl_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242tl.values = true := by
  decide +kernel
theorem c1242tr_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242tr.values = true := by
  decide +kernel
theorem c1242t_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1242tl c1242tr (by decide +kernel) c1242tl_closed c1242tr_closed
noncomputable def c1242 : VerifiedNonhalting4 := ⟨c1242M,
  GhostNGram.check_neverHalts c1242M c1242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1242t_closed)⟩
noncomputable def c1243M : Machine 4 := unpackMachine4 8638723477
noncomputable def c1243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc320304cc1f307c0100c033000f3f01
noncomputable def c1243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc0f3c3cf3e3cc8c3e0cf80f3
noncomputable def c1243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1243tl c1243tr
noncomputable def c1243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1243t⟩
theorem c1243tl_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tl.values = true := by
  decide +kernel
theorem c1243tr_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tr.values = true := by
  decide +kernel
theorem c1243t_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1243tl c1243tr (by decide +kernel) c1243tl_closed c1243tr_closed
noncomputable def c1243 : VerifiedNonhalting4 := ⟨c1243M,
  GhostNGram.check_neverHalts c1243M c1243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1243t_closed)⟩
noncomputable def c1244M : Machine 4 := unpackMachine4 15038739217
noncomputable def c1244tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0037000d3003430c10030700c1cc30430010000700013c3c000303c0c3f030fc3c33001
noncomputable def c1244tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30cc80332c0cc8c032000cb0032f00c8f3cd0cf3733cd3c337c0cd0c33730cdfc337f3cd
noncomputable def c1244tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1244tll c1244tlr
noncomputable def c1244trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3cf30f33c3cfc0f3c03ccc0f30c3cfc33ec0cf8c33ef00f8003ec00f8c03e00cf800f3
noncomputable def c1244trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f33fcccfcf33ffc0ff303f3c0fc333fff3cf3cf33f3cfccf3c33ccccf30f3cc303f
noncomputable def c1244tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3315) c1244trl c1244trr
noncomputable def c1244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246578) c1244tl c1244tr
noncomputable def c1244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1244t⟩
theorem c1244tll_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244tll.values = true := by
  decide +kernel
theorem c1244tlr_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244tlr.values = true := by
  decide +kernel
theorem c1244tl_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1244tll c1244tlr (by decide +kernel) c1244tll_closed c1244tlr_closed
theorem c1244trl_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244trl.values = true := by
  decide +kernel
theorem c1244trr_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244trr.values = true := by
  decide +kernel
theorem c1244tr_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3315) c1244trl c1244trr (by decide +kernel) c1244trl_closed c1244trr_closed
theorem c1244t_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246578) c1244tl c1244tr (by decide +kernel) c1244tl_closed c1244tr_closed
noncomputable def c1244 : VerifiedNonhalting4 := ⟨c1244M,
  GhostNGram.check_neverHalts c1244M c1244S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1244t_closed)⟩
noncomputable def c1245M : Machine 4 := unpackMachine4 15038779217
noncomputable def c1245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3304c013c040c1f3c3ff000c3c30fcc0001
noncomputable def c1245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc33e03ccc3f00c83320c34ccd3f3403e
noncomputable def c1245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1245tl c1245tr
noncomputable def c1245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1245t⟩
theorem c1245tl_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245tl.values = true := by
  decide +kernel
theorem c1245tr_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245tr.values = true := by
  decide +kernel
theorem c1245t_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1245tl c1245tr (by decide +kernel) c1245tl_closed c1245tr_closed
noncomputable def c1245 : VerifiedNonhalting4 := ⟨c1245M,
  GhostNGram.check_neverHalts c1245M c1245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1245t_closed)⟩
noncomputable def c1246M : Machine 4 := unpackMachine4 15038787217
noncomputable def c1246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f03ccc3f0cc8ccd3f3433e3307ff00307f3000c3c30f3c0fc1
noncomputable def c1246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1246t⟩
theorem c1246t_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246t.values = true := by
  decide +kernel
noncomputable def c1246 : VerifiedNonhalting4 := ⟨c1246M,
  GhostNGram.check_neverHalts c1246M c1246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1246t_closed)⟩
noncomputable def c1247M : Machine 4 := unpackMachine4 15038859217
noncomputable def c1247tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040c13307cf000c3c30fcc3ff0
noncomputable def c1247tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc0f330fc33233f43fd3ff433e
noncomputable def c1247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1247tl c1247tr
noncomputable def c1247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1247t⟩
theorem c1247tl_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247tl.values = true := by
  decide +kernel
theorem c1247tr_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247tr.values = true := by
  decide +kernel
theorem c1247t_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1247tl c1247tr (by decide +kernel) c1247tl_closed c1247tr_closed
noncomputable def c1247 : VerifiedNonhalting4 := ⟨c1247M,
  GhostNGram.check_neverHalts c1247M c1247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1247t_closed)⟩
noncomputable def c1248M : Machine 4 := unpackMachine4 16318731217
noncomputable def c1248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc13f07f010304cc1c3c33f000c3030ccc3c01
noncomputable def c1248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0f330fcf3f30f833e3034f0d0cc8f3e
noncomputable def c1248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1248tl c1248tr
noncomputable def c1248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1248t⟩
theorem c1248tl_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248tl.values = true := by
  decide +kernel
theorem c1248tr_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248tr.values = true := by
  decide +kernel
theorem c1248t_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1248tl c1248tr (by decide +kernel) c1248tl_closed c1248tr_closed
noncomputable def c1248 : VerifiedNonhalting4 := ⟨c1248M,
  GhostNGram.check_neverHalts c1248M c1248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1248t_closed)⟩
noncomputable def c1249M : Machine 4 := unpackMachine4 17598731217
noncomputable def c1249tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f2fc307f00d00cc830c1000c3c03000304f0c1
noncomputable def c1249tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcff033fc3cff3f3fc0cf30ccf8f33efccf8333f
noncomputable def c1249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 830) c1249tl c1249tr
noncomputable def c1249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1249t⟩
theorem c1249tl_closed : every (GhostNGram.checkLocal c1249M c1249S 2) c1249tl.values = true := by
  decide +kernel
theorem c1249tr_closed : every (GhostNGram.checkLocal c1249M c1249S 2) c1249tr.values = true := by
  decide +kernel
theorem c1249t_closed : every (GhostNGram.checkLocal c1249M c1249S 2) c1249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 830) c1249tl c1249tr (by decide +kernel) c1249tl_closed c1249tr_closed
noncomputable def c1249 : VerifiedNonhalting4 := ⟨c1249M,
  GhostNGram.check_neverHalts c1249M c1249S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1249t_closed)⟩
noncomputable def c1250M : Machine 4 := unpackMachine4 21438723397
noncomputable def c1250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3320cf8cc10f04fc13330fcc00c00f003300c1
noncomputable def c1250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffcf3ffcffcff30ffc3f03cccf33fcc33f
noncomputable def c1250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c1250tl c1250tr
noncomputable def c1250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1250t⟩
theorem c1250tl_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250tl.values = true := by
  decide +kernel
theorem c1250tr_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250tr.values = true := by
  decide +kernel
theorem c1250t_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c1250tl c1250tr (by decide +kernel) c1250tl_closed c1250tr_closed
noncomputable def c1250 : VerifiedNonhalting4 := ⟨c1250M,
  GhostNGram.check_neverHalts c1250M c1250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1250t_closed)⟩
noncomputable def c1251M : Machine 4 := unpackMachine4 1214731257
noncomputable def c1251tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28ba3e2f944a2e8c8be51292a322f94401e8f8be51292a006c9440000000060007a006c944a2e801b251007a322f944
noncomputable def c1251tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3d24000d8c574580036319516000d8c4003c5f1a250000000c8040038003611000e3646894f458003631
noncomputable def c1251tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2828838041924) c1251tlll c1251tllr
noncomputable def c1251tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3d1717c68f57490d91a3d952436468f65458d91a3d9524000d8c4f458d91a3d5d1636468f4f490d91a3d
noncomputable def c1251tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1b227800032293820000f8a4e0a54945f1a3d951717c68f4f4945f1a3d5d2517c68f40000064382
noncomputable def c1251tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1599277570621) c1251tlrl c1251tlrr
noncomputable def c1251tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1600143767089) c1251tll c1251tlr
noncomputable def c1251trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e8f8be2ba8ba322f8aea4a8c8be2ba92a006c8ae0000f8be27807a006c8aea2e801b22b807a322f8ae
noncomputable def c1251trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e8f8bd72a8ba322f5caa4a8c8bd72a92a006c5caa4a8f8be2b807a006c5caa2e801b172807a322f5ca
noncomputable def c1251trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2798773270702) c1251trll c1251trlr
noncomputable def c1251trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3d243645f4d7458d917d395163645f4c0038d917d3a4a8f8bd7280000d91483000117c520cf458d917d3
noncomputable def c1251trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x952517c5f4cf4945f17d35d2517c5f4d745c5f17d395243645f4c003c5f17d33d1717c5f4e545c5f17d3
noncomputable def c1251trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1600157980627) c1251trrl c1251trrr
noncomputable def c1251tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2798773269962) c1251trl c1251trr
noncomputable def c1251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 52623518) c1251tl c1251tr
noncomputable def c1251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x117c46c8be2f645e01b00018000), (unpackWindows 11 3 5 0x149528ba00f49524ba48f494a8b5d167a2c0038000), c1251t⟩
theorem c1251tlll_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251tlll.values = true := by
  decide +kernel
theorem c1251tllr_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251tllr.values = true := by
  decide +kernel
theorem c1251tll_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2828838041924) c1251tlll c1251tllr (by decide +kernel) c1251tlll_closed c1251tllr_closed
theorem c1251tlrl_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251tlrl.values = true := by
  decide +kernel
theorem c1251tlrr_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251tlrr.values = true := by
  decide +kernel
theorem c1251tlr_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1599277570621) c1251tlrl c1251tlrr (by decide +kernel) c1251tlrl_closed c1251tlrr_closed
theorem c1251tl_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1600143767089) c1251tll c1251tlr (by decide +kernel) c1251tll_closed c1251tlr_closed
theorem c1251trll_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251trll.values = true := by
  decide +kernel
theorem c1251trlr_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251trlr.values = true := by
  decide +kernel
theorem c1251trl_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2798773270702) c1251trll c1251trlr (by decide +kernel) c1251trll_closed c1251trlr_closed
theorem c1251trrl_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251trrl.values = true := by
  decide +kernel
theorem c1251trrr_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251trrr.values = true := by
  decide +kernel
theorem c1251trr_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1600157980627) c1251trrl c1251trrr (by decide +kernel) c1251trrl_closed c1251trrr_closed
theorem c1251tr_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2798773269962) c1251trl c1251trr (by decide +kernel) c1251trl_closed c1251trr_closed
theorem c1251t_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 52623518) c1251tl c1251tr (by decide +kernel) c1251tl_closed c1251tr_closed
noncomputable def c1251 : VerifiedNonhalting4 := ⟨c1251M,
  GhostNGram.check_neverHalts c1251M c1251S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1251t_closed)⟩
noncomputable def c1252M : Machine 4 := unpackMachine4 1214731277
noncomputable def c1252tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xad6a395f4d4000006438201ea395f4d40038dd7d25d622000e4a4f5a8e57d35d6220001436b5d0072c5c0000000c80407d006ec5c0000000060311500001803d7401cb1700038003711
noncomputable def c1252tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf5d0e576e3ad74395db8c0000dd74833d6b2bb6baab5acaedaea01f4395db8ebac00038ca000f2bb6ba8fac0072bc6000001bae78fac00038baaeb001caf1807acaedaea
noncomputable def c1252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61772674) c1252tl c1252tr
noncomputable def c1252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x72b8dd700e401b80018000), (unpackWindows 11 3 5 0x15ae8f5d00faaeb07d62b5a9eb501ebac440038000), c1252t⟩
theorem c1252tl_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252tl.values = true := by
  decide +kernel
theorem c1252tr_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252tr.values = true := by
  decide +kernel
theorem c1252t_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61772674) c1252tl c1252tr (by decide +kernel) c1252tl_closed c1252tr_closed
noncomputable def c1252 : VerifiedNonhalting4 := ⟨c1252M,
  GhostNGram.check_neverHalts c1252M c1252S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1252t_closed)⟩
noncomputable def c1253M : Machine 4 := unpackMachine4 1214731337
noncomputable def c1253t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf80f30cc80cd33343f2030430ccc3000c00c0c30c030cc1
noncomputable def c1253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1253t⟩
theorem c1253t_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253t.values = true := by
  decide +kernel
noncomputable def c1253 : VerifiedNonhalting4 := ⟨c1253M,
  GhostNGram.check_neverHalts c1253M c1253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1253t_closed)⟩
noncomputable def c1254M : Machine 4 := unpackMachine4 1214731357
noncomputable def c1254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf80f30cc83f200f80c1330730c00c300c3004ccd
noncomputable def c1254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1254t⟩
theorem c1254t_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254t.values = true := by
  decide +kernel
noncomputable def c1254 : VerifiedNonhalting4 := ⟨c1254M,
  GhostNGram.check_neverHalts c1254M c1254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1254t_closed)⟩
noncomputable def c1255M : Machine 4 := unpackMachine4 1214731397
noncomputable def c1255tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd0304cc13f070cc00c300ccc333cc
noncomputable def c1255tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf3303cc0fe0cc83f20cf8c33
noncomputable def c1255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1255tl c1255tr
noncomputable def c1255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1255t⟩
theorem c1255tl_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255tl.values = true := by
  decide +kernel
theorem c1255tr_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255tr.values = true := by
  decide +kernel
theorem c1255t_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1255tl c1255tr (by decide +kernel) c1255tl_closed c1255tr_closed
noncomputable def c1255 : VerifiedNonhalting4 := ⟨c1255M,
  GhostNGram.check_neverHalts c1255M c1255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1255t_closed)⟩
noncomputable def c1256M : Machine 4 := unpackMachine4 1214731437
noncomputable def c1256tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf6a80037c001ec01c2b316c6000058c63180001630f6600035bc63160000602cc5800058c000000006018b580001805b1600006018b6000058c
noncomputable def c1256tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7099e0000384d20c07b006f65500000190e08000426938262d8000d8b56c6000362d000e000e0440038e13b25b316000d8b58c6000362d
noncomputable def c1256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c1256tl c1256tr
noncomputable def c1256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c2601c00018000), (unpackWindows 8 3 5 0x1ec7b318c62d8c62d9662c0038000), c1256t⟩
theorem c1256tl_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256tl.values = true := by
  decide +kernel
theorem c1256tr_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256tr.values = true := by
  decide +kernel
theorem c1256t_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c1256tl c1256tr (by decide +kernel) c1256tl_closed c1256tr_closed
noncomputable def c1256 : VerifiedNonhalting4 := ⟨c1256M,
  GhostNGram.check_neverHalts c1256M c1256S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1256t_closed)⟩
noncomputable def c1257M : Machine 4 := unpackMachine4 1214731457
noncomputable def c1257tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3fc33ff0c0fc30cf0cf3c333f0c3f033fc0c0f0000c0c030333c0c03c
noncomputable def c1257tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f0d0c337300d0ff073fc1ccc373cc10cf0730c10030430c10f30733c1
noncomputable def c1257tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208897) c1257tll c1257tlr
noncomputable def c1257trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33e03cf8c03e00fc80ff200cf83fcdcff3433cd0f3373ccdccf340332
noncomputable def c1257trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffcf3ff30f3cf3cf303fcc30f3cc3cc0ffe00ff8c3fe33ff80cf3
noncomputable def c1257tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53054) c1257trl c1257trr
noncomputable def c1257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c1257tl c1257tr
noncomputable def c1257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1257t⟩
theorem c1257tll_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257tll.values = true := by
  decide +kernel
theorem c1257tlr_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257tlr.values = true := by
  decide +kernel
theorem c1257tl_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208897) c1257tll c1257tlr (by decide +kernel) c1257tll_closed c1257tlr_closed
theorem c1257trl_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257trl.values = true := by
  decide +kernel
theorem c1257trr_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257trr.values = true := by
  decide +kernel
theorem c1257tr_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53054) c1257trl c1257trr (by decide +kernel) c1257trl_closed c1257trr_closed
theorem c1257t_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c1257tl c1257tr (by decide +kernel) c1257tl_closed c1257tr_closed
noncomputable def c1257 : VerifiedNonhalting4 := ⟨c1257M,
  GhostNGram.check_neverHalts c1257M c1257S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1257t_closed)⟩
noncomputable def c1258M : Machine 4 := unpackMachine4 1214731537
noncomputable def c1258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff00fcc3f03fc3fc303c00c0cf00fc333c
noncomputable def c1258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc3320fc833e33343cd33043c13f04fcd
noncomputable def c1258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1258tl c1258tr
noncomputable def c1258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1258t⟩
theorem c1258tl_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258tl.values = true := by
  decide +kernel
theorem c1258tr_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258tr.values = true := by
  decide +kernel
theorem c1258t_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1258tl c1258tr (by decide +kernel) c1258tl_closed c1258tr_closed
noncomputable def c1258 : VerifiedNonhalting4 := ⟨c1258M,
  GhostNGram.check_neverHalts c1258M c1258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1258t_closed)⟩
noncomputable def c1259M : Machine 4 := unpackMachine4 1214731557
noncomputable def c1259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc3320fc833e0304cc100c303cccf0ccd
noncomputable def c1259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1259t⟩
theorem c1259t_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259t.values = true := by
  decide +kernel
noncomputable def c1259 : VerifiedNonhalting4 := ⟨c1259M,
  GhostNGram.check_neverHalts c1259M c1259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1259t_closed)⟩
noncomputable def c1260M : Machine 4 := unpackMachine4 1214731597
noncomputable def c1260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd0304cc13f070fc00c303cccf33fc
noncomputable def c1260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcc3fe0cc83f20cf80f3
noncomputable def c1260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1260tl c1260tr
noncomputable def c1260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1260t⟩
theorem c1260tl_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tl.values = true := by
  decide +kernel
theorem c1260tr_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tr.values = true := by
  decide +kernel
theorem c1260t_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1260tl c1260tr (by decide +kernel) c1260tl_closed c1260tr_closed
noncomputable def c1260 : VerifiedNonhalting4 := ⟨c1260M,
  GhostNGram.check_neverHalts c1260M c1260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1260t_closed)⟩
noncomputable def c1261M : Machine 4 := unpackMachine4 1214739217
noncomputable def c1261tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf4900035293d1a000d4a5b468003529951a000d4a40038d51a25000000006000000003201000e000d444003c5f1a25
noncomputable def c1261tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3d1b17c68f5b490d51a3d952435468f65468d51a3d9524000d4a4f468d51a3d6d1a35468f4f490d51a3d
noncomputable def c1261tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1875021673769) c1261tlll c1261tllr
noncomputable def c1261tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e8a8be5168da006a945a4a801aa51654945f1a3d951b17c68f4f4945f1a3d6d2517c68f407a006a945
noncomputable def c1261tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1aa2780002a293820000f8a4e0a92a3e2f945a4a8a8be51407a3e2f945a368f8be5140000064382
noncomputable def c1261tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2807342233925) c1261tlrl c1261tlrr
noncomputable def c1261tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1874423913021) c1261tll c1261tlr
noncomputable def c1261trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e8f8be2da8da2a2f8b6a4a8a8be2da92a006a8b60000f8be27807a006a8b6a36801aa2d807a2a2f8b6
noncomputable def c1261trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e8f8bdb2a8da2a2f6caa4a8a8bdb2a92a006a6caa4a8f8be2d807a006a6caa36801a9b2807a2a2f6ca
noncomputable def c1261trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2807363205302) c1261trll c1261trlr
noncomputable def c1261trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3d243545f4db468d517d3951a3545f4c0038d517d3a4a8f8bdb280000d51483000117c520cf468d517d3
noncomputable def c1261trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x952517c5f4cf4945f17d36d2517c5f4db46c5f17d395243545f4c003c5f17d33d1b17c5f4e546c5f17d3
noncomputable def c1261trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1875035625427) c1261trrl c1261trrr
noncomputable def c1261tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2807363204810) c1261trl c1261trr
noncomputable def c1261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 44234910) c1261tl c1261tr
noncomputable def c1261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x117c46a8be2f545e01a80018000), (unpackWindows 11 3 5 0x149528da00f49524da48f494a8d6d1a7a340038000), c1261t⟩
theorem c1261tlll_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261tlll.values = true := by
  decide +kernel
theorem c1261tllr_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261tllr.values = true := by
  decide +kernel
theorem c1261tll_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1875021673769) c1261tlll c1261tllr (by decide +kernel) c1261tlll_closed c1261tllr_closed
theorem c1261tlrl_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261tlrl.values = true := by
  decide +kernel
theorem c1261tlrr_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261tlrr.values = true := by
  decide +kernel
theorem c1261tlr_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2807342233925) c1261tlrl c1261tlrr (by decide +kernel) c1261tlrl_closed c1261tlrr_closed
theorem c1261tl_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1874423913021) c1261tll c1261tlr (by decide +kernel) c1261tll_closed c1261tlr_closed
theorem c1261trll_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261trll.values = true := by
  decide +kernel
theorem c1261trlr_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261trlr.values = true := by
  decide +kernel
theorem c1261trl_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2807363205302) c1261trll c1261trlr (by decide +kernel) c1261trll_closed c1261trlr_closed
theorem c1261trrl_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261trrl.values = true := by
  decide +kernel
theorem c1261trrr_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261trrr.values = true := by
  decide +kernel
theorem c1261trr_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1875035625427) c1261trrl c1261trrr (by decide +kernel) c1261trrl_closed c1261trrr_closed
theorem c1261tr_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2807363204810) c1261trl c1261trr (by decide +kernel) c1261trl_closed c1261trr_closed
theorem c1261t_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 44234910) c1261tl c1261tr (by decide +kernel) c1261tl_closed c1261tr_closed
noncomputable def c1261 : VerifiedNonhalting4 := ⟨c1261M,
  GhostNGram.check_neverHalts c1261M c1261S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1261t_closed)⟩
noncomputable def c1262M : Machine 4 := unpackMachine4 1214747217
noncomputable def c1262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303e3f343320fc8fc100c00c13304ccd
noncomputable def c1262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcf3feccfb0fe0ff80f3
noncomputable def c1262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1262tl c1262tr
noncomputable def c1262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1262t⟩
theorem c1262tl_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262tl.values = true := by
  decide +kernel
theorem c1262tr_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262tr.values = true := by
  decide +kernel
theorem c1262t_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1262tl c1262tr (by decide +kernel) c1262tl_closed c1262tr_closed
noncomputable def c1262 : VerifiedNonhalting4 := ⟨c1262M,
  GhostNGram.check_neverHalts c1262M c1262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1262t_closed)⟩
noncomputable def c1263M : Machine 4 := unpackMachine4 8894755217
noncomputable def c1263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f30f003c33e03cf00f0cc80cd33340c100c0c3033043f2
noncomputable def c1263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1263t⟩
theorem c1263t_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263t.values = true := by
  decide +kernel
noncomputable def c1263 : VerifiedNonhalting4 := ⟨c1263M,
  GhostNGram.check_neverHalts c1263M c1263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1263t_closed)⟩
noncomputable def c1264M : Machine 4 := unpackMachine4 21694755217
noncomputable def c1264tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf343c13f04ccd3fc00c100c0cf00fc0cc1
noncomputable def c1264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff03cf03f0cc83f20cfb33f
noncomputable def c1264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1264tl c1264tr
noncomputable def c1264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1264t⟩
theorem c1264tl_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tl.values = true := by
  decide +kernel
theorem c1264tr_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tr.values = true := by
  decide +kernel
theorem c1264t_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1264tl c1264tr (by decide +kernel) c1264tl_closed c1264tr_closed
noncomputable def c1264 : VerifiedNonhalting4 := ⟨c1264M,
  GhostNGram.check_neverHalts c1264M c1264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1264t_closed)⟩
noncomputable def c1265M : Machine 4 := unpackMachine4 1214811297
noncomputable def c1265tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fdfc3f7f03d0c3043cc10c3f4f30cfcc30f00c000c3f030fc03000c1
noncomputable def c1265tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33cfccf300cfbc033f03cc03f23cfc8f0f2ff3f40332fc3cbf3f2
noncomputable def c1265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c1265tl c1265tr
noncomputable def c1265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c1265t⟩
theorem c1265tl_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265tl.values = true := by
  decide +kernel
theorem c1265tr_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265tr.values = true := by
  decide +kernel
theorem c1265t_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c1265tl c1265tr (by decide +kernel) c1265tl_closed c1265tr_closed
noncomputable def c1265 : VerifiedNonhalting4 := ⟨c1265M,
  GhostNGram.check_neverHalts c1265M c1265S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1265t_closed)⟩
noncomputable def c1266M : Machine 4 := unpackMachine4 1214811337
noncomputable def c1266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf80f333f43320fcbf0c0304c0c00c000cf030cc1
noncomputable def c1266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1266t⟩
theorem c1266t_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266t.values = true := by
  decide +kernel
noncomputable def c1266 : VerifiedNonhalting4 := ⟨c1266M,
  GhostNGram.check_neverHalts c1266M c1266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1266t_closed)⟩
noncomputable def c1267M : Machine 4 := unpackMachine4 1214811537
noncomputable def c1267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3f3c00c03f0f0f0cfc
noncomputable def c1267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30cc83f20cf8cfd33043c13f04ffd
noncomputable def c1267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1267tl c1267tr
noncomputable def c1267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1267t⟩
theorem c1267tl_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267tl.values = true := by
  decide +kernel
theorem c1267tr_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267tr.values = true := by
  decide +kernel
theorem c1267t_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1267tl c1267tr (by decide +kernel) c1267tl_closed c1267tr_closed
noncomputable def c1267 : VerifiedNonhalting4 := ⟨c1267M,
  GhostNGram.check_neverHalts c1267M c1267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1267t_closed)⟩
noncomputable def c1268M : Machine 4 := unpackMachine4 1214851437
noncomputable def c1268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc3ff3f3c33f3cfcf3c3ff000c3c30fcc3c3c
noncomputable def c1268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33e03cfffd0cc83f233f7cfd0304cc13f04ffd
noncomputable def c1268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1268tl c1268tr
noncomputable def c1268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1268t⟩
theorem c1268tl_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268tl.values = true := by
  decide +kernel
theorem c1268tr_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268tr.values = true := by
  decide +kernel
theorem c1268t_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1268tl c1268tr (by decide +kernel) c1268tl_closed c1268tr_closed
noncomputable def c1268 : VerifiedNonhalting4 := ⟨c1268M,
  GhostNGram.check_neverHalts c1268M c1268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1268t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part136
