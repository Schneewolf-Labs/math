import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part142
noncomputable def c1215M : Machine 4 := unpackMachine4 828651557
noncomputable def c1215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30733cc3f33fcc3c33f000c3030ccc303c
noncomputable def c1215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0f20cf80f33334fcd3f04c0d3c34332
noncomputable def c1215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1215tl c1215tr
noncomputable def c1215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1215t⟩
theorem c1215tl_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215tl.values = true := by
  decide +kernel
theorem c1215tr_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215tr.values = true := by
  decide +kernel
theorem c1215t_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1215tl c1215tr (by decide +kernel) c1215tl_closed c1215tr_closed
noncomputable def c1215 : VerifiedNonhalting4 := ⟨c1215M,
  GhostNGram.check_neverHalts c1215M c1215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1215t_closed)⟩
noncomputable def c1216M : Machine 4 := unpackMachine4 828651597
noncomputable def c1216tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30733cc3f33fcc3c33f000c3030ccc303c
noncomputable def c1216tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd3c37f0d3334c0df304fc1ff07c0d
noncomputable def c1216tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1216tll c1216tlr
noncomputable def c1216trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe3cfbf3e03f83f2ff3433203c833e
noncomputable def c1216trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f3cc3f33fcc0f30ff8ffefff8cf3
noncomputable def c1216tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1216trl c1216trr
noncomputable def c1216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1216tl c1216tr
noncomputable def c1216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1216t⟩
theorem c1216tll_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216tll.values = true := by
  decide +kernel
theorem c1216tlr_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216tlr.values = true := by
  decide +kernel
theorem c1216tl_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1216tll c1216tlr (by decide +kernel) c1216tll_closed c1216tlr_closed
theorem c1216trl_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216trl.values = true := by
  decide +kernel
theorem c1216trr_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216trr.values = true := by
  decide +kernel
theorem c1216tr_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1216trl c1216trr (by decide +kernel) c1216trl_closed c1216trr_closed
theorem c1216t_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1216tl c1216tr (by decide +kernel) c1216tl_closed c1216tr_closed
noncomputable def c1216 : VerifiedNonhalting4 := ⟨c1216M,
  GhostNGram.check_neverHalts c1216M c1216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1216t_closed)⟩
noncomputable def c1217M : Machine 4 := unpackMachine4 831851217
noncomputable def c1217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33e03ccf0d3f04c0d0ccb3f0030733000c3030c3c0cc1
noncomputable def c1217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1217t⟩
theorem c1217t_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217t.values = true := by
  decide +kernel
noncomputable def c1217 : VerifiedNonhalting4 := ⟨c1217M,
  GhostNGram.check_neverHalts c1217M c1217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1217t_closed)⟩
noncomputable def c1218M : Machine 4 := unpackMachine4 2051059237
noncomputable def c1218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10c33001cc043f000c033003c000c
noncomputable def c1218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0cc8f3203ccf0d0f073c13034c32
noncomputable def c1218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1218tl c1218tr
noncomputable def c1218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1218t⟩
theorem c1218tl_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218tl.values = true := by
  decide +kernel
theorem c1218tr_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218tr.values = true := by
  decide +kernel
theorem c1218t_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1218tl c1218tr (by decide +kernel) c1218tl_closed c1218tr_closed
noncomputable def c1218 : VerifiedNonhalting4 := ⟨c1218M,
  GhostNGram.check_neverHalts c1218M c1218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1218t_closed)⟩
noncomputable def c1219M : Machine 4 := unpackMachine4 2051059277
noncomputable def c1219tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330100070010c0430c00c000cc03330c
noncomputable def c1219tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3334f0dfc37c0dc30700d303730d
noncomputable def c1219tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1219tll c1219tlr
noncomputable def c1219trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33ccbf3203c8332c0c8c32f0cb332
noncomputable def c1219trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0cf333f3f333cfcf30fcc0cf
noncomputable def c1219tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c1219trl c1219trr
noncomputable def c1219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1219tl c1219tr
noncomputable def c1219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1219t⟩
theorem c1219tll_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tll.values = true := by
  decide +kernel
theorem c1219tlr_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tlr.values = true := by
  decide +kernel
theorem c1219tl_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1219tll c1219tlr (by decide +kernel) c1219tll_closed c1219tlr_closed
theorem c1219trl_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219trl.values = true := by
  decide +kernel
theorem c1219trr_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219trr.values = true := by
  decide +kernel
theorem c1219tr_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c1219trl c1219trr (by decide +kernel) c1219trl_closed c1219trr_closed
theorem c1219t_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1219tl c1219tr (by decide +kernel) c1219tl_closed c1219tr_closed
noncomputable def c1219 : VerifiedNonhalting4 := ⟨c1219M,
  GhostNGram.check_neverHalts c1219M c1219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1219t_closed)⟩
noncomputable def c1220M : Machine 4 := unpackMachine4 2051059337
noncomputable def c1220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0cf0cc8f0d30c8f32c307301030430c00c000cc004c0d
noncomputable def c1220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1220t⟩
theorem c1220t_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220t.values = true := by
  decide +kernel
noncomputable def c1220 : VerifiedNonhalting4 := ⟨c1220M,
  GhostNGram.check_neverHalts c1220M c1220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1220t_closed)⟩
noncomputable def c1221M : Machine 4 := unpackMachine4 2051059357
noncomputable def c1221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cf3203ccc323c340320ccb0c1cc040c10004030003030cc004c0d
noncomputable def c1221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1221t⟩
theorem c1221t_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221t.values = true := by
  decide +kernel
noncomputable def c1221 : VerifiedNonhalting4 := ⟨c1221M,
  GhostNGram.check_neverHalts c1221M c1221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1221t_closed)⟩
noncomputable def c1222M : Machine 4 := unpackMachine4 2051059537
noncomputable def c1222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc307301030433c00c00f000f3001
noncomputable def c1222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf3203ccc32cf04c0d3c34332
noncomputable def c1222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1222tl c1222tr
noncomputable def c1222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1222t⟩
theorem c1222tl_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222tl.values = true := by
  decide +kernel
theorem c1222tr_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222tr.values = true := by
  decide +kernel
theorem c1222t_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1222tl c1222tr (by decide +kernel) c1222tl_closed c1222tr_closed
noncomputable def c1222 : VerifiedNonhalting4 := ⟨c1222M,
  GhostNGram.check_neverHalts c1222M c1222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1222t_closed)⟩
noncomputable def c1223M : Machine 4 := unpackMachine4 2051059557
noncomputable def c1223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0cf0cc8f0d30c8f32c307301030433c00c003cc004c0d
noncomputable def c1223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1223t⟩
theorem c1223t_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223t.values = true := by
  decide +kernel
noncomputable def c1223 : VerifiedNonhalting4 := ⟨c1223M,
  GhostNGram.check_neverHalts c1223M c1223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1223t_closed)⟩
noncomputable def c1224M : Machine 4 := unpackMachine4 4614259217
noncomputable def c1224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1cc040c1c3043f000c033003c3001
noncomputable def c1224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf003830e03cc3323034f0d30c8f32
noncomputable def c1224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1224tl c1224tr
noncomputable def c1224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1224t⟩
theorem c1224tl_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224tl.values = true := by
  decide +kernel
theorem c1224tr_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224tr.values = true := by
  decide +kernel
theorem c1224t_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1224tl c1224tr (by decide +kernel) c1224tl_closed c1224tr_closed
noncomputable def c1224 : VerifiedNonhalting4 := ⟨c1224M,
  GhostNGram.check_neverHalts c1224M c1224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1224t_closed)⟩
noncomputable def c1225M : Machine 4 := unpackMachine4 4630259217
noncomputable def c1225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0cf00383323cc830e3c370c1303730100c30010304c32
noncomputable def c1225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1225t⟩
theorem c1225t_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225t.values = true := by
  decide +kernel
noncomputable def c1225 : VerifiedNonhalting4 := ⟨c1225M,
  GhostNGram.check_neverHalts c1225M c1225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1225t_closed)⟩
noncomputable def c1226M : Machine 4 := unpackMachine4 4646259217
noncomputable def c1226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x34c0dcc040c1c304001c004f3000c0c3033c0301
noncomputable def c1226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3033cf3200f833e00c8c323c340cd0f34332
noncomputable def c1226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1226tl c1226tr
noncomputable def c1226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1226t⟩
theorem c1226tl_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226tl.values = true := by
  decide +kernel
theorem c1226tr_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226tr.values = true := by
  decide +kernel
theorem c1226t_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1226tl c1226tr (by decide +kernel) c1226tl_closed c1226tr_closed
noncomputable def c1226 : VerifiedNonhalting4 := ⟨c1226M,
  GhostNGram.check_neverHalts c1226M c1226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1226t_closed)⟩
noncomputable def c1227M : Machine 4 := unpackMachine4 4662259217
noncomputable def c1227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f0730100c00f0c0040c1
noncomputable def c1227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c33e03ccf323c34c320cc803e
noncomputable def c1227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1227tl c1227tr
noncomputable def c1227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1227t⟩
theorem c1227tl_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227tl.values = true := by
  decide +kernel
theorem c1227tr_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227tr.values = true := by
  decide +kernel
theorem c1227t_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1227tl c1227tr (by decide +kernel) c1227tl_closed c1227tr_closed
noncomputable def c1227 : VerifiedNonhalting4 := ⟨c1227M,
  GhostNGram.check_neverHalts c1227M c1227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1227t_closed)⟩
noncomputable def c1228M : Machine 4 := unpackMachine4 5910259217
noncomputable def c1228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c370c13304c0dcc04f0100c300130040c1
noncomputable def c1228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0f3003c30f0c380330cc8f320038333
noncomputable def c1228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1228tl c1228tr
noncomputable def c1228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1228t⟩
theorem c1228tl_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228tl.values = true := by
  decide +kernel
theorem c1228tr_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228tr.values = true := by
  decide +kernel
theorem c1228t_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1228tl c1228tr (by decide +kernel) c1228tl_closed c1228tr_closed
noncomputable def c1228 : VerifiedNonhalting4 := ⟨c1228M,
  GhostNGram.check_neverHalts c1228M c1228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1228t_closed)⟩
noncomputable def c1229M : Machine 4 := unpackMachine4 5942259217
noncomputable def c1229tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc001f000400010f3c33cf0c00040cf0c33c300f0000c000f0303c0ccf0
noncomputable def c1229tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3c10cf0703c1f330403c130f040cc1c3304c0c10030700c1f0304ccc1
noncomputable def c1229tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12289) c1229tlll c1229tllr
noncomputable def c1229tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf0d0fc34f30d0cc37330d03c34f00d00c34300d00034c00dcc034c30d
noncomputable def c1229tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcb003200f3703cd30f340ccdc333700cd3fc3400cd0c3343ccd
noncomputable def c1229tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212749) c1229tlrl c1229tlrr
noncomputable def c1229tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209857) c1229tll c1229tlr
noncomputable def c1229trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf320fcc80f32cccc8f332c3ccb033230cc8f0320c0cb303200cc83332
noncomputable def c1229trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303cc30f3c00cc00f3c03cf0f3e33cfb003e3fcc8003e03cf80033
noncomputable def c1229trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212786) c1229trll c1229trlr
noncomputable def c1229trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3030f30c3cc00f0003f000f00c3f3cf300fccccf3033cf0cf30f3cf03f3
noncomputable def c1229trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf33f3ccf0333f0ccf3333cc0cf0c33c00cfc3c3ccf0fc033f30cf
noncomputable def c1229trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3855) c1229trrl c1229trrr
noncomputable def c1229tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209139) c1229trl c1229trr
noncomputable def c1229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1229tl c1229tr
noncomputable def c1229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 6 3 2 0x3f30ccc00), c1229t⟩
theorem c1229tlll_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229tlll.values = true := by
  decide +kernel
theorem c1229tllr_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229tllr.values = true := by
  decide +kernel
theorem c1229tll_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12289) c1229tlll c1229tllr (by decide +kernel) c1229tlll_closed c1229tllr_closed
theorem c1229tlrl_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229tlrl.values = true := by
  decide +kernel
theorem c1229tlrr_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229tlrr.values = true := by
  decide +kernel
theorem c1229tlr_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212749) c1229tlrl c1229tlrr (by decide +kernel) c1229tlrl_closed c1229tlrr_closed
theorem c1229tl_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209857) c1229tll c1229tlr (by decide +kernel) c1229tll_closed c1229tlr_closed
theorem c1229trll_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229trll.values = true := by
  decide +kernel
theorem c1229trlr_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229trlr.values = true := by
  decide +kernel
theorem c1229trl_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212786) c1229trll c1229trlr (by decide +kernel) c1229trll_closed c1229trlr_closed
theorem c1229trrl_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229trrl.values = true := by
  decide +kernel
theorem c1229trrr_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229trrr.values = true := by
  decide +kernel
theorem c1229trr_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3855) c1229trrl c1229trrr (by decide +kernel) c1229trrl_closed c1229trrr_closed
theorem c1229tr_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209139) c1229trl c1229trr (by decide +kernel) c1229trl_closed c1229trr_closed
theorem c1229t_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1229tl c1229tr (by decide +kernel) c1229tl_closed c1229tr_closed
noncomputable def c1229 : VerifiedNonhalting4 := ⟨c1229M,
  GhostNGram.check_neverHalts c1229M c1229S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1229t_closed)⟩
noncomputable def c1230M : Machine 4 := unpackMachine4 8451059217
noncomputable def c1230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3033c3323c34c323cc80c1c30700100c0330cc04c0d
noncomputable def c1230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1230t⟩
theorem c1230t_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230t.values = true := by
  decide +kernel
noncomputable def c1230 : VerifiedNonhalting4 := ⟨c1230M,
  GhostNGram.check_neverHalts c1230M c1230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1230t_closed)⟩
noncomputable def c1231M : Machine 4 := unpackMachine4 9731059217
noncomputable def c1231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0cf0cc803230c8f3230340c1c30430100c3001cc04f0d
noncomputable def c1231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1231t⟩
theorem c1231t_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231t.values = true := by
  decide +kernel
noncomputable def c1231 : VerifiedNonhalting4 := ⟨c1231M,
  GhostNGram.check_neverHalts c1231M c1231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1231t_closed)⟩
noncomputable def c1232M : Machine 4 := unpackMachine4 11011059217
noncomputable def c1232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0cf30c83323ccb0c1303730100c30010304f0d
noncomputable def c1232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1232t⟩
theorem c1232t_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232t.values = true := by
  decide +kernel
noncomputable def c1232 : VerifiedNonhalting4 := ⟨c1232M,
  GhostNGram.check_neverHalts c1232M c1232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1232t_closed)⟩
noncomputable def c1233M : Machine 4 := unpackMachine4 12310259217
noncomputable def c1233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf0ccc0f33cc8c320cc830e30370c1330730100c30010304f0d
noncomputable def c1233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1233t⟩
theorem c1233t_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233t.values = true := by
  decide +kernel
noncomputable def c1233 : VerifiedNonhalting4 := ⟨c1233M,
  GhostNGram.check_neverHalts c1233M c1233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1233t_closed)⟩
noncomputable def c1234M : Machine 4 := unpackMachine4 12342259217
noncomputable def c1234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c1c304cc10f0730100c00f0c0040c1
noncomputable def c1234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0cf833303cc3323034f0d30c8f32
noncomputable def c1234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1234tl c1234tr
noncomputable def c1234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1234t⟩
theorem c1234tl_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tl.values = true := by
  decide +kernel
theorem c1234tr_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tr.values = true := by
  decide +kernel
theorem c1234t_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1234tl c1234tr (by decide +kernel) c1234tl_closed c1234tr_closed
noncomputable def c1234 : VerifiedNonhalting4 := ⟨c1234M,
  GhostNGram.check_neverHalts c1234M c1234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1234t_closed)⟩
noncomputable def c1235M : Machine 4 := unpackMachine4 14851059277
noncomputable def c1235tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330100070010c04f0c00c0c0cf033f0c
noncomputable def c1235tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf334f0dfc37c0dc30700d303730d
noncomputable def c1235tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1235tll c1235tlr
noncomputable def c1235trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33ccbf32c3c8332c0c8c32f0cb332
noncomputable def c1235trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff0ff33ffff333cfcf33fcc0ff
noncomputable def c1235tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c1235trl c1235trr
noncomputable def c1235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1235tl c1235tr
noncomputable def c1235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1235t⟩
theorem c1235tll_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235tll.values = true := by
  decide +kernel
theorem c1235tlr_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235tlr.values = true := by
  decide +kernel
theorem c1235tl_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1235tll c1235tlr (by decide +kernel) c1235tll_closed c1235tlr_closed
theorem c1235trl_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235trl.values = true := by
  decide +kernel
theorem c1235trr_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235trr.values = true := by
  decide +kernel
theorem c1235tr_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c1235trl c1235trr (by decide +kernel) c1235trl_closed c1235trr_closed
theorem c1235t_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1235tl c1235tr (by decide +kernel) c1235tl_closed c1235tr_closed
noncomputable def c1235 : VerifiedNonhalting4 := ⟨c1235M,
  GhostNGram.check_neverHalts c1235M c1235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1235t_closed)⟩
noncomputable def c1236M : Machine 4 := unpackMachine4 14851059337
noncomputable def c1236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3cc80f330c8c0d3c343320307001cc04c0c00c000c3c330c1
noncomputable def c1236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1236t⟩
theorem c1236t_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236t.values = true := by
  decide +kernel
noncomputable def c1236 : VerifiedNonhalting4 := ⟨c1236M,
  GhostNGram.check_neverHalts c1236M c1236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1236t_closed)⟩
noncomputable def c1237M : Machine 4 := unpackMachine4 14851059537
noncomputable def c1237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c0073010304f3c00c03f030f00fc
noncomputable def c1237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf3203ccc32cf04c0d3c34332
noncomputable def c1237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1237tl c1237tr
noncomputable def c1237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1237t⟩
theorem c1237tl_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tl.values = true := by
  decide +kernel
theorem c1237tr_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tr.values = true := by
  decide +kernel
theorem c1237t_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1237tl c1237tr (by decide +kernel) c1237tl_closed c1237tr_closed
noncomputable def c1237 : VerifiedNonhalting4 := ⟨c1237M,
  GhostNGram.check_neverHalts c1237M c1237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1237t_closed)⟩
noncomputable def c1238M : Machine 4 := unpackMachine4 17414259217
noncomputable def c1238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc304cc1c00730103070f00fc333000c303003c33f0
noncomputable def c1238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0ff303830e3c38c320cc8c0dcf04fc13c34f32
noncomputable def c1238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1238tl c1238tr
noncomputable def c1238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1238t⟩
theorem c1238tl_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tl.values = true := by
  decide +kernel
theorem c1238tr_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tr.values = true := by
  decide +kernel
theorem c1238t_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1238tl c1238tr (by decide +kernel) c1238tl_closed c1238tr_closed
noncomputable def c1238 : VerifiedNonhalting4 := ⟨c1238M,
  GhostNGram.check_neverHalts c1238M c1238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1238t_closed)⟩
noncomputable def c1239M : Machine 4 := unpackMachine4 17446259217
noncomputable def c1239tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc304301cc040c1f3c000100c3c30fcc3001
noncomputable def c1239tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf337f0dc334ccd0c3730dc034c0df034f0d
noncomputable def c1239tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1239tll c1239tlr
noncomputable def c1239trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fb3323ccbf3230cbc32ff34032c0c8332
noncomputable def c1239trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0ffc3fccffc3cccf33cfbf3e03cfcf3
noncomputable def c1239tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1239trl c1239trr
noncomputable def c1239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1239tl c1239tr
noncomputable def c1239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1239t⟩
theorem c1239tll_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239tll.values = true := by
  decide +kernel
theorem c1239tlr_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239tlr.values = true := by
  decide +kernel
theorem c1239tl_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1239tll c1239tlr (by decide +kernel) c1239tll_closed c1239tlr_closed
theorem c1239trl_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239trl.values = true := by
  decide +kernel
theorem c1239trr_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239trr.values = true := by
  decide +kernel
theorem c1239tr_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1239trl c1239trr (by decide +kernel) c1239trl_closed c1239trr_closed
theorem c1239t_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1239tl c1239tr (by decide +kernel) c1239tl_closed c1239tr_closed
noncomputable def c1239 : VerifiedNonhalting4 := ⟨c1239M,
  GhostNGram.check_neverHalts c1239M c1239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1239t_closed)⟩
noncomputable def c1240M : Machine 4 := unpackMachine4 21251059217
noncomputable def c1240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3cc80f330c8c0d3c343320f040c1c30700100c03f0cc073c1
noncomputable def c1240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1240t⟩
theorem c1240t_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240t.values = true := by
  decide +kernel
noncomputable def c1240 : VerifiedNonhalting4 := ⟨c1240M,
  GhostNGram.check_neverHalts c1240M c1240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1240t_closed)⟩
noncomputable def c1241M : Machine 4 := unpackMachine4 22531059217
noncomputable def c1241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0ff0cc8f0d30c8f32cf070c10f0730100c30010304c0d
noncomputable def c1241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1241t⟩
theorem c1241t_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241t.values = true := by
  decide +kernel
noncomputable def c1241 : VerifiedNonhalting4 := ⟨c1241M,
  GhostNGram.check_neverHalts c1241M c1241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1241t_closed)⟩
noncomputable def c1242M : Machine 4 := unpackMachine4 23811059217
noncomputable def c1242tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1307806a835001336ce0760f800035298520000d4a4004806481d0000000060000000032010260000d444004a9b381d
noncomputable def c1242tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4c28a6ce0d5f07a9b3835a41ea6ce0d690a006a835a41e01aa0d530a006a8357c2801aa0d5307a9b3835
noncomputable def c1242tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2132317481013) c1242tlll c1242tllr
noncomputable def c1242tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2603536935f0a4db3835a42936ce0d6907cdb3835a428a6ce0d5307cdb38357c1f36ce0d530a4db3835
noncomputable def c1242tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1201a9b0800029b3382000136cce0a148366da4d85203536934098366da4d83e0d9b69340000064382
noncomputable def c1242tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2265609198157) c1242tlrl c1242tlrr
noncomputable def c1242tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2133031860277) c1242tll c1242tlr
noncomputable def c1242trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7c1ea6cdb08004a9b36c24c1ea6cdb09f0a006a6c27c1e01a9b0a907806a6c24c2801a9b0a90a006a6c2
noncomputable def c1242trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4c2936cdb09f07cdb36c2a41f36cdb08004cdb36c24c28a6cdb09f0a29b36c2a428a6cdb09307cdb36c2
noncomputable def c1242trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2819555538626) c1242trll c1242trlr
noncomputable def c1242trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x852035366fc0980d4d9bf83e035366fc0000d4d9a7a42936cdb080000c874830000d99d20c000366d9a7
noncomputable def c1242trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8520d9b5f4c098366d7d383e0d9b5f4e0f80d4d7d383e0d9b66fe148366d9bf02603535f4e1480d4d7d3
noncomputable def c1242trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40859261375) c1242trrl c1242trrr
noncomputable def c1242tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2133069608642) c1242trl c1242trr
noncomputable def c1242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1307683759810) c1242tl c1242tr
noncomputable def c1242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x9b66a6cdb368d4d00d401900018000), (unpackWindows 11 3 5 0x14851f0a2614852107c0098520f7c1e983c0048000), c1242t⟩
theorem c1242tlll_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242tlll.values = true := by
  decide +kernel
theorem c1242tllr_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242tllr.values = true := by
  decide +kernel
theorem c1242tll_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2132317481013) c1242tlll c1242tllr (by decide +kernel) c1242tlll_closed c1242tllr_closed
theorem c1242tlrl_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242tlrl.values = true := by
  decide +kernel
theorem c1242tlrr_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242tlrr.values = true := by
  decide +kernel
theorem c1242tlr_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2265609198157) c1242tlrl c1242tlrr (by decide +kernel) c1242tlrl_closed c1242tlrr_closed
theorem c1242tl_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2133031860277) c1242tll c1242tlr (by decide +kernel) c1242tll_closed c1242tlr_closed
theorem c1242trll_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242trll.values = true := by
  decide +kernel
theorem c1242trlr_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242trlr.values = true := by
  decide +kernel
theorem c1242trl_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2819555538626) c1242trll c1242trlr (by decide +kernel) c1242trll_closed c1242trlr_closed
theorem c1242trrl_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242trrl.values = true := by
  decide +kernel
theorem c1242trrr_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242trrr.values = true := by
  decide +kernel
theorem c1242trr_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40859261375) c1242trrl c1242trrr (by decide +kernel) c1242trrl_closed c1242trrr_closed
theorem c1242tr_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2133069608642) c1242trl c1242trr (by decide +kernel) c1242trl_closed c1242trr_closed
theorem c1242t_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1307683759810) c1242tl c1242tr (by decide +kernel) c1242tl_closed c1242tr_closed
noncomputable def c1242 : VerifiedNonhalting4 := ⟨c1242M,
  GhostNGram.check_neverHalts c1242M c1242S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1242t_closed)⟩
noncomputable def c1243M : Machine 4 := unpackMachine4 3334267217
noncomputable def c1243tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc37f30d0cc34c30df0c37330d00c34c0c1f030400c1000c30030c0307030d
noncomputable def c1243tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf2c03c8f3320cccb3332fcccb033230ccbf0cdcc334f0cd00ccbc332
noncomputable def c1243tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1243tll c1243tlr
noncomputable def c1243trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3c0fccfcf30f3cf3cf3ff3cf0cf3333cfc00ef03c8c00e033cfccf3
noncomputable def c1243trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfccfff33c3ccf3333fcccfcf33ff3f30333f33f3f0fcc33f33cfcf0ccf
noncomputable def c1243tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50163) c1243trl c1243trr
noncomputable def c1243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c1243tl c1243tr
noncomputable def c1243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1243t⟩
theorem c1243tll_closed : every (GhostNGram.checkLocal c1243M c1243S 2) c1243tll.values = true := by
  decide +kernel
theorem c1243tlr_closed : every (GhostNGram.checkLocal c1243M c1243S 2) c1243tlr.values = true := by
  decide +kernel
theorem c1243tl_closed : every (GhostNGram.checkLocal c1243M c1243S 2) c1243tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1243tll c1243tlr (by decide +kernel) c1243tll_closed c1243tlr_closed
theorem c1243trl_closed : every (GhostNGram.checkLocal c1243M c1243S 2) c1243trl.values = true := by
  decide +kernel
theorem c1243trr_closed : every (GhostNGram.checkLocal c1243M c1243S 2) c1243trr.values = true := by
  decide +kernel
theorem c1243tr_closed : every (GhostNGram.checkLocal c1243M c1243S 2) c1243tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50163) c1243trl c1243trr (by decide +kernel) c1243trl_closed c1243trr_closed
theorem c1243t_closed : every (GhostNGram.checkLocal c1243M c1243S 2) c1243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c1243tl c1243tr (by decide +kernel) c1243tl_closed c1243tr_closed
noncomputable def c1243 : VerifiedNonhalting4 := ⟨c1243M,
  GhostNGram.check_neverHalts c1243M c1243S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1243t_closed)⟩
noncomputable def c1244M : Machine 4 := unpackMachine4 5894267217
noncomputable def c1244tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcc34f0cdccc37f00d0cc34f30d0c034c0c1f030400c1000c30030c0304f00d
noncomputable def c1244tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf003800f3303c8f332fcccbc0f20ccc8c332f0cc80332300cbc032c0ccb3332
noncomputable def c1244tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c1244tll c1244tlr
noncomputable def c1244trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfcf33f33f3cc3cf3cf3cffcf3333cc0cf3c33ccf0f30c3cf30f3fc3cfccf3
noncomputable def c1244trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfccfff33c3ccf3333fcccfcf33fc30f0333f030ffcfcc030f30c3f0ccf
noncomputable def c1244tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62451) c1244trl c1244trr
noncomputable def c1244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196851) c1244tl c1244tr
noncomputable def c1244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1244t⟩
theorem c1244tll_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244tll.values = true := by
  decide +kernel
theorem c1244tlr_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244tlr.values = true := by
  decide +kernel
theorem c1244tl_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c1244tll c1244tlr (by decide +kernel) c1244tll_closed c1244tlr_closed
theorem c1244trl_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244trl.values = true := by
  decide +kernel
theorem c1244trr_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244trr.values = true := by
  decide +kernel
theorem c1244tr_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62451) c1244trl c1244trr (by decide +kernel) c1244trl_closed c1244trr_closed
theorem c1244t_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196851) c1244tl c1244tr (by decide +kernel) c1244tl_closed c1244tr_closed
noncomputable def c1244 : VerifiedNonhalting4 := ⟨c1244M,
  GhostNGram.check_neverHalts c1244M c1244S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1244t_closed)⟩
noncomputable def c1245M : Machine 4 := unpackMachine4 9734267217
noncomputable def c1245tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x48064a1d9d2cd6b5b800000003201000188f080674b006d6e00000000060274500001809d2c000db8274b0dad6e0
noncomputable def c1245tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4e801b7164099e23ca3d001388f353673a0003c29000188f349413a0003c294ce8000f0a40998003a3d
noncomputable def c1245tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1282951709) c1245tlll c1245tllr
noncomputable def c1245tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x998f11a7d4ce8d6b716673a35adc5900263c469f673a0dadc599ce801b716413a0dadc594ce836b716413a35adc59
noncomputable def c1245tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x26988f1e4933a000050e0268000de4800000643820026dc469f4099b711a7d4ce6dc469f40004784382
noncomputable def c1245tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1321120897661) c1245tlrl c1245tlrr
noncomputable def c1245tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1321239764057) c1245tll c1245tlr
noncomputable def c1245trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x980788d204e8d6e2d1933a35b8b469ce8d6e2d1933a0db8b464ce801e2d1a73a0078b4604e836e2d1a73a0db8b46
noncomputable def c1245trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4ce83c47fc8099b5b88d24ce6d6e23493398db88d24ce601e23480098db88d2026636e2348009b5b88d2
noncomputable def c1245trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41205336274) c1245trll c1245trlr
noncomputable def c1245trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x123c4793c000708748300003c4793c09d3711ff202743c47fc933a3711ff20034dc47fc80000c87483
noncomputable def c1245trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1388fe7ac099e23f9d3000188fe7ac004806f9d30000dc4793c004b711e4f0266dc4793c004c78f9d3
noncomputable def c1245trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41220644431) c1245trrl c1245trrr
noncomputable def c1245tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3505463282) c1245trl c1245trr
noncomputable def c1245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 84289227590) c1245tl c1245tr
noncomputable def c1245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x623c6b7036e003c37111e22d6b46d6806d8f0801900018000), (unpackWindows 8 3 5 0x9ce899d013a26730266004c0048000), c1245t⟩
theorem c1245tlll_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245tlll.values = true := by
  decide +kernel
theorem c1245tllr_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245tllr.values = true := by
  decide +kernel
theorem c1245tll_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1282951709) c1245tlll c1245tllr (by decide +kernel) c1245tlll_closed c1245tllr_closed
theorem c1245tlrl_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245tlrl.values = true := by
  decide +kernel
theorem c1245tlrr_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245tlrr.values = true := by
  decide +kernel
theorem c1245tlr_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1321120897661) c1245tlrl c1245tlrr (by decide +kernel) c1245tlrl_closed c1245tlrr_closed
theorem c1245tl_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1321239764057) c1245tll c1245tlr (by decide +kernel) c1245tll_closed c1245tlr_closed
theorem c1245trll_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245trll.values = true := by
  decide +kernel
theorem c1245trlr_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245trlr.values = true := by
  decide +kernel
theorem c1245trl_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41205336274) c1245trll c1245trlr (by decide +kernel) c1245trll_closed c1245trlr_closed
theorem c1245trrl_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245trrl.values = true := by
  decide +kernel
theorem c1245trrr_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245trrr.values = true := by
  decide +kernel
theorem c1245trr_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41220644431) c1245trrl c1245trrr (by decide +kernel) c1245trrl_closed c1245trrr_closed
theorem c1245tr_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3505463282) c1245trl c1245trr (by decide +kernel) c1245trl_closed c1245trr_closed
theorem c1245t_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 84289227590) c1245tl c1245tr (by decide +kernel) c1245tl_closed c1245tr_closed
noncomputable def c1245 : VerifiedNonhalting4 := ⟨c1245M,
  GhostNGram.check_neverHalts c1245M c1245S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1245t_closed)⟩
noncomputable def c1246M : Machine 4 := unpackMachine4 12294267217
noncomputable def c1246tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x6438200011d36d84004da3af690266000e8f533a0003b294ce968f6ca4099c74da3d0012019287400c5a3a6f80000000c8067450ed1ee80000000060274500001809d15db47ba0004e9b6a1d
noncomputable def c1246tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x4e9af9d30013db4753c004806f9d3000168eb49c00036c748300011d6920c0048ed1d4f02691d35f6809980768d202671eda348000475ec264ce8000143809a00037924ce968e94d80000c87483
noncomputable def c1246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 110846850) c1246tl c1246tr
noncomputable def c1246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x168f6d1d47b6d36c01dbb688ed18e9a01900018000), (unpackWindows 4 3 5 0x4ce804cc0048000), c1246t⟩
theorem c1246tl_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246tl.values = true := by
  decide +kernel
theorem c1246tr_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246tr.values = true := by
  decide +kernel
theorem c1246t_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 110846850) c1246tl c1246tr (by decide +kernel) c1246tl_closed c1246tr_closed
noncomputable def c1246 : VerifiedNonhalting4 := ⟨c1246M,
  GhostNGram.check_neverHalts c1246M c1246S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1246t_closed)⟩
noncomputable def c1247M : Machine 4 := unpackMachine4 16134267217
noncomputable def c1247tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3323cccbf30d3c337f0cdf0304330d000c3003000304f30d
noncomputable def c1247tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3fff3f30f3fcfcff033cc33f3303cbc0f2f0038f3f3
noncomputable def c1247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258866) c1247tl c1247tr
noncomputable def c1247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c1247t⟩
theorem c1247tl_closed : every (GhostNGram.checkLocal c1247M c1247S 2) c1247tl.values = true := by
  decide +kernel
theorem c1247tr_closed : every (GhostNGram.checkLocal c1247M c1247S 2) c1247tr.values = true := by
  decide +kernel
theorem c1247t_closed : every (GhostNGram.checkLocal c1247M c1247S 2) c1247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258866) c1247tl c1247tr (by decide +kernel) c1247tl_closed c1247tr_closed
noncomputable def c1247 : VerifiedNonhalting4 := ⟨c1247M,
  GhostNGram.check_neverHalts c1247M c1247S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1247t_closed)⟩
noncomputable def c1248M : Machine 4 := unpackMachine4 18694267217
noncomputable def c1248tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf332fccc8f0cdf00c80332f0307f00d000c3003000304330d
noncomputable def c1248tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3fff33f0f3fcfcff033cc33f3f0038f0f3fc3ccf33f
noncomputable def c1248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c1248tl c1248tr
noncomputable def c1248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c1248t⟩
theorem c1248tl_closed : every (GhostNGram.checkLocal c1248M c1248S 2) c1248tl.values = true := by
  decide +kernel
theorem c1248tr_closed : every (GhostNGram.checkLocal c1248M c1248S 2) c1248tr.values = true := by
  decide +kernel
theorem c1248t_closed : every (GhostNGram.checkLocal c1248M c1248S 2) c1248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c1248tl c1248tr (by decide +kernel) c1248tl_closed c1248tr_closed
noncomputable def c1248 : VerifiedNonhalting4 := ⟨c1248M,
  GhostNGram.check_neverHalts c1248M c1248S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1248t_closed)⟩
noncomputable def c1249M : Machine 4 := unpackMachine4 777467217
noncomputable def c1249t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33cc33f33c3ccc0f2f003bf0f3f00c8330d3c33400c1000c30001fc0340332
noncomputable def c1249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c1249t⟩
theorem c1249t_closed : every (GhostNGram.checkLocal c1249M c1249S 2) c1249t.values = true := by
  decide +kernel
noncomputable def c1249 : VerifiedNonhalting4 := ⟨c1249M,
  GhostNGram.check_neverHalts c1249M c1249S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1249t_closed)⟩
noncomputable def c1250M : Machine 4 := unpackMachine4 783867217
noncomputable def c1250tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303cbc0f2c0ccbf0cd00ccbc332fcc34330dccc3400c1000c03001c0304f0cd
noncomputable def c1250tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3f3fcfcc33f33f3cffcf3ccfcc0cf3c33cc0033c003bc00ec00cfccf3
noncomputable def c1250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c1250tl c1250tr
noncomputable def c1250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c1250t⟩
theorem c1250tl_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250tl.values = true := by
  decide +kernel
theorem c1250tr_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250tr.values = true := by
  decide +kernel
theorem c1250t_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c1250tl c1250tr (by decide +kernel) c1250tl_closed c1250tr_closed
noncomputable def c1250 : VerifiedNonhalting4 := ⟨c1250M,
  GhostNGram.check_neverHalts c1250M c1250S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1250t_closed)⟩
noncomputable def c1251M : Machine 4 := unpackMachine4 790267217
noncomputable def c1251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf337032fc340cd3334c0df037c3000c0c300304f0d
noncomputable def c1251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcc0f333cfcf3c03830ecccb0f2003b30e
noncomputable def c1251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1251tl c1251tr
noncomputable def c1251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1251t⟩
theorem c1251tl_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251tl.values = true := by
  decide +kernel
theorem c1251tr_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251tr.values = true := by
  decide +kernel
theorem c1251t_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1251tl c1251tr (by decide +kernel) c1251tl_closed c1251tr_closed
noncomputable def c1251 : VerifiedNonhalting4 := ⟨c1251M,
  GhostNGram.check_neverHalts c1251M c1251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1251t_closed)⟩
noncomputable def c1252M : Machine 4 := unpackMachine4 793467217
noncomputable def c1252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32c0cbf0df034f0df3340c10034c0100c0001f004c0d
noncomputable def c1252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff303cccf3f3ccc0ef03800ecccb0f2c03b30e
noncomputable def c1252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1252tl c1252tr
noncomputable def c1252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1252t⟩
theorem c1252tl_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252tl.values = true := by
  decide +kernel
theorem c1252tr_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252tr.values = true := by
  decide +kernel
theorem c1252t_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1252tl c1252tr (by decide +kernel) c1252tl_closed c1252tr_closed
noncomputable def c1252 : VerifiedNonhalting4 := ⟨c1252M,
  GhostNGram.check_neverHalts c1252M c1252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1252t_closed)⟩
noncomputable def c1253M : Machine 4 := unpackMachine4 2079867217
noncomputable def c1253tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1f004f01fc0733000c30300cc0c01
noncomputable def c1253tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3332f3370320cc8f0df304c0df037f0d
noncomputable def c1253tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1253tll c1253tlr
noncomputable def c1253trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cc38f0efc3bc0e003b00e303830e
noncomputable def c1253trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fffcc00f303fcf3f0cc0f333ccff3
noncomputable def c1253tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1253trl c1253trr
noncomputable def c1253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1253tl c1253tr
noncomputable def c1253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1253t⟩
theorem c1253tll_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tll.values = true := by
  decide +kernel
theorem c1253tlr_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tlr.values = true := by
  decide +kernel
theorem c1253tl_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1253tll c1253tlr (by decide +kernel) c1253tll_closed c1253tlr_closed
theorem c1253trl_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253trl.values = true := by
  decide +kernel
theorem c1253trr_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253trr.values = true := by
  decide +kernel
theorem c1253tr_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1253trl c1253trr (by decide +kernel) c1253trl_closed c1253trr_closed
theorem c1253t_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1253tl c1253tr (by decide +kernel) c1253tl_closed c1253tr_closed
noncomputable def c1253 : VerifiedNonhalting4 := ⟨c1253M,
  GhostNGram.check_neverHalts c1253M c1253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1253t_closed)⟩
noncomputable def c1254M : Machine 4 := unpackMachine4 806267217
noncomputable def c1254tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30332fc3340332f033400cdc0334f0cdccc3700c10cc373030000c0303000307f30d
noncomputable def c1254tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfcff3f30cfccfcf3ff3cf33f3c33cfc03e033cc003e303cbc0f2c00fbccf3
noncomputable def c1254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246578) c1254tl c1254tr
noncomputable def c1254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c1254t⟩
theorem c1254tl_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254tl.values = true := by
  decide +kernel
theorem c1254tr_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254tr.values = true := by
  decide +kernel
theorem c1254t_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246578) c1254tl c1254tr (by decide +kernel) c1254tl_closed c1254tr_closed
noncomputable def c1254 : VerifiedNonhalting4 := ⟨c1254M,
  GhostNGram.check_neverHalts c1254M c1254S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1254t_closed)⟩
noncomputable def c1255M : Machine 4 := unpackMachine4 8492667217
noncomputable def c1255tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x19a3ec94098800393500019a3c804004806491d0013479247400067347d800139cd1f60098e7347c80000000060009880f47c800127cd1f600000003201
noncomputable def c1255tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2c7cd16f809b1f345be02659a3da4809b00f45be4c647cd16f800051e43824c64000163a325800038200127a3ed14004e68fb4500000190e080990003692
noncomputable def c1255tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41043949877) c1255tll c1255tlr
noncomputable def c1255trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5979ce7349365e739cd205967ce73493659f39cd28c979ce734816580f9cd24d9603e73493658007cd2002d9cd16f809b67345be8c9603e734a3259f39cd2
noncomputable def c1255trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4806d8cb001347b632d3196739a2f002d9ce68bc09b6739a2f4c647ce68bc00b1f39a2f0000f21d20d3190007a2f026c03e68bc09b1f39a2f
noncomputable def c1255tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 13137027) c1255trl c1255trr
noncomputable def c1255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1312489162174) c1255tl c1255tr
noncomputable def c1255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xce727ce407ce7343e6803d33478007a3c801900018000), (unpackWindows 6 3 5 0x9b00164c6404c40048000), c1255t⟩
theorem c1255tll_closed : every (GhostNGram.checkLocal c1255M c1255S 2) c1255tll.values = true := by
  decide +kernel
theorem c1255tlr_closed : every (GhostNGram.checkLocal c1255M c1255S 2) c1255tlr.values = true := by
  decide +kernel
theorem c1255tl_closed : every (GhostNGram.checkLocal c1255M c1255S 2) c1255tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41043949877) c1255tll c1255tlr (by decide +kernel) c1255tll_closed c1255tlr_closed
theorem c1255trl_closed : every (GhostNGram.checkLocal c1255M c1255S 2) c1255trl.values = true := by
  decide +kernel
theorem c1255trr_closed : every (GhostNGram.checkLocal c1255M c1255S 2) c1255trr.values = true := by
  decide +kernel
theorem c1255tr_closed : every (GhostNGram.checkLocal c1255M c1255S 2) c1255tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 13137027) c1255trl c1255trr (by decide +kernel) c1255trl_closed c1255trr_closed
theorem c1255t_closed : every (GhostNGram.checkLocal c1255M c1255S 2) c1255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1312489162174) c1255tl c1255tr (by decide +kernel) c1255tl_closed c1255tr_closed
noncomputable def c1255 : VerifiedNonhalting4 := ⟨c1255M,
  GhostNGram.check_neverHalts c1255M c1255S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1255t_closed)⟩
noncomputable def c1256M : Machine 4 := unpackMachine4 815867217
noncomputable def c1256tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03e3c3340332303c800c1000c0f001fc004330d
noncomputable def c1256tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f3fc0cc0cf30cfcf3033cc0f8f03efc0f8f033
noncomputable def c1256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c1256tl c1256tr
noncomputable def c1256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c1256t⟩
theorem c1256tl_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256tl.values = true := by
  decide +kernel
theorem c1256tr_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256tr.values = true := by
  decide +kernel
theorem c1256t_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c1256tl c1256tr (by decide +kernel) c1256tl_closed c1256tr_closed
noncomputable def c1256 : VerifiedNonhalting4 := ⟨c1256M,
  GhostNGram.check_neverHalts c1256M c1256S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1256t_closed)⟩
noncomputable def c1257M : Machine 4 := unpackMachine4 822267217
noncomputable def c1257tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff343cd3f37f0df034f0df3343c1ffc00c10fc003033c3cf03fc0c0d
noncomputable def c1257tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3f3ccff303cc3fecff8cf303fb03eccfb0f20ccb332cfcb0fe
noncomputable def c1257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1257tl c1257tr
noncomputable def c1257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1257t⟩
theorem c1257tl_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257tl.values = true := by
  decide +kernel
theorem c1257tr_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257tr.values = true := by
  decide +kernel
theorem c1257t_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1257tl c1257tr (by decide +kernel) c1257tl_closed c1257tr_closed
noncomputable def c1257 : VerifiedNonhalting4 := ⟨c1257M,
  GhostNGram.check_neverHalts c1257M c1257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1257t_closed)⟩
noncomputable def c1258M : Machine 4 := unpackMachine4 825467217
noncomputable def c1258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30320cc8ccdfc340cdf334c0df034cc100c00c1f304f0d
noncomputable def c1258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff303cccf3f3cf33e3cfb03ec3c803e0cfbf3e
noncomputable def c1258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1258tl c1258tr
noncomputable def c1258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1258t⟩
theorem c1258tl_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258tl.values = true := by
  decide +kernel
theorem c1258tr_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258tr.values = true := by
  decide +kernel
theorem c1258t_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1258tl c1258tr (by decide +kernel) c1258tl_closed c1258tr_closed
noncomputable def c1258 : VerifiedNonhalting4 := ⟨c1258M,
  GhostNGram.check_neverHalts c1258M c1258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1258t_closed)⟩
noncomputable def c1259M : Machine 4 := unpackMachine4 4614275217
noncomputable def c1259tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x95910000002835644a240000004012a3589000000100400000000000c40144a79800000f3da0959e6000003cf680000000000000c01644a70000000f102a359c0000003c41559e6000003cf68
noncomputable def c1259tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x25644a00000f69c4955678000f3da6145559e0003cf6985555678000f3da6155559100000f28f5644a78000f3da610000090000c4587495564400003ca3d45559100000f28f4025678000f3da61
noncomputable def c1259tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1604592909837932061) c1259tlll c1259tllr
noncomputable def c1259tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x59128c0000001c0895555403cf6968545555500f3da5a1555555403cf6968555645500f3da5a1402555403cf6968544a8d600000f69c400095403cf6968525645500f3da5a1564555403cf69685
noncomputable def c1259tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x25559e0003da6139555644000f6932a59129e0003da6138025678000f6984e0095910003da4ca8955644000f6932a25644a0000047099559128000011c2644a8d60000047099155644000f6932a
noncomputable def c1259tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 3213058) c1259tlrl c1259tlrr
noncomputable def c1259tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1538281088689101425) c1259tll c1259tlr
noncomputable def c1259trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x55555600f3da85e964555803cf6a17a25555600f3da85e915555803cf6a17a55644a00f3da85e800095803cf6a17a55559e0003da6139644a8c000f6935a25644a00f3da85e802555803cf6a17a
noncomputable def c1259trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x55644a00000030fd555644f3da8552b25644a0000078ccd55912800001e3330095913cf6a154ac955644f3da8552b44a8d6000000240c00000000c41c903000256000003444d155644f3da8552b
noncomputable def c1259trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 673589960233715971) c1259trll c1259trlr
noncomputable def c1259trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x95553cf6a1556c000954f3da8555b2564553cf6a1556d559154f3da8555b45555600f693791d55555803da4de4700955600f693791d64555803da4de4725555600f693791c000024f3da8555b
noncomputable def c1259trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x55644a00f6937a3d155558000f3d16b5555560003cf45ac95912803da4de8f0095560003cf45ad645558000f3d16b2555553cf6a1556d155554f3da8555b5555553cf6a1556c955558000f3d16b
noncomputable def c1259trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1604782641052669275) c1259trrl c1259trrr
noncomputable def c1259tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 164378022567495) c1259trl c1259trr
noncomputable def c1259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1249018271134816334) c1259tl c1259tr
noncomputable def c1259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 4 6 0xf3da0003da0003cf00000f0000c4000003000000), (unpackWindows 29 4 6 0x5912a355559e45559e25559e00959e59129e44a8d655555645555625555659155600955600025655555545555525555559155500955555645525645500025555559145559125559100959155644a25644a000009000000), c1259t⟩
theorem c1259tlll_closed : every (GhostNGram.checkLocal c1259M c1259S 3) c1259tlll.values = true := by
  decide +kernel
theorem c1259tllr_closed : every (GhostNGram.checkLocal c1259M c1259S 3) c1259tllr.values = true := by
  decide +kernel
theorem c1259tll_closed : every (GhostNGram.checkLocal c1259M c1259S 3) c1259tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1604592909837932061) c1259tlll c1259tllr (by decide +kernel) c1259tlll_closed c1259tllr_closed
theorem c1259tlrl_closed : every (GhostNGram.checkLocal c1259M c1259S 3) c1259tlrl.values = true := by
  decide +kernel
theorem c1259tlrr_closed : every (GhostNGram.checkLocal c1259M c1259S 3) c1259tlrr.values = true := by
  decide +kernel
theorem c1259tlr_closed : every (GhostNGram.checkLocal c1259M c1259S 3) c1259tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 3213058) c1259tlrl c1259tlrr (by decide +kernel) c1259tlrl_closed c1259tlrr_closed
theorem c1259tl_closed : every (GhostNGram.checkLocal c1259M c1259S 3) c1259tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1538281088689101425) c1259tll c1259tlr (by decide +kernel) c1259tll_closed c1259tlr_closed
theorem c1259trll_closed : every (GhostNGram.checkLocal c1259M c1259S 3) c1259trll.values = true := by
  decide +kernel
theorem c1259trlr_closed : every (GhostNGram.checkLocal c1259M c1259S 3) c1259trlr.values = true := by
  decide +kernel
theorem c1259trl_closed : every (GhostNGram.checkLocal c1259M c1259S 3) c1259trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 673589960233715971) c1259trll c1259trlr (by decide +kernel) c1259trll_closed c1259trlr_closed
theorem c1259trrl_closed : every (GhostNGram.checkLocal c1259M c1259S 3) c1259trrl.values = true := by
  decide +kernel
theorem c1259trrr_closed : every (GhostNGram.checkLocal c1259M c1259S 3) c1259trrr.values = true := by
  decide +kernel
theorem c1259trr_closed : every (GhostNGram.checkLocal c1259M c1259S 3) c1259trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1604782641052669275) c1259trrl c1259trrr (by decide +kernel) c1259trrl_closed c1259trrr_closed
theorem c1259tr_closed : every (GhostNGram.checkLocal c1259M c1259S 3) c1259tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 164378022567495) c1259trl c1259trr (by decide +kernel) c1259trl_closed c1259trr_closed
theorem c1259t_closed : every (GhostNGram.checkLocal c1259M c1259S 3) c1259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1249018271134816334) c1259tl c1259tr (by decide +kernel) c1259tl_closed c1259tr_closed
noncomputable def c1259 : VerifiedNonhalting4 := ⟨c1259M,
  GhostNGram.check_neverHalts c1259M c1259S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1259t_closed)⟩
noncomputable def c1260M : Machine 4 := unpackMachine4 8454275217
noncomputable def c1260tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c3000cc30c30330c03c300c0c33030000c30030300c00c30
noncomputable def c1260tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0fc300f0033c30cf00fcc33f300ccc33330c3cc000f0
noncomputable def c1260tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197424) c1260tlll c1260tllr
noncomputable def c1260tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccc1cf30430c1cc3040cc1cfc0400c1cc0073c01ccc04c0c1
noncomputable def c1260tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc34330dccc343f0dcff07300d30f0733c133f073c0d
noncomputable def c1260tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c1260tlrl c1260tlrr
noncomputable def c1260tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200688) c1260tll c1260tlr
noncomputable def c1260trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3333203ccb3fcd00cc83332333373ccd3033730cd0333733cd
noncomputable def c1260trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cccc033330ccc33300c38c30ecfcc8c00e33038cf0e
noncomputable def c1260trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c1260trll c1260trlr
noncomputable def c1260trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3303cc00f0303f0c0f33fcc000f033ccccf330fcf000f
noncomputable def c1260trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f3c0ccf3333cc3cfc3c3ccf0fc0c3cc30f03c3cc0cf
noncomputable def c1260trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 783) c1260trrl c1260trrr
noncomputable def c1260tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c1260trl c1260trr
noncomputable def c1260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1260tl c1260tr
noncomputable def c1260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1260t⟩
theorem c1260tlll_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260tlll.values = true := by
  decide +kernel
theorem c1260tllr_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260tllr.values = true := by
  decide +kernel
theorem c1260tll_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197424) c1260tlll c1260tllr (by decide +kernel) c1260tlll_closed c1260tllr_closed
theorem c1260tlrl_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260tlrl.values = true := by
  decide +kernel
theorem c1260tlrr_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260tlrr.values = true := by
  decide +kernel
theorem c1260tlr_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c1260tlrl c1260tlrr (by decide +kernel) c1260tlrl_closed c1260tlrr_closed
theorem c1260tl_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200688) c1260tll c1260tlr (by decide +kernel) c1260tll_closed c1260tlr_closed
theorem c1260trll_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260trll.values = true := by
  decide +kernel
theorem c1260trlr_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260trlr.values = true := by
  decide +kernel
theorem c1260trl_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c1260trll c1260trlr (by decide +kernel) c1260trll_closed c1260trlr_closed
theorem c1260trrl_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260trrl.values = true := by
  decide +kernel
theorem c1260trrr_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260trrr.values = true := by
  decide +kernel
theorem c1260trr_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 783) c1260trrl c1260trrr (by decide +kernel) c1260trrl_closed c1260trrr_closed
theorem c1260tr_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c1260trl c1260trr (by decide +kernel) c1260trl_closed c1260trr_closed
theorem c1260t_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1260tl c1260tr (by decide +kernel) c1260tl_closed c1260tr_closed
noncomputable def c1260 : VerifiedNonhalting4 := ⟨c1260M,
  GhostNGram.check_neverHalts c1260M c1260S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1260t_closed)⟩
noncomputable def c1261M : Machine 4 := unpackMachine4 21254275217
noncomputable def c1261tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcffc0cff00ffc00ff00cfc333f0c3fc303f0cf3c003f0cc3c00030c00c030f00f3c0c3f0
noncomputable def c1261tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccf3403cd30f3730cd0fc373f0dcf334330dcff07300d33f0400c1303040fc10ff07330d
noncomputable def c1261tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208897) c1261tll c1261tlr
noncomputable def c1261trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30fcc0cf3333ccc03303c38cf0e303cf3f3203cc83f320ccc8cfcdcff340332cccc8c00e
noncomputable def c1261trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfff03fff0fffc0ffcccff00ffcc3ff033ff00ff303fccf3f300fcc33f003ff0cff
noncomputable def c1261tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53235) c1261trl c1261trr
noncomputable def c1261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1261tl c1261tr
noncomputable def c1261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1261t⟩
theorem c1261tll_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261tll.values = true := by
  decide +kernel
theorem c1261tlr_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261tlr.values = true := by
  decide +kernel
theorem c1261tl_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208897) c1261tll c1261tlr (by decide +kernel) c1261tll_closed c1261tlr_closed
theorem c1261trl_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261trl.values = true := by
  decide +kernel
theorem c1261trr_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261trr.values = true := by
  decide +kernel
theorem c1261tr_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53235) c1261trl c1261trr (by decide +kernel) c1261trl_closed c1261trr_closed
theorem c1261t_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1261tl c1261tr (by decide +kernel) c1261tl_closed c1261tr_closed
noncomputable def c1261 : VerifiedNonhalting4 := ⟨c1261M,
  GhostNGram.check_neverHalts c1261M c1261S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1261t_closed)⟩
noncomputable def c1262M : Machine 4 := unpackMachine4 23814275217
noncomputable def c1262tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f2cccc803f200cc833cd0ff3433320cc34c0c1cc0373001000c3003000307330d
noncomputable def c1262tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfff30ffc0fff033fc0ff3303fcccff033ccc033303cf3ff203fc83ff230038ccf3
noncomputable def c1262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c1262tl c1262tr
noncomputable def c1262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 4 3 2 0xcc3300), c1262t⟩
theorem c1262tl_closed : every (GhostNGram.checkLocal c1262M c1262S 2) c1262tl.values = true := by
  decide +kernel
theorem c1262tr_closed : every (GhostNGram.checkLocal c1262M c1262S 2) c1262tr.values = true := by
  decide +kernel
theorem c1262t_closed : every (GhostNGram.checkLocal c1262M c1262S 2) c1262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c1262tl c1262tr (by decide +kernel) c1262tl_closed c1262tr_closed
noncomputable def c1262 : VerifiedNonhalting4 := ⟨c1262M,
  GhostNGram.check_neverHalts c1262M c1262S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1262t_closed)⟩
noncomputable def c1263M : Machine 4 := unpackMachine4 777475217
noncomputable def c1263tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00cbf00d0cc34c03200307300d000c30001cc004f00d
noncomputable def c1263tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cf30f33c3cff0f3f00ccc0f33003bc00e300cc30f3
noncomputable def c1263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1263tl c1263tr
noncomputable def c1263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1263t⟩
theorem c1263tl_closed : every (GhostNGram.checkLocal c1263M c1263S 2) c1263tl.values = true := by
  decide +kernel
theorem c1263tr_closed : every (GhostNGram.checkLocal c1263M c1263S 2) c1263tr.values = true := by
  decide +kernel
theorem c1263t_closed : every (GhostNGram.checkLocal c1263M c1263S 2) c1263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1263tl c1263tr (by decide +kernel) c1263tl_closed c1263tr_closed
noncomputable def c1263 : VerifiedNonhalting4 := ⟨c1263M,
  GhostNGram.check_neverHalts c1263M c1263S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1263t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part142
