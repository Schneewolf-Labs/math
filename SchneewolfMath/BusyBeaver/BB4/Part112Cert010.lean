import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part112
noncomputable def c1223M : Machine 4 := unpackMachine4 846609377
noncomputable def c1223tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30320f3373ccdcc3340cc10c3340ccd30c30f33000c300330000c0f0300ccc000c1
noncomputable def c1223tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccf3303cc0cf3300cf330e000cc00f300c38300ecc03b3c32030c83c3200038330e
noncomputable def c1223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1223tl c1223tr
noncomputable def c1223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1223t⟩
theorem c1223tl_closed : every (GhostNGram.checkLocal c1223M c1223S 2) c1223tl.values = true := by
  decide +kernel
theorem c1223tr_closed : every (GhostNGram.checkLocal c1223M c1223S 2) c1223tr.values = true := by
  decide +kernel
theorem c1223t_closed : every (GhostNGram.checkLocal c1223M c1223S 2) c1223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1223tl c1223tr (by decide +kernel) c1223tl_closed c1223tr_closed
noncomputable def c1223 : VerifiedNonhalting4 := ⟨c1223M,
  GhostNGram.check_neverHalts c1223M c1223S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1223t_closed)⟩
noncomputable def c1224M : Machine 4 := unpackMachine4 846609397
noncomputable def c1224tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x304030c03c30f3f0000c0f0303c3c0fff0
noncomputable def c1224tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cc000e000cc33320cf343fcd0c0c83f32
noncomputable def c1224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1224tl c1224tr
noncomputable def c1224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c1224t⟩
theorem c1224tl_closed : every (GhostNGram.checkLocal c1224M c1224S 2) c1224tl.values = true := by
  decide +kernel
theorem c1224tr_closed : every (GhostNGram.checkLocal c1224M c1224S 2) c1224tr.values = true := by
  decide +kernel
theorem c1224t_closed : every (GhostNGram.checkLocal c1224M c1224S 2) c1224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1224tl c1224tr (by decide +kernel) c1224tl_closed c1224tr_closed
noncomputable def c1224 : VerifiedNonhalting4 := ⟨c1224M,
  GhostNGram.check_neverHalts c1224M c1224S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1224t_closed)⟩
noncomputable def c1225M : Machine 4 := unpackMachine4 846609457
noncomputable def c1225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0380333334c3200380c1c30433c00c3c30ccf0cc1
noncomputable def c1225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1225t⟩
theorem c1225t_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225t.values = true := by
  decide +kernel
noncomputable def c1225 : VerifiedNonhalting4 := ⟨c1225M,
  GhostNGram.check_neverHalts c1225M c1225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1225t_closed)⟩
noncomputable def c1226M : Machine 4 := unpackMachine4 846609477
noncomputable def c1226t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3c800ef0cbccd30c8cf20304f3cfcf3c3c00c3c300cf0ccd
noncomputable def c1226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1226t⟩
theorem c1226t_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226t.values = true := by
  decide +kernel
noncomputable def c1226 : VerifiedNonhalting4 := ⟨c1226M,
  GhostNGram.check_neverHalts c1226M c1226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1226t_closed)⟩
noncomputable def c1227M : Machine 4 := unpackMachine4 846609497
noncomputable def c1227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc307f3c030733c00c3c300cf0f3c
noncomputable def c1227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf03333cfc0ef334c320038033
noncomputable def c1227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1227tl c1227tr
noncomputable def c1227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1227t⟩
theorem c1227tl_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227tl.values = true := by
  decide +kernel
theorem c1227tr_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227tr.values = true := by
  decide +kernel
theorem c1227t_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1227tl c1227tr (by decide +kernel) c1227tl_closed c1227tr_closed
noncomputable def c1227 : VerifiedNonhalting4 := ⟨c1227M,
  GhostNGram.check_neverHalts c1227M c1227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1227t_closed)⟩
noncomputable def c1228M : Machine 4 := unpackMachine4 846609557
noncomputable def c1228tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3073cc1033070cc133304c33c00304033c000c0f030c0cf300c1
noncomputable def c1228tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf00f330c380033300cc300e00c3b3032cc33430320003b030e
noncomputable def c1228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1228tl c1228tr
noncomputable def c1228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c1228t⟩
theorem c1228tl_closed : every (GhostNGram.checkLocal c1228M c1228S 2) c1228tl.values = true := by
  decide +kernel
theorem c1228tr_closed : every (GhostNGram.checkLocal c1228M c1228S 2) c1228tr.values = true := by
  decide +kernel
theorem c1228t_closed : every (GhostNGram.checkLocal c1228M c1228S 2) c1228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1228tl c1228tr (by decide +kernel) c1228tl_closed c1228tr_closed
noncomputable def c1228 : VerifiedNonhalting4 := ⟨c1228M,
  GhostNGram.check_neverHalts c1228M c1228S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1228t_closed)⟩
noncomputable def c1229M : Machine 4 := unpackMachine4 846609597
noncomputable def c1229tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3b300ecc3343032cc0cbc33c00304033c000c0f03030cf030cd
noncomputable def c1229tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcf3ff3cc0cf30f3cf3cf3300ccc0f33cc3bf30e000cfc0f3
noncomputable def c1229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c1229tl c1229tr
noncomputable def c1229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1229t⟩
theorem c1229tl_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229tl.values = true := by
  decide +kernel
theorem c1229tr_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229tr.values = true := by
  decide +kernel
theorem c1229t_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c1229tl c1229tr (by decide +kernel) c1229tl_closed c1229tr_closed
noncomputable def c1229 : VerifiedNonhalting4 := ⟨c1229M,
  GhostNGram.check_neverHalts c1229M c1229S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1229t_closed)⟩
noncomputable def c1230M : Machine 4 := unpackMachine4 846617237
noncomputable def c1230tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30700c1c3c04cc0103c04cf0103004c00c0c330f030000c300300c3c30c01
noncomputable def c1230tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3000e000cf03f2c0cc803f20003b03cd0c0c830cd00c37030d00f340332
noncomputable def c1230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49345) c1230tl c1230tr
noncomputable def c1230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xccc00), c1230t⟩
theorem c1230tl_closed : every (GhostNGram.checkLocal c1230M c1230S 2) c1230tl.values = true := by
  decide +kernel
theorem c1230tr_closed : every (GhostNGram.checkLocal c1230M c1230S 2) c1230tr.values = true := by
  decide +kernel
theorem c1230t_closed : every (GhostNGram.checkLocal c1230M c1230S 2) c1230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49345) c1230tl c1230tr (by decide +kernel) c1230tl_closed c1230tr_closed
noncomputable def c1230 : VerifiedNonhalting4 := ⟨c1230M,
  GhostNGram.check_neverHalts c1230M c1230S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1230t_closed)⟩
noncomputable def c1231M : Machine 4 := unpackMachine4 846617257
noncomputable def c1231tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0040c013000430cccc33030010c03030f0cc3c33030000c030303c0c3300c
noncomputable def c1231tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f01cfc070f01ccc040f0133c07030130c073c01330043c0100c043301
noncomputable def c1231tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199681) c1231tll c1231tlr
noncomputable def c1231trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303cd30f3730cd3033430cd00f34c30d00334030dc0304c00dc0c3700cd
noncomputable def c1231trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xe000cf03f2303c803f230fc8c332003c80332300c83032c0ccb00f2
noncomputable def c1231tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c1231trl c1231trr
noncomputable def c1231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1231tl c1231tr
noncomputable def c1231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 5 3 2 0x330ccc00), c1231t⟩
theorem c1231tll_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231tll.values = true := by
  decide +kernel
theorem c1231tlr_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231tlr.values = true := by
  decide +kernel
theorem c1231tl_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199681) c1231tll c1231tlr (by decide +kernel) c1231tll_closed c1231tlr_closed
theorem c1231trl_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231trl.values = true := by
  decide +kernel
theorem c1231trr_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231trr.values = true := by
  decide +kernel
theorem c1231tr_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c1231trl c1231trr (by decide +kernel) c1231trl_closed c1231trr_closed
theorem c1231t_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1231tl c1231tr (by decide +kernel) c1231tl_closed c1231tr_closed
noncomputable def c1231 : VerifiedNonhalting4 := ⟨c1231M,
  GhostNGram.check_neverHalts c1231M c1231S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1231t_closed)⟩
noncomputable def c1232M : Machine 4 := unpackMachine4 846617277
noncomputable def c1232tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300c100c34cf0103c070f01003040c01c300430f0000c0f0300c330cc01
noncomputable def c1232tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0033c0fc8000e300380332c0ccb03cd0c33403cd0c0c803f2
noncomputable def c1232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197389) c1232tl c1232tr
noncomputable def c1232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xccc00), c1232t⟩
theorem c1232tl_closed : every (GhostNGram.checkLocal c1232M c1232S 2) c1232tl.values = true := by
  decide +kernel
theorem c1232tr_closed : every (GhostNGram.checkLocal c1232M c1232S 2) c1232tr.values = true := by
  decide +kernel
theorem c1232t_closed : every (GhostNGram.checkLocal c1232M c1232S 2) c1232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197389) c1232tl c1232tr (by decide +kernel) c1232tl_closed c1232tr_closed
noncomputable def c1232 : VerifiedNonhalting4 := ⟨c1232M,
  GhostNGram.check_neverHalts c1232M c1232S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1232t_closed)⟩
noncomputable def c1233M : Machine 4 := unpackMachine4 846617337
noncomputable def c1233tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0ffc0fff00cfc03cf03f3c0f3f00c3c0f3303fcc00c30000c0f0303f0c0f0f0
noncomputable def c1233tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33cc0f330fccc0c3303f0c3fc30f0cc3cc30030c0cc303c0c3c0300c0c3f0300f0c
noncomputable def c1233tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c1233tll c1233tlr
noncomputable def c1233trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c320ff3430320cf343ccd00f340fcd03c3400c100c340c010ff30ffcc03c0430cd
noncomputable def c1233trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf33030cc0333030383ff20003800330cfc83cf200fc83f320ccc80f320c3c80ff2
noncomputable def c1233tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1233trl c1233trr
noncomputable def c1233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c1233tl c1233tr
noncomputable def c1233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1233t⟩
theorem c1233tll_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233tll.values = true := by
  decide +kernel
theorem c1233tlr_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233tlr.values = true := by
  decide +kernel
theorem c1233tl_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c1233tll c1233tlr (by decide +kernel) c1233tll_closed c1233tlr_closed
theorem c1233trl_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233trl.values = true := by
  decide +kernel
theorem c1233trr_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233trr.values = true := by
  decide +kernel
theorem c1233tr_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1233trl c1233trr (by decide +kernel) c1233trl_closed c1233trr_closed
theorem c1233t_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c1233tl c1233tr (by decide +kernel) c1233tl_closed c1233tr_closed
noncomputable def c1233 : VerifiedNonhalting4 := ⟨c1233M,
  GhostNGram.check_neverHalts c1233M c1233S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1233t_closed)⟩
noncomputable def c1234M : Machine 4 := unpackMachine4 846617377
noncomputable def c1234tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0040c01c3004cc01cc3c030cc000c0f0300c3c330cc
noncomputable def c1234tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c3700c100c37030d0fc073f0103c070f0133c0400c1
noncomputable def c1234tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211969) c1234tll c1234tlr
noncomputable def c1234trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc80332c0cc8c33230f343032cc33403cdc0f373032
noncomputable def c1234trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03cc0033300cc00f300c3b030e30fc8000e0c038c30e
noncomputable def c1234tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c1234trl c1234trr
noncomputable def c1234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1234tl c1234tr
noncomputable def c1234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 5 3 2 0x330ccc00), c1234t⟩
theorem c1234tll_closed : every (GhostNGram.checkLocal c1234M c1234S 2) c1234tll.values = true := by
  decide +kernel
theorem c1234tlr_closed : every (GhostNGram.checkLocal c1234M c1234S 2) c1234tlr.values = true := by
  decide +kernel
theorem c1234tl_closed : every (GhostNGram.checkLocal c1234M c1234S 2) c1234tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211969) c1234tll c1234tlr (by decide +kernel) c1234tll_closed c1234tlr_closed
theorem c1234trl_closed : every (GhostNGram.checkLocal c1234M c1234S 2) c1234trl.values = true := by
  decide +kernel
theorem c1234trr_closed : every (GhostNGram.checkLocal c1234M c1234S 2) c1234trr.values = true := by
  decide +kernel
theorem c1234tr_closed : every (GhostNGram.checkLocal c1234M c1234S 2) c1234tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c1234trl c1234trr (by decide +kernel) c1234trl_closed c1234trr_closed
theorem c1234t_closed : every (GhostNGram.checkLocal c1234M c1234S 2) c1234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1234tl c1234tr (by decide +kernel) c1234tl_closed c1234tr_closed
noncomputable def c1234 : VerifiedNonhalting4 := ⟨c1234M,
  GhostNGram.check_neverHalts c1234M c1234S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1234t_closed)⟩
noncomputable def c1235M : Machine 4 := unpackMachine4 846617457
noncomputable def c1235tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3f0303ccc0f030fc3c0c030f0000c03030cc0c330f0
noncomputable def c1235tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0034ff0100304000d00c04f3013c0040c013f0040f01
noncomputable def c1235tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1) c1235tll c1235tlr
noncomputable def c1235trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0f3430cdcc33403cdf0c3400cdcc034f00d00c37c0cd
noncomputable def c1235trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc03f2f0fc8000ef0cc800f2f00c8303200ccbc0f2
noncomputable def c1235tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1235trl c1235trr
noncomputable def c1235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c1235tl c1235tr
noncomputable def c1235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 5 3 2 0xfcc3f00), c1235t⟩
theorem c1235tll_closed : every (GhostNGram.checkLocal c1235M c1235S 2) c1235tll.values = true := by
  decide +kernel
theorem c1235tlr_closed : every (GhostNGram.checkLocal c1235M c1235S 2) c1235tlr.values = true := by
  decide +kernel
theorem c1235tl_closed : every (GhostNGram.checkLocal c1235M c1235S 2) c1235tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1) c1235tll c1235tlr (by decide +kernel) c1235tll_closed c1235tlr_closed
theorem c1235trl_closed : every (GhostNGram.checkLocal c1235M c1235S 2) c1235trl.values = true := by
  decide +kernel
theorem c1235trr_closed : every (GhostNGram.checkLocal c1235M c1235S 2) c1235trr.values = true := by
  decide +kernel
theorem c1235tr_closed : every (GhostNGram.checkLocal c1235M c1235S 2) c1235tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1235trl c1235trr (by decide +kernel) c1235trl_closed c1235trr_closed
theorem c1235t_closed : every (GhostNGram.checkLocal c1235M c1235S 2) c1235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c1235tl c1235tr (by decide +kernel) c1235tl_closed c1235tr_closed
noncomputable def c1235 : VerifiedNonhalting4 := ⟨c1235M,
  GhostNGram.check_neverHalts c1235M c1235S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1235t_closed)⟩
noncomputable def c1236M : Machine 4 := unpackMachine4 846617477
noncomputable def c1236tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30df0c34ff013f0040f010030430fccc3f030f0000c0f030cc3c00c01
noncomputable def c1236tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f00cc000e00fcbc3f23c03b303200ccbc3cdcc33403cd0c0cbc332
noncomputable def c1236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1236tl c1236tr
noncomputable def c1236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 5 3 2 0xfcc3f00), c1236t⟩
theorem c1236tl_closed : every (GhostNGram.checkLocal c1236M c1236S 2) c1236tl.values = true := by
  decide +kernel
theorem c1236tr_closed : every (GhostNGram.checkLocal c1236M c1236S 2) c1236tr.values = true := by
  decide +kernel
theorem c1236t_closed : every (GhostNGram.checkLocal c1236M c1236S 2) c1236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1236tl c1236tr (by decide +kernel) c1236tl_closed c1236tr_closed
noncomputable def c1236 : VerifiedNonhalting4 := ⟨c1236M,
  GhostNGram.check_neverHalts c1236M c1236S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1236t_closed)⟩
noncomputable def c1237M : Machine 4 := unpackMachine4 846625217
noncomputable def c1237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303303cf30e303830e00ccccd30c80c100c3c30c30400e
noncomputable def c1237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1237t⟩
theorem c1237t_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237t.values = true := by
  decide +kernel
noncomputable def c1237 : VerifiedNonhalting4 := ⟨c1237M,
  GhostNGram.check_neverHalts c1237M c1237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1237t_closed)⟩
noncomputable def c1238M : Machine 4 := unpackMachine4 2126633217
noncomputable def c1238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c30f00380ce00cc3c133340f000c3c300304c32
noncomputable def c1238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1238t⟩
theorem c1238t_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238t.values = true := by
  decide +kernel
noncomputable def c1238 : VerifiedNonhalting4 := ⟨c1238M,
  GhostNGram.check_neverHalts c1238M c1238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1238t_closed)⟩
noncomputable def c1239M : Machine 4 := unpackMachine4 3406633217
noncomputable def c1239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c00e00ccccd00c3c300304c32
noncomputable def c1239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1239t⟩
theorem c1239t_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239t.values = true := by
  decide +kernel
noncomputable def c1239 : VerifiedNonhalting4 := ⟨c1239M,
  GhostNGram.check_neverHalts c1239M c1239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1239t_closed)⟩
noncomputable def c1240M : Machine 4 := unpackMachine4 5966633217
noncomputable def c1240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fcc3f033303803303ccccd30c80c100c3c30c30400e
noncomputable def c1240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1240t⟩
theorem c1240t_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240t.values = true := by
  decide +kernel
noncomputable def c1240 : VerifiedNonhalting4 := ⟨c1240M,
  GhostNGram.check_neverHalts c1240M c1240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1240t_closed)⟩
noncomputable def c1241M : Machine 4 := unpackMachine4 12366633217
noncomputable def c1241tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3400c10c334f3f0000c0f0303c3c0fff0
noncomputable def c1241tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c0c3300c3c000e0c0c833320fcc80033
noncomputable def c1241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1241tl c1241tr
noncomputable def c1241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c1241t⟩
theorem c1241tl_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241tl.values = true := by
  decide +kernel
theorem c1241tr_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241tr.values = true := by
  decide +kernel
theorem c1241t_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1241tl c1241tr (by decide +kernel) c1241tl_closed c1241tr_closed
noncomputable def c1241 : VerifiedNonhalting4 := ⟨c1241M,
  GhostNGram.check_neverHalts c1241M c1241S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1241t_closed)⟩
noncomputable def c1242M : Machine 4 := unpackMachine4 16206633217
noncomputable def c1242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff33f003b00e00cccc133340c100c3c30c304c32
noncomputable def c1242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1242t⟩
theorem c1242t_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242t.values = true := by
  decide +kernel
noncomputable def c1242 : VerifiedNonhalting4 := ⟨c1242M,
  GhostNGram.check_neverHalts c1242M c1242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1242t_closed)⟩
noncomputable def c1243M : Machine 4 := unpackMachine4 18766633217
noncomputable def c1243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3bccd30cb0c100c3c300304ccd
noncomputable def c1243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cffcf300cf03333cc33f
noncomputable def c1243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1243tl c1243tr
noncomputable def c1243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1243t⟩
theorem c1243tl_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tl.values = true := by
  decide +kernel
theorem c1243tr_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tr.values = true := by
  decide +kernel
theorem c1243t_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1243tl c1243tr (by decide +kernel) c1243tl_closed c1243tr_closed
noncomputable def c1243 : VerifiedNonhalting4 := ⟨c1243M,
  GhostNGram.check_neverHalts c1243M c1243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1243t_closed)⟩
noncomputable def c1244M : Machine 4 := unpackMachine4 21326633217
noncomputable def c1244t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc033f03338000e0033800330c33400c100f0400f0000c0f030033c03032
noncomputable def c1244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c1244t⟩
theorem c1244t_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244t.values = true := by
  decide +kernel
noncomputable def c1244 : VerifiedNonhalting4 := ⟨c1244M,
  GhostNGram.check_neverHalts c1244M c1244S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1244t_closed)⟩
noncomputable def c1245M : Machine 4 := unpackMachine4 22606633217
noncomputable def c1245tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc33430320f3073cc10c3340cc1c330400c1000c0f030c0304ccc1
noncomputable def c1245tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cfcc33f003cf00f300cfcc30e000cc030e00038300ec0c38c033
noncomputable def c1245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1245tl c1245tr
noncomputable def c1245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c1245t⟩
theorem c1245tl_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245tl.values = true := by
  decide +kernel
theorem c1245tr_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245tr.values = true := by
  decide +kernel
theorem c1245t_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1245tl c1245tr (by decide +kernel) c1245tl_closed c1245tr_closed
noncomputable def c1245 : VerifiedNonhalting4 := ⟨c1245M,
  GhostNGram.check_neverHalts c1245M c1245S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1245t_closed)⟩
noncomputable def c1246M : Machine 4 := unpackMachine4 25166633217
noncomputable def c1246tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc3bf30e0003b300e0cc3b30cd0c0c800c1000c0f0300c3373032
noncomputable def c1246tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc33ff0cfcfcf3ff3cc033f033cc3cf3300ccc0f3f03cf3cf3
noncomputable def c1246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c1246tl c1246tr
noncomputable def c1246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1246t⟩
theorem c1246tl_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246tl.values = true := by
  decide +kernel
theorem c1246tr_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246tr.values = true := by
  decide +kernel
theorem c1246t_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c1246tl c1246tr (by decide +kernel) c1246tl_closed c1246tr_closed
noncomputable def c1246 : VerifiedNonhalting4 := ⟨c1246M,
  GhostNGram.check_neverHalts c1246M c1246S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1246t_closed)⟩
noncomputable def c1247M : Machine 4 := unpackMachine4 25166673217
noncomputable def c1247tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033ff38033f33bc0e3338fce30c8cfdf3f40c100c3c30c30400e
noncomputable def c1247tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccfff3ff3fff0ffff3c0ff3f3f3cc3f33fcf0ff
noncomputable def c1247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c1247tl c1247tr
noncomputable def c1247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1247t⟩
theorem c1247tl_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247tl.values = true := by
  decide +kernel
theorem c1247tr_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247tr.values = true := by
  decide +kernel
theorem c1247t_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c1247tl c1247tr (by decide +kernel) c1247tl_closed c1247tr_closed
noncomputable def c1247 : VerifiedNonhalting4 := ⟨c1247M,
  GhostNGram.check_neverHalts c1247M c1247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1247t_closed)⟩
noncomputable def c1248M : Machine 4 := unpackMachine4 846689237
noncomputable def c1248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccfd30c800e03303cc00c3c3000300c1
noncomputable def c1248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1248t⟩
theorem c1248t_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248t.values = true := by
  decide +kernel
noncomputable def c1248 : VerifiedNonhalting4 := ⟨c1248M,
  GhostNGram.check_neverHalts c1248M c1248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1248t_closed)⟩
noncomputable def c1249M : Machine 4 := unpackMachine4 846689437
noncomputable def c1249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x38033f3f40c133f4c323ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c1249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1249t⟩
theorem c1249t_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249t.values = true := by
  decide +kernel
noncomputable def c1249 : VerifiedNonhalting4 := ⟨c1249M,
  GhostNGram.check_neverHalts c1249M c1249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1249t_closed)⟩
noncomputable def c1250M : Machine 4 := unpackMachine4 846689457
noncomputable def c1250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc3200380c100c3c300ff0cfd
noncomputable def c1250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1250t⟩
theorem c1250t_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250t.values = true := by
  decide +kernel
noncomputable def c1250 : VerifiedNonhalting4 := ⟨c1250M,
  GhostNGram.check_neverHalts c1250M c1250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1250t_closed)⟩
noncomputable def c1251M : Machine 4 := unpackMachine4 3406697217
noncomputable def c1251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd0f0403d03f400100c0c30f0c00c1
noncomputable def c1251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf00cc00f033c0ce00c8c3200383ce
noncomputable def c1251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1251tl c1251tr
noncomputable def c1251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1251t⟩
theorem c1251tl_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251tl.values = true := by
  decide +kernel
theorem c1251tr_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251tr.values = true := by
  decide +kernel
theorem c1251t_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1251tl c1251tr (by decide +kernel) c1251tl_closed c1251tr_closed
noncomputable def c1251 : VerifiedNonhalting4 := ⟨c1251M,
  GhostNGram.check_neverHalts c1251M c1251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1251t_closed)⟩
noncomputable def c1252M : Machine 4 := unpackMachine4 4686697217
noncomputable def c1252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40fd33f40c100c0c30f0c03c1
noncomputable def c1252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c3ce30c800e0338033
noncomputable def c1252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1252tl c1252tr
noncomputable def c1252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1252t⟩
theorem c1252tl_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252tl.values = true := by
  decide +kernel
theorem c1252tr_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252tr.values = true := by
  decide +kernel
theorem c1252t_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1252tl c1252tr (by decide +kernel) c1252tl_closed c1252tr_closed
noncomputable def c1252 : VerifiedNonhalting4 := ⟨c1252M,
  GhostNGram.check_neverHalts c1252M c1252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1252t_closed)⟩
noncomputable def c1253M : Machine 4 := unpackMachine4 5966697217
noncomputable def c1253t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf00cc0ce0f3800f30c8cfd0ff40c100c3c300f0400e
noncomputable def c1253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1253t⟩
theorem c1253t_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253t.values = true := by
  decide +kernel
noncomputable def c1253 : VerifiedNonhalting4 := ⟨c1253M,
  GhostNGram.check_neverHalts c1253M c1253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1253t_closed)⟩
noncomputable def c1254M : Machine 4 := unpackMachine4 8526697217
noncomputable def c1254tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cc10030700c1033070330000c0f03000cc0c330
noncomputable def c1254tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330fd0ff073fc10c3f70fc10f3073cc103f04cfc1
noncomputable def c1254tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52417) c1254tll c1254tlr
noncomputable def c1254trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30e0c038030ec0c3b3032c0ff4c3fd0c0c8000e
noncomputable def c1254trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc033f00f30033cc033c0f38c3ce000cc00f3
noncomputable def c1254tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c1254trl c1254trr
noncomputable def c1254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1254tl c1254tr
noncomputable def c1254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 5 3 2 0x330ccc00), c1254t⟩
theorem c1254tll_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254tll.values = true := by
  decide +kernel
theorem c1254tlr_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254tlr.values = true := by
  decide +kernel
theorem c1254tl_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52417) c1254tll c1254tlr (by decide +kernel) c1254tll_closed c1254tlr_closed
theorem c1254trl_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254trl.values = true := by
  decide +kernel
theorem c1254trr_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254trr.values = true := by
  decide +kernel
theorem c1254tr_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c1254trl c1254trr (by decide +kernel) c1254trl_closed c1254trr_closed
theorem c1254t_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1254tl c1254tr (by decide +kernel) c1254tl_closed c1254tr_closed
noncomputable def c1254 : VerifiedNonhalting4 := ⟨c1254M,
  GhostNGram.check_neverHalts c1254M c1254S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1254t_closed)⟩
noncomputable def c1255M : Machine 4 := unpackMachine4 11086697217
noncomputable def c1255tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff43c103f4cfd33c0ff000c0c30f0c00c1
noncomputable def c1255tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf00cc00f033c0ce30c833200383ce
noncomputable def c1255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1255tl c1255tr
noncomputable def c1255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1255t⟩
theorem c1255tl_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255tl.values = true := by
  decide +kernel
theorem c1255tr_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255tr.values = true := by
  decide +kernel
theorem c1255t_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1255tl c1255tr (by decide +kernel) c1255tl_closed c1255tr_closed
noncomputable def c1255 : VerifiedNonhalting4 := ⟨c1255M,
  GhostNGram.check_neverHalts c1255M c1255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1255t_closed)⟩
noncomputable def c1256M : Machine 4 := unpackMachine4 16206697217
noncomputable def c1256tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd33f4c3dcf04fc103f40c1c307c3000c0c3030043c1
noncomputable def c1256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc0330f3b3ce00fc00e033b032cff4ffd30cb0ce
noncomputable def c1256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1256tl c1256tr
noncomputable def c1256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1256t⟩
theorem c1256tl_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256tl.values = true := by
  decide +kernel
theorem c1256tr_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256tr.values = true := by
  decide +kernel
theorem c1256t_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1256tl c1256tr (by decide +kernel) c1256tl_closed c1256tr_closed
noncomputable def c1256 : VerifiedNonhalting4 := ⟨c1256M,
  GhostNGram.check_neverHalts c1256M c1256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1256t_closed)⟩
noncomputable def c1257M : Machine 4 := unpackMachine4 17486697217
noncomputable def c1257tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe303b3fd33f43fd30c83c1cf040c100c3c30c304fc1
noncomputable def c1257tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ff00ff03fc3fcfce00cc3cec338ccecf3b033
noncomputable def c1257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1257tl c1257tr
noncomputable def c1257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1257t⟩
theorem c1257tl_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257tl.values = true := by
  decide +kernel
theorem c1257tr_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257tr.values = true := by
  decide +kernel
theorem c1257t_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1257tl c1257tr (by decide +kernel) c1257tl_closed c1257tr_closed
noncomputable def c1257 : VerifiedNonhalting4 := ⟨c1257M,
  GhostNGram.check_neverHalts c1257M c1257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1257t_closed)⟩
noncomputable def c1258M : Machine 4 := unpackMachine4 18766697217
noncomputable def c1258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe0338c323ff7ffdf0c8cfdf3f40c100c3c300f043fd
noncomputable def c1258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0ffc3300ccc3300fc0ff
noncomputable def c1258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c1258tl c1258tr
noncomputable def c1258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1258t⟩
theorem c1258tl_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258tl.values = true := by
  decide +kernel
theorem c1258tr_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258tr.values = true := by
  decide +kernel
theorem c1258t_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c1258tl c1258tr (by decide +kernel) c1258tl_closed c1258tr_closed
noncomputable def c1258 : VerifiedNonhalting4 := ⟨c1258M,
  GhostNGram.check_neverHalts c1258M c1258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1258t_closed)⟩
noncomputable def c1259M : Machine 4 := unpackMachine4 21326697217
noncomputable def c1259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc03f03fc3ce00380ce00cc3fd0f04cfd0fc0030f0c00f00304c32
noncomputable def c1259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1259t⟩
theorem c1259t_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259t.values = true := by
  decide +kernel
noncomputable def c1259 : VerifiedNonhalting4 := ⟨c1259M,
  GhostNGram.check_neverHalts c1259M c1259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1259t_closed)⟩
noncomputable def c1260M : Machine 4 := unpackMachine4 22606697217
noncomputable def c1260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff00cc0ce0f3803f30c8cfd0ff40c100c3c300f0400e
noncomputable def c1260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1260t⟩
theorem c1260t_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260t.values = true := by
  decide +kernel
noncomputable def c1260 : VerifiedNonhalting4 := ⟨c1260M,
  GhostNGram.check_neverHalts c1260M c1260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1260t_closed)⟩
noncomputable def c1261M : Machine 4 := unpackMachine4 25166697217
noncomputable def c1261tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f4fc1ff04cfdc3043c100c3c3003073c1
noncomputable def c1261tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333bc0e033b0ce30c800ecff4ffdfff4c0e
noncomputable def c1261tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1261tll c1261tlr
noncomputable def c1261trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0f3c3cccf3ff380330f3b3ce3f3b033
noncomputable def c1261trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03fcfccff3ffcf03f
noncomputable def c1261tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c1261trl c1261trr
noncomputable def c1261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c1261tl c1261tr
noncomputable def c1261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1261t⟩
theorem c1261tll_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261tll.values = true := by
  decide +kernel
theorem c1261tlr_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261tlr.values = true := by
  decide +kernel
theorem c1261tl_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1261tll c1261tlr (by decide +kernel) c1261tll_closed c1261tlr_closed
theorem c1261trl_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261trl.values = true := by
  decide +kernel
theorem c1261trr_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261trr.values = true := by
  decide +kernel
theorem c1261tr_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c1261trl c1261trr (by decide +kernel) c1261trl_closed c1261trr_closed
theorem c1261t_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c1261tl c1261tr (by decide +kernel) c1261tl_closed c1261tr_closed
noncomputable def c1261 : VerifiedNonhalting4 := ⟨c1261M,
  GhostNGram.check_neverHalts c1261M c1261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1261t_closed)⟩
noncomputable def c1262M : Machine 4 := unpackMachine4 4686705217
noncomputable def c1262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00383ce00cccfd00c3c300304c32
noncomputable def c1262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1262t⟩
theorem c1262t_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262t.values = true := by
  decide +kernel
noncomputable def c1262 : VerifiedNonhalting4 := ⟨c1262M,
  GhostNGram.check_neverHalts c1262M c1262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1262t_closed)⟩
noncomputable def c1263M : Machine 4 := unpackMachine4 5966705217
noncomputable def c1263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3ce00cc00f33f4c3200c3c30030400e
noncomputable def c1263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1263t⟩
theorem c1263t_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263t.values = true := by
  decide +kernel
noncomputable def c1263 : VerifiedNonhalting4 := ⟨c1263M,
  GhostNGram.check_neverHalts c1263M c1263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1263t_closed)⟩
noncomputable def c1264M : Machine 4 := unpackMachine4 8526705217
noncomputable def c1264tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30320c3f730fd0f3070cc1333073cc1c0304c330003040330000c0f030c0cc00cc1
noncomputable def c1264tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33f00cf003cc0033300cf00f3c0f38c30e00f38030e00038300ec0c38c3ce
noncomputable def c1264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1264tl c1264tr
noncomputable def c1264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c1264t⟩
theorem c1264tl_closed : every (GhostNGram.checkLocal c1264M c1264S 2) c1264tl.values = true := by
  decide +kernel
theorem c1264tr_closed : every (GhostNGram.checkLocal c1264M c1264S 2) c1264tr.values = true := by
  decide +kernel
theorem c1264t_closed : every (GhostNGram.checkLocal c1264M c1264S 2) c1264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1264tl c1264tr (by decide +kernel) c1264tl_closed c1264tr_closed
noncomputable def c1264 : VerifiedNonhalting4 := ⟨c1264M,
  GhostNGram.check_neverHalts c1264M c1264S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1264t_closed)⟩
noncomputable def c1265M : Machine 4 := unpackMachine4 17486705217
noncomputable def c1265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303303ff3ce30383ce00cccfd30c80c100c3c30c30400e
noncomputable def c1265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1265t⟩
theorem c1265t_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265t.values = true := by
  decide +kernel
noncomputable def c1265 : VerifiedNonhalting4 := ⟨c1265M,
  GhostNGram.check_neverHalts c1265M c1265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1265t_closed)⟩
noncomputable def c1266M : Machine 4 := unpackMachine4 18766705217
noncomputable def c1266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xef3f4c32f0cb0c100c3c300304cfd
noncomputable def c1266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3f03fc033cf38fceff3bc33
noncomputable def c1266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c1266tl c1266tr
noncomputable def c1266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1266t⟩
theorem c1266tl_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266tl.values = true := by
  decide +kernel
theorem c1266tr_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266tr.values = true := by
  decide +kernel
theorem c1266t_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c1266tl c1266tr (by decide +kernel) c1266tl_closed c1266tr_closed
noncomputable def c1266 : VerifiedNonhalting4 := ⟨c1266M,
  GhostNGram.check_neverHalts c1266M c1266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1266t_closed)⟩
noncomputable def c1267M : Machine 4 := unpackMachine4 21326705217
noncomputable def c1267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff00fc0ff0f3800e033803333f40c10f040f000c3c300fc0c32
noncomputable def c1267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1267t⟩
theorem c1267t_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267t.values = true := by
  decide +kernel
noncomputable def c1267 : VerifiedNonhalting4 := ⟨c1267M,
  GhostNGram.check_neverHalts c1267M c1267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1267t_closed)⟩
noncomputable def c1268M : Machine 4 := unpackMachine4 22606705217
noncomputable def c1268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0ff03383ce00cccfd30c80c100c3c300f0400e
noncomputable def c1268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1268t⟩
theorem c1268t_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268t.values = true := by
  decide +kernel
noncomputable def c1268 : VerifiedNonhalting4 := ⟨c1268M,
  GhostNGram.check_neverHalts c1268M c1268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1268t_closed)⟩
noncomputable def c1269M : Machine 4 := unpackMachine4 25166705217
noncomputable def c1269tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cecf38cce003bc0ef338cfdf3f40c100c3c30c304c32
noncomputable def c1269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff3fcfff3c0ffcf30fcf033ff3803333cf3f3
noncomputable def c1269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1269tl c1269tr
noncomputable def c1269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1269t⟩
theorem c1269tl_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269tl.values = true := by
  decide +kernel
theorem c1269tr_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269tr.values = true := by
  decide +kernel
theorem c1269t_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1269tl c1269tr (by decide +kernel) c1269tl_closed c1269tr_closed
noncomputable def c1269 : VerifiedNonhalting4 := ⟨c1269M,
  GhostNGram.check_neverHalts c1269M c1269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1269t_closed)⟩
noncomputable def c1270M : Machine 4 := unpackMachine4 3406713217
noncomputable def c1270tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc8c32c3f4cfdf3f40c1c307c3000c0c3000040fd
noncomputable def c1270tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc03c3cfcf3f3f33fcc033333bcce0fcfff3
noncomputable def c1270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1270tl c1270tr
noncomputable def c1270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1270t⟩
theorem c1270tl_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270tl.values = true := by
  decide +kernel
theorem c1270tr_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270tr.values = true := by
  decide +kernel
theorem c1270t_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1270tl c1270tr (by decide +kernel) c1270tl_closed c1270tr_closed
noncomputable def c1270 : VerifiedNonhalting4 := ⟨c1270M,
  GhostNGram.check_neverHalts c1270M c1270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1270t_closed)⟩
noncomputable def c1271M : Machine 4 := unpackMachine4 4686713217
noncomputable def c1271tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe033803233f7cfd30cb0c103f7c3000c0c3003070fd
noncomputable def c1271tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf003f00fcf3f3f33fcc033333bcce0fcfff3
noncomputable def c1271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c1271tl c1271tr
noncomputable def c1271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1271t⟩
theorem c1271tl_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271tl.values = true := by
  decide +kernel
theorem c1271tr_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271tr.values = true := by
  decide +kernel
theorem c1271t_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c1271tl c1271tr (by decide +kernel) c1271tl_closed c1271tr_closed
noncomputable def c1271 : VerifiedNonhalting4 := ⟨c1271M,
  GhostNGram.check_neverHalts c1271M c1271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1271t_closed)⟩
noncomputable def c1272M : Machine 4 := unpackMachine4 5966713217
noncomputable def c1272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c033003c0cf33f4c3200c3c30030400e
noncomputable def c1272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1272t⟩
theorem c1272t_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272t.values = true := by
  decide +kernel
noncomputable def c1272 : VerifiedNonhalting4 := ⟨c1272M,
  GhostNGram.check_neverHalts c1272M c1272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1272t_closed)⟩
noncomputable def c1273M : Machine 4 := unpackMachine4 8526713217
noncomputable def c1273t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3c03f33003c30ce000380f0e000cc30fd0330400fd03cc000300c0c0f030003043032
noncomputable def c1273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 2 3 2 0xc0), c1273t⟩
theorem c1273t_closed : every (GhostNGram.checkLocal c1273M c1273S 2) c1273t.values = true := by
  decide +kernel
noncomputable def c1273 : VerifiedNonhalting4 := ⟨c1273M,
  GhostNGram.check_neverHalts c1273M c1273S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1273t_closed)⟩
noncomputable def c1274M : Machine 4 := unpackMachine4 11086713217
noncomputable def c1274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffd30c80c133f43fdf3c0ff000c3c3033c3ff0
noncomputable def c1274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fc33c3cf3f380333cc800e33383f3
noncomputable def c1274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1274tl c1274tr
noncomputable def c1274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1274t⟩
theorem c1274tl_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274tl.values = true := by
  decide +kernel
theorem c1274tr_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274tr.values = true := by
  decide +kernel
theorem c1274t_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1274tl c1274tr (by decide +kernel) c1274tl_closed c1274tr_closed
noncomputable def c1274 : VerifiedNonhalting4 := ⟨c1274M,
  GhostNGram.check_neverHalts c1274M c1274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1274t_closed)⟩
noncomputable def c1275M : Machine 4 := unpackMachine4 16206713217
noncomputable def c1275t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc00e00cccfd00c3c300304c32
noncomputable def c1275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1275t⟩
theorem c1275t_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275t.values = true := by
  decide +kernel
noncomputable def c1275 : VerifiedNonhalting4 := ⟨c1275M,
  GhostNGram.check_neverHalts c1275M c1275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1275t_closed)⟩
noncomputable def c1276M : Machine 4 := unpackMachine4 17486713217
noncomputable def c1276t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ff3338033c0fccfd30c80c100c3c30c30400e
noncomputable def c1276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1276t⟩
theorem c1276t_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276t.values = true := by
  decide +kernel
noncomputable def c1276 : VerifiedNonhalting4 := ⟨c1276M,
  GhostNGram.check_neverHalts c1276M c1276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1276t_closed)⟩
noncomputable def c1277M : Machine 4 := unpackMachine4 18766713217
noncomputable def c1277t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0cfc3ff3fc00e30cbc3233f4030f0c00c1f3f4033
noncomputable def c1277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1277t⟩
theorem c1277t_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277t.values = true := by
  decide +kernel
noncomputable def c1277 : VerifiedNonhalting4 := ⟨c1277M,
  GhostNGram.check_neverHalts c1277M c1277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1277t_closed)⟩
noncomputable def c1278M : Machine 4 := unpackMachine4 21326713217
noncomputable def c1278t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff00fc0ff0f3800e033803333f40c10f040f000c3c300fc0c32
noncomputable def c1278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1278t⟩
theorem c1278t_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278t.values = true := by
  decide +kernel
noncomputable def c1278 : VerifiedNonhalting4 := ⟨c1278M,
  GhostNGram.check_neverHalts c1278M c1278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1278t_closed)⟩
noncomputable def c1279M : Machine 4 := unpackMachine4 22606713217
noncomputable def c1279t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc03303383ce00fccfd30c80c100c3c300f0400e
noncomputable def c1279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1279t⟩
theorem c1279t_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279t.values = true := by
  decide +kernel
noncomputable def c1279 : VerifiedNonhalting4 := ⟨c1279M,
  GhostNGram.check_neverHalts c1279M c1279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1279t_closed)⟩
noncomputable def c1280M : Machine 4 := unpackMachine4 25166713217
noncomputable def c1280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfceff38cce003bc0ef338cfdf3f40c100c3c30c304c32
noncomputable def c1280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ffc0ff0ffcfff3f33fcfcf3c0cccf30fcfff3
noncomputable def c1280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1280tl c1280tr
noncomputable def c1280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1280t⟩
theorem c1280tl_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280tl.values = true := by
  decide +kernel
theorem c1280tr_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280tr.values = true := by
  decide +kernel
theorem c1280t_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1280tl c1280tr (by decide +kernel) c1280tl_closed c1280tr_closed
noncomputable def c1280 : VerifiedNonhalting4 := ⟨c1280M,
  GhostNGram.check_neverHalts c1280M c1280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1280t_closed)⟩
noncomputable def c1281M : Machine 4 := unpackMachine4 847457257
noncomputable def c1281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0040c100f40cc00c0cf0f3c0c01
noncomputable def c1281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc32003bffdf3f43fd3ff7032
noncomputable def c1281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1281tl c1281tr
noncomputable def c1281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1281t⟩
theorem c1281tl_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281tl.values = true := by
  decide +kernel
theorem c1281tr_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281tr.values = true := by
  decide +kernel
theorem c1281t_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1281tl c1281tr (by decide +kernel) c1281tl_closed c1281tr_closed
noncomputable def c1281 : VerifiedNonhalting4 := ⟨c1281M,
  GhostNGram.check_neverHalts c1281M c1281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1281t_closed)⟩
noncomputable def c1282M : Machine 4 := unpackMachine4 3407361297
noncomputable def c1282t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f30c800e03380c10f040cc00c00f00004032
noncomputable def c1282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1282t⟩
theorem c1282t_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282t.values = true := by
  decide +kernel
noncomputable def c1282 : VerifiedNonhalting4 := ⟨c1282M,
  GhostNGram.check_neverHalts c1282M c1282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1282t_closed)⟩
noncomputable def c1283M : Machine 4 := unpackMachine4 4687361297
noncomputable def c1283t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003cc3200380ce03043c100c00f00330032
noncomputable def c1283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1283t⟩
theorem c1283t_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283t.values = true := by
  decide +kernel
noncomputable def c1283 : VerifiedNonhalting4 := ⟨c1283M,
  GhostNGram.check_neverHalts c1283M c1283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1283t_closed)⟩
noncomputable def c1284M : Machine 4 := unpackMachine4 9807361297
noncomputable def c1284t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f30c800e03380c10f040cc00c00f00004032
noncomputable def c1284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1284t⟩
theorem c1284t_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284t.values = true := by
  decide +kernel
noncomputable def c1284 : VerifiedNonhalting4 := ⟨c1284M,
  GhostNGram.check_neverHalts c1284M c1284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1284t_closed)⟩
noncomputable def c1285M : Machine 4 := unpackMachine4 11087361297
noncomputable def c1285t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003cc3200380ce03043c100c00f00330032
noncomputable def c1285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1285t⟩
theorem c1285t_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285t.values = true := by
  decide +kernel
noncomputable def c1285 : VerifiedNonhalting4 := ⟨c1285M,
  GhostNGram.check_neverHalts c1285M c1285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1285t_closed)⟩
noncomputable def c1286M : Machine 4 := unpackMachine4 21327361297
noncomputable def c1286t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e033803303043c100c00f00330c32
noncomputable def c1286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1286t⟩
theorem c1286t_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286t.values = true := by
  decide +kernel
noncomputable def c1286 : VerifiedNonhalting4 := ⟨c1286M,
  GhostNGram.check_neverHalts c1286M c1286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1286t_closed)⟩
noncomputable def c1287M : Machine 4 := unpackMachine4 23887361297
noncomputable def c1287t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff00fc0ff0f3800e033803303c83c130c80cc00c03f003043f2
noncomputable def c1287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1287t⟩
theorem c1287t_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287t.values = true := by
  decide +kernel
noncomputable def c1287 : VerifiedNonhalting4 := ⟨c1287M,
  GhostNGram.check_neverHalts c1287M c1287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1287t_closed)⟩
noncomputable def c1288M : Machine 4 := unpackMachine4 847377337
noncomputable def c1288tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3400c10330400cc000c003300ccc0c0cc
noncomputable def c1288tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc0033300cc300e0c0cb303200038030e
noncomputable def c1288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1288tl c1288tr
noncomputable def c1288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c1288t⟩
theorem c1288tl_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288tl.values = true := by
  decide +kernel
theorem c1288tr_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288tr.values = true := by
  decide +kernel
theorem c1288t_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1288tl c1288tr (by decide +kernel) c1288tl_closed c1288tr_closed
noncomputable def c1288 : VerifiedNonhalting4 := ⟨c1288M,
  GhostNGram.check_neverHalts c1288M c1288S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1288t_closed)⟩
noncomputable def c1289M : Machine 4 := unpackMachine4 847385337
noncomputable def c1289t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cc0033300cc300ecc0c8000e00c380ccd003040cc100330003000cc03330303303032
noncomputable def c1289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c1289t⟩
theorem c1289t_closed : every (GhostNGram.checkLocal c1289M c1289S 2) c1289t.values = true := by
  decide +kernel
noncomputable def c1289 : VerifiedNonhalting4 := ⟨c1289M,
  GhostNGram.check_neverHalts c1289M c1289S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1289t_closed)⟩
noncomputable def c1290M : Machine 4 := unpackMachine4 847409337
noncomputable def c1290tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cb3032033040ccd3333400cc303303330000c00330cccc000c1
noncomputable def c1290tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf3333ccc033003ccc0f30cc3b330e0c03b300e00c380033
noncomputable def c1290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c1290tl c1290tr
noncomputable def c1290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1290t⟩
theorem c1290tl_closed : every (GhostNGram.checkLocal c1290M c1290S 2) c1290tl.values = true := by
  decide +kernel
theorem c1290tr_closed : every (GhostNGram.checkLocal c1290M c1290S 2) c1290tr.values = true := by
  decide +kernel
theorem c1290t_closed : every (GhostNGram.checkLocal c1290M c1290S 2) c1290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c1290tl c1290tr (by decide +kernel) c1290tl_closed c1290tr_closed
noncomputable def c1290 : VerifiedNonhalting4 := ⟨c1290M,
  GhostNGram.check_neverHalts c1290M c1290S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1290t_closed)⟩
noncomputable def c1291M : Machine 4 := unpackMachine4 847449337
noncomputable def c1291tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4987d3f51191b1f4fd44646caa3f51000969facb00498aa3f512d1b2a8fd44000803eb2c00095154cb00025a5532c191b0007d24000000006000460007d24b46c001f49000951facb0
noncomputable def c1291tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x24c8e9facd88da3a7eb3624c8d1facd8932203eb36236880facd88da347eb362368d154cd89323a553362d1b3f4fd440498fd3f51191b3f4fd4493234553362368e954cd8
noncomputable def c1291tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3099657043268) c1291tlll c1291tllr
noncomputable def c1291tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4987d2a9d191b1f4aa74646caa2a9d236ee9fa5640498aa2a9d2d1b2a8aa748dbb47e959236e80fa564933b47e959236ee9545648dbb45515924cee954564933a03e95924cee9fa564
noncomputable def c1291tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1263f59ec5646cfd67b1591b1f59ec5b46caa67b141261f59ec5b46c7d67b140001f599110498aa67b16d1b3f4aa740498fd2a9d191b3f4aa740000000c80591b2a99ec5
noncomputable def c1291tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3099657022068) c1291tlrl c1291tlrr
noncomputable def c1291tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2529418364260) c1291tll c1291tlr
noncomputable def c1291trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8da203e9eaa4c8d1fa7aa8da3a551eaa368d1547aa9323a551eaa4c880fa7aa8da20002c78002000060e93220002c788c480003820000aa665240003f599498d920000e0a4c8d1547aa
noncomputable def c1291trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2368e9fab3e0025455199a368d1fab3e8da203eacfa4c8d1fab3e9323a7eacfa4c8e954b3e8da3a552cfa4c8d154b3e9323a7e9eaa368e9fa7aa8da34552cfa4c880fab3e
noncomputable def c1291trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2433319151530) c1291trll c1291trlr
noncomputable def c1291trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2d1b1f4a8d30498fd2a34c1261f4a8d3646caa2a34ed1b2a8a8d3646c7d2a34d91b0000483b46c000120c00969fa666002403e999800951fa6660118000120c1262a8a8d3
noncomputable def c1291trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x191b3f4f8ebb46cfd3e3aed1b1f4f8eb04987d3e3ad91b1f4f8eb0498fd3e3ac1262a8f8eb646caa3e3ad91b00078ebb46cfd2a34c12600078ebb46c001e3aed1b2a8f8eb
noncomputable def c1291trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1725301041363) c1291trrl c1291trrr
noncomputable def c1291tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2526365286) c1291trl c1291trr
noncomputable def c1291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3099690639045) c1291tl c1291tr
noncomputable def c1291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x69faa3f403eb4aa51547e9e7d3d547bf4a3e94aa280038000), (unpackWindows 9 3 5 0x5a36646c004a368c991049802300020000), c1291t⟩
theorem c1291tlll_closed : every (GhostNGram.checkLocal c1291M c1291S 2) c1291tlll.values = true := by
  decide +kernel
theorem c1291tllr_closed : every (GhostNGram.checkLocal c1291M c1291S 2) c1291tllr.values = true := by
  decide +kernel
theorem c1291tll_closed : every (GhostNGram.checkLocal c1291M c1291S 2) c1291tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3099657043268) c1291tlll c1291tllr (by decide +kernel) c1291tlll_closed c1291tllr_closed
theorem c1291tlrl_closed : every (GhostNGram.checkLocal c1291M c1291S 2) c1291tlrl.values = true := by
  decide +kernel
theorem c1291tlrr_closed : every (GhostNGram.checkLocal c1291M c1291S 2) c1291tlrr.values = true := by
  decide +kernel
theorem c1291tlr_closed : every (GhostNGram.checkLocal c1291M c1291S 2) c1291tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3099657022068) c1291tlrl c1291tlrr (by decide +kernel) c1291tlrl_closed c1291tlrr_closed
theorem c1291tl_closed : every (GhostNGram.checkLocal c1291M c1291S 2) c1291tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2529418364260) c1291tll c1291tlr (by decide +kernel) c1291tll_closed c1291tlr_closed
theorem c1291trll_closed : every (GhostNGram.checkLocal c1291M c1291S 2) c1291trll.values = true := by
  decide +kernel
theorem c1291trlr_closed : every (GhostNGram.checkLocal c1291M c1291S 2) c1291trlr.values = true := by
  decide +kernel
theorem c1291trl_closed : every (GhostNGram.checkLocal c1291M c1291S 2) c1291trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2433319151530) c1291trll c1291trlr (by decide +kernel) c1291trll_closed c1291trlr_closed
theorem c1291trrl_closed : every (GhostNGram.checkLocal c1291M c1291S 2) c1291trrl.values = true := by
  decide +kernel
theorem c1291trrr_closed : every (GhostNGram.checkLocal c1291M c1291S 2) c1291trrr.values = true := by
  decide +kernel
theorem c1291trr_closed : every (GhostNGram.checkLocal c1291M c1291S 2) c1291trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1725301041363) c1291trrl c1291trrr (by decide +kernel) c1291trrl_closed c1291trrr_closed
theorem c1291tr_closed : every (GhostNGram.checkLocal c1291M c1291S 2) c1291tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2526365286) c1291trl c1291trr (by decide +kernel) c1291trl_closed c1291trr_closed
theorem c1291t_closed : every (GhostNGram.checkLocal c1291M c1291S 2) c1291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3099690639045) c1291tl c1291tr (by decide +kernel) c1291tl_closed c1291tr_closed
noncomputable def c1291 : VerifiedNonhalting4 := ⟨c1291M,
  GhostNGram.check_neverHalts c1291M c1291S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1291t_closed)⟩
noncomputable def c1292M : Machine 4 := unpackMachine4 847457337
noncomputable def c1292tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300cc30330f330fccc000cc30cc3c330000c00330c0cc03330
noncomputable def c1292tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f304ccc1f33043cc1fc3040cc10030700c13c3070cc1
noncomputable def c1292tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245964) c1292tll c1292tlr
noncomputable def c1292trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3303200038fcfdff3f43032033f70cfd0ccf4f33dfccf43cfd
noncomputable def c1292trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03cf0033300cc00f330c3bc30e0c038030ec0c380033
noncomputable def c1292tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245774) c1292trl c1292trr
noncomputable def c1292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261313) c1292tl c1292tr
noncomputable def c1292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3c3f0cc00), c1292t⟩
theorem c1292tll_closed : every (GhostNGram.checkLocal c1292M c1292S 2) c1292tll.values = true := by
  decide +kernel
theorem c1292tlr_closed : every (GhostNGram.checkLocal c1292M c1292S 2) c1292tlr.values = true := by
  decide +kernel
theorem c1292tl_closed : every (GhostNGram.checkLocal c1292M c1292S 2) c1292tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245964) c1292tll c1292tlr (by decide +kernel) c1292tll_closed c1292tlr_closed
theorem c1292trl_closed : every (GhostNGram.checkLocal c1292M c1292S 2) c1292trl.values = true := by
  decide +kernel
theorem c1292trr_closed : every (GhostNGram.checkLocal c1292M c1292S 2) c1292trr.values = true := by
  decide +kernel
theorem c1292tr_closed : every (GhostNGram.checkLocal c1292M c1292S 2) c1292tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245774) c1292trl c1292trr (by decide +kernel) c1292trl_closed c1292trr_closed
theorem c1292t_closed : every (GhostNGram.checkLocal c1292M c1292S 2) c1292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261313) c1292tl c1292tr (by decide +kernel) c1292tl_closed c1292tr_closed
noncomputable def c1292 : VerifiedNonhalting4 := ⟨c1292M,
  GhostNGram.check_neverHalts c1292M c1292S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1292t_closed)⟩
noncomputable def c1293M : Machine 4 := unpackMachine4 847465337
noncomputable def c1293tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccfd0c0c800c1033040cfdcccc000cc000c003300ccc0c0cc
noncomputable def c1293tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303cc0033300cc00f300c38330e00038300ecc03b330e
noncomputable def c1293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1293tl c1293tr
noncomputable def c1293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1293t⟩
theorem c1293tl_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293tl.values = true := by
  decide +kernel
theorem c1293tr_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293tr.values = true := by
  decide +kernel
theorem c1293t_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1293tl c1293tr (by decide +kernel) c1293tl_closed c1293tr_closed
noncomputable def c1293 : VerifiedNonhalting4 := ⟨c1293M,
  GhostNGram.check_neverHalts c1293M c1293S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1293t_closed)⟩
noncomputable def c1294M : Machine 4 := unpackMachine4 2127361357
noncomputable def c1294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf040010c040c100300cc00c00f00fc03cc
noncomputable def c1294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c033003c0cf00380ce30c80f20fc83ce
noncomputable def c1294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1294tl c1294tr
noncomputable def c1294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1294t⟩
theorem c1294tl_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294tl.values = true := by
  decide +kernel
theorem c1294tr_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294tr.values = true := by
  decide +kernel
theorem c1294t_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1294tl c1294tr (by decide +kernel) c1294tl_closed c1294tr_closed
noncomputable def c1294 : VerifiedNonhalting4 := ⟨c1294M,
  GhostNGram.check_neverHalts c1294M c1294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1294t_closed)⟩
noncomputable def c1295M : Machine 4 := unpackMachine4 4687361357
noncomputable def c1295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3203043c100c80cc00c00f00fc0301
noncomputable def c1295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c3ce0fc800e0338033
noncomputable def c1295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1295tl c1295tr
noncomputable def c1295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1295t⟩
theorem c1295tl_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tl.values = true := by
  decide +kernel
theorem c1295tr_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tr.values = true := by
  decide +kernel
theorem c1295t_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1295tl c1295tr (by decide +kernel) c1295tl_closed c1295tr_closed
noncomputable def c1295 : VerifiedNonhalting4 := ⟨c1295M,
  GhostNGram.check_neverHalts c1295M c1295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1295t_closed)⟩
noncomputable def c1296M : Machine 4 := unpackMachine4 5967361357
noncomputable def c1296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c3ce00380ce00cc0f20f04c320c040300fc00cc03043f2
noncomputable def c1296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1296t⟩
theorem c1296t_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296t.values = true := by
  decide +kernel
noncomputable def c1296 : VerifiedNonhalting4 := ⟨c1296M,
  GhostNGram.check_neverHalts c1296M c1296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1296t_closed)⟩
noncomputable def c1297M : Machine 4 := unpackMachine4 9807361357
noncomputable def c1297tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x320c040c10f040cc00c00f00fc0001
noncomputable def c1297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf00cc00f033c0ce03c83f200383ce
noncomputable def c1297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1297tl c1297tr
noncomputable def c1297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1297t⟩
theorem c1297tl_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297tl.values = true := by
  decide +kernel
theorem c1297tr_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297tr.values = true := by
  decide +kernel
theorem c1297t_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1297tl c1297tr (by decide +kernel) c1297tl_closed c1297tr_closed
noncomputable def c1297 : VerifiedNonhalting4 := ⟨c1297M,
  GhostNGram.check_neverHalts c1297M c1297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1297t_closed)⟩
noncomputable def c1298M : Machine 4 := unpackMachine4 11087361357
noncomputable def c1298tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0400c100f300fcc00c040ff0003300cf0000c000f000fc00ccc
noncomputable def c1298tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf20c3c8333203cc83f32030c83c3203f0400320c0c80332
noncomputable def c1298tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c1298tll c1298tlr
noncomputable def c1298trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ce03f380c0e003380cce03fc83ff20f3c803f20cfc8000e
noncomputable def c1298trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf03f3c0f0f0033c0ccf0003c0c0f030cc033303ccc030f
noncomputable def c1298tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c1298trl c1298trr
noncomputable def c1298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c1298tl c1298tr
noncomputable def c1298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c1298t⟩
theorem c1298tll_closed : every (GhostNGram.checkLocal c1298M c1298S 2) c1298tll.values = true := by
  decide +kernel
theorem c1298tlr_closed : every (GhostNGram.checkLocal c1298M c1298S 2) c1298tlr.values = true := by
  decide +kernel
theorem c1298tl_closed : every (GhostNGram.checkLocal c1298M c1298S 2) c1298tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c1298tll c1298tlr (by decide +kernel) c1298tll_closed c1298tlr_closed
theorem c1298trl_closed : every (GhostNGram.checkLocal c1298M c1298S 2) c1298trl.values = true := by
  decide +kernel
theorem c1298trr_closed : every (GhostNGram.checkLocal c1298M c1298S 2) c1298trr.values = true := by
  decide +kernel
theorem c1298tr_closed : every (GhostNGram.checkLocal c1298M c1298S 2) c1298tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c1298trl c1298trr (by decide +kernel) c1298trl_closed c1298trr_closed
theorem c1298t_closed : every (GhostNGram.checkLocal c1298M c1298S 2) c1298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c1298tl c1298tr (by decide +kernel) c1298tl_closed c1298tr_closed
noncomputable def c1298 : VerifiedNonhalting4 := ⟨c1298M,
  GhostNGram.check_neverHalts c1298M c1298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1298t_closed)⟩
noncomputable def c1299M : Machine 4 := unpackMachine4 12367361357
noncomputable def c1299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c83c130c80f20f3030100c03f003300c1
noncomputable def c1299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0ccc00f033c3ce3fc800e0338033
noncomputable def c1299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1299tl c1299tr
noncomputable def c1299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1299t⟩
theorem c1299tl_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299tl.values = true := by
  decide +kernel
theorem c1299tr_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299tr.values = true := by
  decide +kernel
theorem c1299t_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1299tl c1299tr (by decide +kernel) c1299tl_closed c1299tr_closed
noncomputable def c1299 : VerifiedNonhalting4 := ⟨c1299M,
  GhostNGram.check_neverHalts c1299M c1299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1299t_closed)⟩
noncomputable def c1300M : Machine 4 := unpackMachine4 21327361357
noncomputable def c1300tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c80c10f040cc00c00f00fc0301
noncomputable def c1300tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03fc3ce0fc800e0338033
noncomputable def c1300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1300tl c1300tr
noncomputable def c1300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1300t⟩
theorem c1300tl_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300tl.values = true := by
  decide +kernel
theorem c1300tr_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300tr.values = true := by
  decide +kernel
theorem c1300t_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1300tl c1300tr (by decide +kernel) c1300tl_closed c1300tr_closed
noncomputable def c1300 : VerifiedNonhalting4 := ⟨c1300M,
  GhostNGram.check_neverHalts c1300M c1300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1300t_closed)⟩
noncomputable def c1301M : Machine 4 := unpackMachine4 22607361357
noncomputable def c1301t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc03f03fc3ce00380ce00cc0f20f04c320c040300fc00cc03043f2
noncomputable def c1301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1301t⟩
theorem c1301t_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301t.values = true := by
  decide +kernel
noncomputable def c1301 : VerifiedNonhalting4 := ⟨c1301M,
  GhostNGram.check_neverHalts c1301M c1301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1301t_closed)⟩
noncomputable def c1302M : Machine 4 := unpackMachine4 23887361357
noncomputable def c1302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc03f03fc3ce00380ce00cc0f20f04c320c040300fc00cc03043f2
noncomputable def c1302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1302t⟩
theorem c1302t_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302t.values = true := by
  decide +kernel
noncomputable def c1302 : VerifiedNonhalting4 := ⟨c1302M,
  GhostNGram.check_neverHalts c1302M c1302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1302t_closed)⟩
noncomputable def c1303M : Machine 4 := unpackMachine4 2127361377
noncomputable def c1303t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c030f03338000e0033800330c0c800c100f040cf0000c000f0003300332
noncomputable def c1303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 1 3 2 0x0), c1303t⟩
theorem c1303t_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303t.values = true := by
  decide +kernel
noncomputable def c1303 : VerifiedNonhalting4 := ⟨c1303M,
  GhostNGram.check_neverHalts c1303M c1303S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1303t_closed)⟩
noncomputable def c1304M : Machine 4 := unpackMachine4 3407361377
noncomputable def c1304tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcccb303200cc800320330403c10c0c8000103330cccc003300030003c00cf03033000c1
noncomputable def c1304tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3cccf30003cc0f3300cc00f3033cc0cceccc3800ce00c38000e0c03b300e0cc380033
noncomputable def c1304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c1304tl c1304tr
noncomputable def c1304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1304t⟩
theorem c1304tl_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tl.values = true := by
  decide +kernel
theorem c1304tr_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tr.values = true := by
  decide +kernel
theorem c1304t_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c1304tl c1304tr (by decide +kernel) c1304tl_closed c1304tr_closed
noncomputable def c1304 : VerifiedNonhalting4 := ⟨c1304M,
  GhostNGram.check_neverHalts c1304M c1304S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1304t_closed)⟩
noncomputable def c1305M : Machine 4 := unpackMachine4 4687361377
noncomputable def c1305tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc1303300ccc3333003f0000c000f0033c000cc
noncomputable def c1305tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf20cccb3332003cb303203f0400320c0c80332
noncomputable def c1305tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c1305tll c1305tlr
noncomputable def c1305trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33003380cce00f38330e0c03b300e00c3b330e
noncomputable def c1305trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c030f0033cccf3003ccc0f3033cc000f
noncomputable def c1305tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c1305trl c1305trr
noncomputable def c1305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c1305tl c1305tr
noncomputable def c1305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 4 3 2 0xcc3300), c1305t⟩
theorem c1305tll_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305tll.values = true := by
  decide +kernel
theorem c1305tlr_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305tlr.values = true := by
  decide +kernel
theorem c1305tl_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c1305tll c1305tlr (by decide +kernel) c1305tll_closed c1305tlr_closed
theorem c1305trl_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305trl.values = true := by
  decide +kernel
theorem c1305trr_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305trr.values = true := by
  decide +kernel
theorem c1305tr_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c1305trl c1305trr (by decide +kernel) c1305trl_closed c1305trr_closed
theorem c1305t_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c1305tl c1305tr (by decide +kernel) c1305tl_closed c1305tr_closed
noncomputable def c1305 : VerifiedNonhalting4 := ⟨c1305M,
  GhostNGram.check_neverHalts c1305M c1305S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1305t_closed)⟩
noncomputable def c1306M : Machine 4 := unpackMachine4 5967361377
noncomputable def c1306tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcccc8000e00cc83032cc0c83332003040ccc3333000cc000c00cf03033003c1
noncomputable def c1306tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00c3c0cf3003ccc0f3333cc0cce000cf330ecc038330e00338c033
noncomputable def c1306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1306tl c1306tr
noncomputable def c1306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1306t⟩
theorem c1306tl_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306tl.values = true := by
  decide +kernel
theorem c1306tr_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306tr.values = true := by
  decide +kernel
theorem c1306t_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1306tl c1306tr (by decide +kernel) c1306tl_closed c1306tr_closed
noncomputable def c1306 : VerifiedNonhalting4 := ⟨c1306M,
  GhostNGram.check_neverHalts c1306M c1306S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1306t_closed)⟩
noncomputable def c1307M : Machine 4 := unpackMachine4 8527361377
noncomputable def c1307tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f320ccc80f320f0c803c10c0c8033203f300ccc00f300cf0000c00c300033000c1
noncomputable def c1307tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f0303c030f03ccc0c3300ccc000f033380c0e003383ff20f3c833f2000380033
noncomputable def c1307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c1307tl c1307tr
noncomputable def c1307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c1307t⟩
theorem c1307tl_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tl.values = true := by
  decide +kernel
theorem c1307tr_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tr.values = true := by
  decide +kernel
theorem c1307t_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c1307tl c1307tr (by decide +kernel) c1307tl_closed c1307tr_closed
noncomputable def c1307 : VerifiedNonhalting4 := ⟨c1307M,
  GhostNGram.check_neverHalts c1307M c1307S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1307t_closed)⟩
noncomputable def c1308M : Machine 4 := unpackMachine4 9807361377
noncomputable def c1308tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf040c010030400cc000c000f0033c00001
noncomputable def c1308tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c00330003c00ce0c0c80332000380cce
noncomputable def c1308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1308tl c1308tr
noncomputable def c1308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 1 3 2 0x0), c1308t⟩
theorem c1308tl_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308tl.values = true := by
  decide +kernel
theorem c1308tr_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308tr.values = true := by
  decide +kernel
theorem c1308t_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1308tl c1308tr (by decide +kernel) c1308tl_closed c1308tr_closed
noncomputable def c1308 : VerifiedNonhalting4 := ⟨c1308M,
  GhostNGram.check_neverHalts c1308M c1308S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1308t_closed)⟩
noncomputable def c1309M : Machine 4 := unpackMachine4 11087361377
noncomputable def c1309tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cc803320ccc80c32000c830320f0c800c100f300fcc003300030003c00cf00333003c1
noncomputable def c1309tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3c0c0f00c3c0f33030cc03330003c0cce0303800ce0ffc830f20f3c833f2000380033
noncomputable def c1309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c1309tl c1309tr
noncomputable def c1309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c1309t⟩
theorem c1309tl_closed : every (GhostNGram.checkLocal c1309M c1309S 2) c1309tl.values = true := by
  decide +kernel
theorem c1309tr_closed : every (GhostNGram.checkLocal c1309M c1309S 2) c1309tr.values = true := by
  decide +kernel
theorem c1309t_closed : every (GhostNGram.checkLocal c1309M c1309S 2) c1309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c1309tl c1309tr (by decide +kernel) c1309tl_closed c1309tr_closed
noncomputable def c1309 : VerifiedNonhalting4 := ⟨c1309M,
  GhostNGram.check_neverHalts c1309M c1309S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1309t_closed)⟩
noncomputable def c1310M : Machine 4 := unpackMachine4 12367361377
noncomputable def c1310t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3c0c330003c0cce0003800ce000cc033200f043032033300030033c000cc003043332
noncomputable def c1310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 1 3 2 0x0), c1310t⟩
theorem c1310t_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310t.values = true := by
  decide +kernel
noncomputable def c1310 : VerifiedNonhalting4 := ⟨c1310M,
  GhostNGram.check_neverHalts c1310M c1310S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1310t_closed)⟩
noncomputable def c1311M : Machine 4 := unpackMachine4 17487361377
noncomputable def c1311tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc803c10c0c8033200f300fcc000c00cf00033000c1
noncomputable def c1311tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc0033000fc033f0003800ce0f3c833f20ffc80cce
noncomputable def c1311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c1311tl c1311tr
noncomputable def c1311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c1311t⟩
theorem c1311tl_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311tl.values = true := by
  decide +kernel
theorem c1311tr_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311tr.values = true := by
  decide +kernel
theorem c1311t_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c1311tl c1311tr (by decide +kernel) c1311tl_closed c1311tr_closed
noncomputable def c1311 : VerifiedNonhalting4 := ⟨c1311M,
  GhostNGram.check_neverHalts c1311M c1311S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1311t_closed)⟩
noncomputable def c1312M : Machine 4 := unpackMachine4 18767361377
noncomputable def c1312tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x24d91f59d34e364001f4900026759ba800219d66ea24d90007d24000000006000001f597900114001f492ad90007d24
noncomputable def c1312tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x8aae759d3493659d674d2ad96759d34e3659d674d08ae1f59d34e3647d674d08aa9f59d3482aa7d674d20ae1f59d34
noncomputable def c1312tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2944501390644) c1312tlll c1312tllr
noncomputable def c1312tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2000050e0001acde1048a480003826c920000e080006b2f20122b99d674d20ae6759d340000000c8040006b37811
noncomputable def c1312tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1556eb3acca555a03eb3295c680facca6c9baceb328002675953e555a000247800200facaa00087d654f9b2680facca
noncomputable def c1312tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1865760639262) c1312tlrl c1312tlrr
noncomputable def c1312tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244899872052) c1312tll c1312tlr
noncomputable def c1312trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1556eb3a966555a03ea5995c680fa9666c9bacea598008675955e0115aceb9581056b3ae5600207d65579b2680fa966
noncomputable def c1312trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1056b3aae7011403eab9c10500faae70115aceab9e4d900004830115aceb3c81056b3acf20114000120ead90000483
noncomputable def c1312trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1496505887078) c1312trll c1312trlr
noncomputable def c1312trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20aa9f596ebab647d65baf8d91f596eb22aa7d65bae0aa80076ebab64001dbaf8d900076eb22aa001dbae4d91f596eb
noncomputable def c1312trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x82b99d65bae0aae7596eb22b99d65baf8d967596eb82b87d65bae4d967596ebab659d65bac8aae7596eb
noncomputable def c1312trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 596496455403) c1312trrl c1312trrr
noncomputable def c1312tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2532151686891) c1312trl c1312trr
noncomputable def c1312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1496505887946) c1312tl c1312tr
noncomputable def c1312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x359d00faceb27d640038000), (unpackWindows 15 3 5 0x105708ae415522abc6caad949b20020ae35556b64d041402280020000), c1312t⟩
theorem c1312tlll_closed : every (GhostNGram.checkLocal c1312M c1312S 2) c1312tlll.values = true := by
  decide +kernel
theorem c1312tllr_closed : every (GhostNGram.checkLocal c1312M c1312S 2) c1312tllr.values = true := by
  decide +kernel
theorem c1312tll_closed : every (GhostNGram.checkLocal c1312M c1312S 2) c1312tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2944501390644) c1312tlll c1312tllr (by decide +kernel) c1312tlll_closed c1312tllr_closed
theorem c1312tlrl_closed : every (GhostNGram.checkLocal c1312M c1312S 2) c1312tlrl.values = true := by
  decide +kernel
theorem c1312tlrr_closed : every (GhostNGram.checkLocal c1312M c1312S 2) c1312tlrr.values = true := by
  decide +kernel
theorem c1312tlr_closed : every (GhostNGram.checkLocal c1312M c1312S 2) c1312tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1865760639262) c1312tlrl c1312tlrr (by decide +kernel) c1312tlrl_closed c1312tlrr_closed
theorem c1312tl_closed : every (GhostNGram.checkLocal c1312M c1312S 2) c1312tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244899872052) c1312tll c1312tlr (by decide +kernel) c1312tll_closed c1312tlr_closed
theorem c1312trll_closed : every (GhostNGram.checkLocal c1312M c1312S 2) c1312trll.values = true := by
  decide +kernel
theorem c1312trlr_closed : every (GhostNGram.checkLocal c1312M c1312S 2) c1312trlr.values = true := by
  decide +kernel
theorem c1312trl_closed : every (GhostNGram.checkLocal c1312M c1312S 2) c1312trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1496505887078) c1312trll c1312trlr (by decide +kernel) c1312trll_closed c1312trlr_closed
theorem c1312trrl_closed : every (GhostNGram.checkLocal c1312M c1312S 2) c1312trrl.values = true := by
  decide +kernel
theorem c1312trrr_closed : every (GhostNGram.checkLocal c1312M c1312S 2) c1312trrr.values = true := by
  decide +kernel
theorem c1312trr_closed : every (GhostNGram.checkLocal c1312M c1312S 2) c1312trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 596496455403) c1312trrl c1312trrr (by decide +kernel) c1312trrl_closed c1312trrr_closed
theorem c1312tr_closed : every (GhostNGram.checkLocal c1312M c1312S 2) c1312tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2532151686891) c1312trl c1312trr (by decide +kernel) c1312trl_closed c1312trr_closed
theorem c1312t_closed : every (GhostNGram.checkLocal c1312M c1312S 2) c1312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1496505887946) c1312tl c1312tr (by decide +kernel) c1312tl_closed c1312tr_closed
noncomputable def c1312 : VerifiedNonhalting4 := ⟨c1312M,
  GhostNGram.check_neverHalts c1312M c1312S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1312t_closed)⟩
noncomputable def c1313M : Machine 4 := unpackMachine4 21327361377
noncomputable def c1313t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc033f03338000e0033800330c0c800c100f040cf0000c000f0003300332
noncomputable def c1313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 1 3 2 0x0), c1313t⟩
theorem c1313t_closed : every (GhostNGram.checkLocal c1313M c1313S 2) c1313t.values = true := by
  decide +kernel
noncomputable def c1313 : VerifiedNonhalting4 := ⟨c1313M,
  GhostNGram.check_neverHalts c1313M c1313S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1313t_closed)⟩
noncomputable def c1314M : Machine 4 := unpackMachine4 22607361377
noncomputable def c1314tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xe0cccb3332cc0c803c10c0c80332003040ccc3333000cc000c00cf0303300cc1
noncomputable def c1314tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc033f033cc00f3303ccccf3000cc00ce03338330ecc038030eccc38c033
noncomputable def c1314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1314tl c1314tr
noncomputable def c1314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1314t⟩
theorem c1314tl_closed : every (GhostNGram.checkLocal c1314M c1314S 2) c1314tl.values = true := by
  decide +kernel
theorem c1314tr_closed : every (GhostNGram.checkLocal c1314M c1314S 2) c1314tr.values = true := by
  decide +kernel
theorem c1314t_closed : every (GhostNGram.checkLocal c1314M c1314S 2) c1314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1314tl c1314tr (by decide +kernel) c1314tl_closed c1314tr_closed
noncomputable def c1314 : VerifiedNonhalting4 := ⟨c1314M,
  GhostNGram.check_neverHalts c1314M c1314S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1314t_closed)⟩
noncomputable def c1315M : Machine 4 := unpackMachine4 23887361377
noncomputable def c1315tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf200fc8033203f043032003c800cc0030403f0000c00cf003fc003c1
noncomputable def c1315tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffc0fff00cfc00ff033fc0fce000cc0cce0003800ce00f38003f
noncomputable def c1315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c1315tl c1315tr
noncomputable def c1315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 1 3 2 0x0), c1315t⟩
theorem c1315tl_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315tl.values = true := by
  decide +kernel
theorem c1315tr_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315tr.values = true := by
  decide +kernel
theorem c1315t_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c1315tl c1315tr (by decide +kernel) c1315tl_closed c1315tr_closed
noncomputable def c1315 : VerifiedNonhalting4 := ⟨c1315M,
  GhostNGram.check_neverHalts c1315M c1315S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1315t_closed)⟩
noncomputable def c1316M : Machine 4 := unpackMachine4 25167361377
noncomputable def c1316tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcccc8000e00cc83032cc0c83332003040ccc3333000cc000c00cf03033003c1
noncomputable def c1316tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f00cfc0cf3003ccc0f3333cc0cce000cf330ecc038330e00338c033
noncomputable def c1316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1316tl c1316tr
noncomputable def c1316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1316t⟩
theorem c1316tl_closed : every (GhostNGram.checkLocal c1316M c1316S 2) c1316tl.values = true := by
  decide +kernel
theorem c1316tr_closed : every (GhostNGram.checkLocal c1316M c1316S 2) c1316tr.values = true := by
  decide +kernel
theorem c1316t_closed : every (GhostNGram.checkLocal c1316M c1316S 2) c1316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1316tl c1316tr (by decide +kernel) c1316tl_closed c1316tr_closed
noncomputable def c1316 : VerifiedNonhalting4 := ⟨c1316M,
  GhostNGram.check_neverHalts c1316M c1316S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1316t_closed)⟩
noncomputable def c1317M : Machine 4 := unpackMachine4 847425437
noncomputable def c1317t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc033c0cc30e0038c0ecc38ccd03070c103f0030f0c0c3cc3f0c32
noncomputable def c1317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1317t⟩
theorem c1317t_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317t.values = true := by
  decide +kernel
noncomputable def c1317 : VerifiedNonhalting4 := ⟨c1317M,
  GhostNGram.check_neverHalts c1317M c1317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1317t_closed)⟩
noncomputable def c1318M : Machine 4 := unpackMachine4 847457437
noncomputable def c1318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d03f3c010307cf000c3c3033c0c3c
noncomputable def c1318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc32003bffdf3f43fd3ff7032
noncomputable def c1318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1318tl c1318tr
noncomputable def c1318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1318t⟩
theorem c1318tl_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318tl.values = true := by
  decide +kernel
theorem c1318tr_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318tr.values = true := by
  decide +kernel
theorem c1318t_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1318tl c1318tr (by decide +kernel) c1318tl_closed c1318tr_closed
noncomputable def c1318 : VerifiedNonhalting4 := ⟨c1318M,
  GhostNGram.check_neverHalts c1318M c1318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1318t_closed)⟩
noncomputable def c1319M : Machine 4 := unpackMachine4 847489437
noncomputable def c1319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccc320038cfdfff00c1f3f43fc33f3cfcf0f0030f0c0c3c03f0ffc
noncomputable def c1319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1319t⟩
theorem c1319t_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319t.values = true := by
  decide +kernel
noncomputable def c1319 : VerifiedNonhalting4 := ⟨c1319M,
  GhostNGram.check_neverHalts c1319M c1319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1319t_closed)⟩
noncomputable def c1320M : Machine 4 := unpackMachine4 847449457
noncomputable def c1320tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304cfcf3f3c01f3c3c3c00c3c3033c00fc
noncomputable def c1320tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf03230c800e0ff4ffdf0f4cfdf3f7ffd
noncomputable def c1320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1320tl c1320tr
noncomputable def c1320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1320t⟩
theorem c1320tl_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320tl.values = true := by
  decide +kernel
theorem c1320tr_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320tr.values = true := by
  decide +kernel
theorem c1320t_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1320tl c1320tr (by decide +kernel) c1320tl_closed c1320tr_closed
noncomputable def c1320 : VerifiedNonhalting4 := ⟨c1320M,
  GhostNGram.check_neverHalts c1320M c1320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1320t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part112
