import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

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

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part112
noncomputable def c1321M : Machine 4 := unpackMachine4 847457457
noncomputable def c1321tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f40c130f40fc00c0cf0f3c3c01
noncomputable def c1321tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc32003bffdf3f43fd3ff7032
noncomputable def c1321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1321tl c1321tr
noncomputable def c1321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1321t⟩
theorem c1321tl_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321tl.values = true := by
  decide +kernel
theorem c1321tr_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321tr.values = true := by
  decide +kernel
theorem c1321t_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1321tl c1321tr (by decide +kernel) c1321tl_closed c1321tr_closed
noncomputable def c1321 : VerifiedNonhalting4 := ⟨c1321M,
  GhostNGram.check_neverHalts c1321M c1321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1321t_closed)⟩
noncomputable def c1322M : Machine 4 := unpackMachine4 3407361497
noncomputable def c1322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0700103070c103f30fc00c00f0c3c0001
noncomputable def c1322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fc338033003c00e3f0403230c80ce
noncomputable def c1322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1322tl c1322tr
noncomputable def c1322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1322t⟩
theorem c1322tl_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322tl.values = true := by
  decide +kernel
theorem c1322tr_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322tr.values = true := by
  decide +kernel
theorem c1322t_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1322tl c1322tr (by decide +kernel) c1322tl_closed c1322tr_closed
noncomputable def c1322 : VerifiedNonhalting4 := ⟨c1322M,
  GhostNGram.check_neverHalts c1322M c1322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1322t_closed)⟩
noncomputable def c1323M : Machine 4 := unpackMachine4 23887361497
noncomputable def c1323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcc3f03fc03303383ce00fc3f230c80f203040300fc00fc0f0400e
noncomputable def c1323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1323t⟩
theorem c1323t_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323t.values = true := by
  decide +kernel
noncomputable def c1323 : VerifiedNonhalting4 := ⟨c1323M,
  GhostNGram.check_neverHalts c1323M c1323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1323t_closed)⟩
noncomputable def c1324M : Machine 4 := unpackMachine4 2127361537
noncomputable def c1324t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c3ce00380ce00cc3c10ff00c100f003003c03f003f0c32
noncomputable def c1324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1324t⟩
theorem c1324t_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324t.values = true := by
  decide +kernel
noncomputable def c1324 : VerifiedNonhalting4 := ⟨c1324M,
  GhostNGram.check_neverHalts c1324M c1324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1324t_closed)⟩
noncomputable def c1325M : Machine 4 := unpackMachine4 4687361537
noncomputable def c1325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf003c0cf0f3800e033803300c80c10f043f000c00f003f0c32
noncomputable def c1325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1325t⟩
theorem c1325t_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325t.values = true := by
  decide +kernel
noncomputable def c1325 : VerifiedNonhalting4 := ⟨c1325M,
  GhostNGram.check_neverHalts c1325M c1325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1325t_closed)⟩
noncomputable def c1326M : Machine 4 := unpackMachine4 5967361537
noncomputable def c1326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c03303383ce003c3c130c80fc00c03f0030400e
noncomputable def c1326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1326t⟩
theorem c1326t_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326t.values = true := by
  decide +kernel
noncomputable def c1326 : VerifiedNonhalting4 := ⟨c1326M,
  GhostNGram.check_neverHalts c1326M c1326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1326t_closed)⟩
noncomputable def c1327M : Machine 4 := unpackMachine4 9807361537
noncomputable def c1327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x320c040c10f040fc00c00f00fc0001
noncomputable def c1327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf00cc00f033c0ce03c83f200383ce
noncomputable def c1327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1327tl c1327tr
noncomputable def c1327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1327t⟩
theorem c1327tl_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327tl.values = true := by
  decide +kernel
theorem c1327tr_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327tr.values = true := by
  decide +kernel
theorem c1327t_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1327tl c1327tr (by decide +kernel) c1327tl_closed c1327tr_closed
noncomputable def c1327 : VerifiedNonhalting4 := ⟨c1327M,
  GhostNGram.check_neverHalts c1327M c1327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1327t_closed)⟩
noncomputable def c1328M : Machine 4 := unpackMachine4 11087361537
noncomputable def c1328tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3040cfc00ff00ffc00fc00ff0000c000f0033c000fc
noncomputable def c1328tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c8333203cc83f32030c83c3203f0400320c0c80332
noncomputable def c1328tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c1328tll c1328tlr
noncomputable def c1328trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cc03ce03f3800330303800ce0cfc83ff2000380cce
noncomputable def c1328trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf0033c0ccf00f3c030f03ccc000f0303c0f0f
noncomputable def c1328tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 819) c1328trl c1328trr
noncomputable def c1328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c1328tl c1328tr
noncomputable def c1328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c1328t⟩
theorem c1328tll_closed : every (GhostNGram.checkLocal c1328M c1328S 2) c1328tll.values = true := by
  decide +kernel
theorem c1328tlr_closed : every (GhostNGram.checkLocal c1328M c1328S 2) c1328tlr.values = true := by
  decide +kernel
theorem c1328tl_closed : every (GhostNGram.checkLocal c1328M c1328S 2) c1328tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c1328tll c1328tlr (by decide +kernel) c1328tll_closed c1328tlr_closed
theorem c1328trl_closed : every (GhostNGram.checkLocal c1328M c1328S 2) c1328trl.values = true := by
  decide +kernel
theorem c1328trr_closed : every (GhostNGram.checkLocal c1328M c1328S 2) c1328trr.values = true := by
  decide +kernel
theorem c1328tr_closed : every (GhostNGram.checkLocal c1328M c1328S 2) c1328tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 819) c1328trl c1328trr (by decide +kernel) c1328trl_closed c1328trr_closed
theorem c1328t_closed : every (GhostNGram.checkLocal c1328M c1328S 2) c1328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c1328tl c1328tr (by decide +kernel) c1328tl_closed c1328tr_closed
noncomputable def c1328 : VerifiedNonhalting4 := ⟨c1328M,
  GhostNGram.check_neverHalts c1328M c1328S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1328t_closed)⟩
noncomputable def c1329M : Machine 4 := unpackMachine4 12367361537
noncomputable def c1329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c83c130c83fc00c03f003f00c1
noncomputable def c1329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c03300380ce0f38333
noncomputable def c1329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1329tl c1329tr
noncomputable def c1329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1329t⟩
theorem c1329tl_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329tl.values = true := by
  decide +kernel
theorem c1329tr_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329tr.values = true := by
  decide +kernel
theorem c1329t_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1329tl c1329tr (by decide +kernel) c1329tl_closed c1329tr_closed
noncomputable def c1329 : VerifiedNonhalting4 := ⟨c1329M,
  GhostNGram.check_neverHalts c1329M c1329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1329t_closed)⟩
noncomputable def c1330M : Machine 4 := unpackMachine4 14927361537
noncomputable def c1330t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33003fc30320003803ce003f000c1000c003f00c0f00fc1
noncomputable def c1330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c1330t⟩
theorem c1330t_closed : every (GhostNGram.checkLocal c1330M c1330S 2) c1330t.values = true := by
  decide +kernel
noncomputable def c1330 : VerifiedNonhalting4 := ⟨c1330M,
  GhostNGram.check_neverHalts c1330M c1330S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1330t_closed)⟩
noncomputable def c1331M : Machine 4 := unpackMachine4 18767361537
noncomputable def c1331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3200383c1fff00c130cbcfc0ff00fc00c03f033f0ffc
noncomputable def c1331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc03f30fcc330f38033f0cfc3f
noncomputable def c1331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1331tl c1331tr
noncomputable def c1331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1331t⟩
theorem c1331tl_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331tl.values = true := by
  decide +kernel
theorem c1331tr_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331tr.values = true := by
  decide +kernel
theorem c1331t_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1331tl c1331tr (by decide +kernel) c1331tl_closed c1331tr_closed
noncomputable def c1331 : VerifiedNonhalting4 := ⟨c1331M,
  GhostNGram.check_neverHalts c1331M c1331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1331t_closed)⟩
noncomputable def c1332M : Machine 4 := unpackMachine4 21327361537
noncomputable def c1332t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff00cc0ce0f3803f30c80c10f043f000c00f003f000e
noncomputable def c1332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1332t⟩
theorem c1332t_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332t.values = true := by
  decide +kernel
noncomputable def c1332 : VerifiedNonhalting4 := ⟨c1332M,
  GhostNGram.check_neverHalts c1332M c1332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1332t_closed)⟩
noncomputable def c1333M : Machine 4 := unpackMachine4 22607361537
noncomputable def c1333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc03303383ce00fc3c130c80fc00c03f0030400e
noncomputable def c1333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1333t⟩
theorem c1333t_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333t.values = true := by
  decide +kernel
noncomputable def c1333 : VerifiedNonhalting4 := ⟨c1333M,
  GhostNGram.check_neverHalts c1333M c1333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1333t_closed)⟩
noncomputable def c1334M : Machine 4 := unpackMachine4 23887361537
noncomputable def c1334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff00fc0ff0f3800e033803303c83c130c80fc00c03f003043f2
noncomputable def c1334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1334t⟩
theorem c1334t_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334t.values = true := by
  decide +kernel
noncomputable def c1334 : VerifiedNonhalting4 := ⟨c1334M,
  GhostNGram.check_neverHalts c1334M c1334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1334t_closed)⟩
noncomputable def c1335M : Machine 4 := unpackMachine4 2127361557
noncomputable def c1335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00380ce00cc3c100c00fc0304c32
noncomputable def c1335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1335t⟩
theorem c1335t_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335t.values = true := by
  decide +kernel
noncomputable def c1335 : VerifiedNonhalting4 := ⟨c1335M,
  GhostNGram.check_neverHalts c1335M c1335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1335t_closed)⟩
noncomputable def c1336M : Machine 4 := unpackMachine4 3407361557
noncomputable def c1336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f30c800e03380c10f040fc00c00f00004032
noncomputable def c1336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1336t⟩
theorem c1336t_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336t.values = true := by
  decide +kernel
noncomputable def c1336 : VerifiedNonhalting4 := ⟨c1336M,
  GhostNGram.check_neverHalts c1336M c1336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1336t_closed)⟩
noncomputable def c1337M : Machine 4 := unpackMachine4 4687361557
noncomputable def c1337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003cc3200380ce03043c100c00f003f0032
noncomputable def c1337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1337t⟩
theorem c1337t_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337t.values = true := by
  decide +kernel
noncomputable def c1337 : VerifiedNonhalting4 := ⟨c1337M,
  GhostNGram.check_neverHalts c1337M c1337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1337t_closed)⟩
noncomputable def c1338M : Machine 4 := unpackMachine4 5967361557
noncomputable def c1338t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00380ce00cc3c100c00fc0304c32
noncomputable def c1338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1338t⟩
theorem c1338t_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338t.values = true := by
  decide +kernel
noncomputable def c1338 : VerifiedNonhalting4 := ⟨c1338M,
  GhostNGram.check_neverHalts c1338M c1338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1338t_closed)⟩
noncomputable def c1339M : Machine 4 := unpackMachine4 8527361557
noncomputable def c1339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00380ce00cc3c100c00fc0304c32
noncomputable def c1339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1339t⟩
theorem c1339t_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339t.values = true := by
  decide +kernel
noncomputable def c1339 : VerifiedNonhalting4 := ⟨c1339M,
  GhostNGram.check_neverHalts c1339M c1339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1339t_closed)⟩
noncomputable def c1340M : Machine 4 := unpackMachine4 9807361557
noncomputable def c1340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f30c800e03380c10f040fc00c00f00004032
noncomputable def c1340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1340t⟩
theorem c1340t_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340t.values = true := by
  decide +kernel
noncomputable def c1340 : VerifiedNonhalting4 := ⟨c1340M,
  GhostNGram.check_neverHalts c1340M c1340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1340t_closed)⟩
noncomputable def c1341M : Machine 4 := unpackMachine4 11087361557
noncomputable def c1341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003cc3200380ce03043c100c00f003f0032
noncomputable def c1341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1341t⟩
theorem c1341t_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341t.values = true := by
  decide +kernel
noncomputable def c1341 : VerifiedNonhalting4 := ⟨c1341M,
  GhostNGram.check_neverHalts c1341M c1341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1341t_closed)⟩
noncomputable def c1342M : Machine 4 := unpackMachine4 12367361557
noncomputable def c1342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00380ce00cc3c100c00fc0304c32
noncomputable def c1342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1342t⟩
theorem c1342t_closed : every (GhostNGram.checkLocal c1342M c1342S 1) c1342t.values = true := by
  decide +kernel
noncomputable def c1342 : VerifiedNonhalting4 := ⟨c1342M,
  GhostNGram.check_neverHalts c1342M c1342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1342t_closed)⟩
noncomputable def c1343M : Machine 4 := unpackMachine4 17487361557
noncomputable def c1343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00380ce00cc3c100c00fc0304c32
noncomputable def c1343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1343t⟩
theorem c1343t_closed : every (GhostNGram.checkLocal c1343M c1343S 1) c1343t.values = true := by
  decide +kernel
noncomputable def c1343 : VerifiedNonhalting4 := ⟨c1343M,
  GhostNGram.check_neverHalts c1343M c1343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1343t_closed)⟩
noncomputable def c1344M : Machine 4 := unpackMachine4 21327361557
noncomputable def c1344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e033803303043c100c00f003f0c32
noncomputable def c1344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1344t⟩
theorem c1344t_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344t.values = true := by
  decide +kernel
noncomputable def c1344 : VerifiedNonhalting4 := ⟨c1344M,
  GhostNGram.check_neverHalts c1344M c1344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1344t_closed)⟩
noncomputable def c1345M : Machine 4 := unpackMachine4 22607361557
noncomputable def c1345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00380ce00cc3c100c00fc0304c32
noncomputable def c1345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1345t⟩
theorem c1345t_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345t.values = true := by
  decide +kernel
noncomputable def c1345 : VerifiedNonhalting4 := ⟨c1345M,
  GhostNGram.check_neverHalts c1345M c1345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1345t_closed)⟩
noncomputable def c1346M : Machine 4 := unpackMachine4 23887361557
noncomputable def c1346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff00fc0ff0f3800e033803303c83c130c80fc00c03f003043f2
noncomputable def c1346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1346t⟩
theorem c1346t_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346t.values = true := by
  decide +kernel
noncomputable def c1346 : VerifiedNonhalting4 := ⟨c1346M,
  GhostNGram.check_neverHalts c1346M c1346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1346t_closed)⟩
noncomputable def c1347M : Machine 4 := unpackMachine4 25167361557
noncomputable def c1347tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc320f073c13f040c100c00fcc3f30c1
noncomputable def c1347tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f3c3cc03330380cec33b033
noncomputable def c1347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1347tl c1347tr
noncomputable def c1347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1347t⟩
theorem c1347tl_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347tl.values = true := by
  decide +kernel
theorem c1347tr_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347tr.values = true := by
  decide +kernel
theorem c1347t_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1347tl c1347tr (by decide +kernel) c1347tl_closed c1347tr_closed
noncomputable def c1347 : VerifiedNonhalting4 := ⟨c1347M,
  GhostNGram.check_neverHalts c1347M c1347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1347t_closed)⟩
noncomputable def c1348M : Machine 4 := unpackMachine4 2127361577
noncomputable def c1348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c80c10f040fc00c03f000f03fc
noncomputable def c1348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c3ce0fc800e0338033
noncomputable def c1348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1348tl c1348tr
noncomputable def c1348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1348t⟩
theorem c1348tl_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348tl.values = true := by
  decide +kernel
theorem c1348tr_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348tr.values = true := by
  decide +kernel
theorem c1348t_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1348tl c1348tr (by decide +kernel) c1348tl_closed c1348tr_closed
noncomputable def c1348 : VerifiedNonhalting4 := ⟨c1348M,
  GhostNGram.check_neverHalts c1348M c1348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1348t_closed)⟩
noncomputable def c1349M : Machine 4 := unpackMachine4 4687361577
noncomputable def c1349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c3ce00380ce00ccc320f0403203f003003c03f003043f2
noncomputable def c1349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1349t⟩
theorem c1349t_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349t.values = true := by
  decide +kernel
noncomputable def c1349 : VerifiedNonhalting4 := ⟨c1349M,
  GhostNGram.check_neverHalts c1349M c1349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1349t_closed)⟩
noncomputable def c1350M : Machine 4 := unpackMachine4 5967361577
noncomputable def c1350t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf00cc0ce0f3800f0fc83c130c80fc00c03f0030400e
noncomputable def c1350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1350t⟩
theorem c1350t_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350t.values = true := by
  decide +kernel
noncomputable def c1350 : VerifiedNonhalting4 := ⟨c1350M,
  GhostNGram.check_neverHalts c1350M c1350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1350t_closed)⟩
noncomputable def c1351M : Machine 4 := unpackMachine4 9807361577
noncomputable def c1351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x320c040c10f040fc00c00f00fc0001
noncomputable def c1351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf00cc00f033c0ce03c83f200383ce
noncomputable def c1351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1351tl c1351tr
noncomputable def c1351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1351t⟩
theorem c1351tl_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351tl.values = true := by
  decide +kernel
theorem c1351tr_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351tr.values = true := by
  decide +kernel
theorem c1351t_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1351tl c1351tr (by decide +kernel) c1351tl_closed c1351tr_closed
noncomputable def c1351 : VerifiedNonhalting4 := ⟨c1351M,
  GhostNGram.check_neverHalts c1351M c1351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1351t_closed)⟩
noncomputable def c1352M : Machine 4 := unpackMachine4 11087361577
noncomputable def c1352tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0403fc03ff000c103fc000fc000c000f0033c00cfc
noncomputable def c1352tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3c80f320fcc830f20f0c80332000c83032030c83332
noncomputable def c1352tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c1352tll c1352tlr
noncomputable def c1352trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0cce00f380fce000380c0e0cfc80ff20ffc800ce
noncomputable def c1352trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3c00cf0333c03cf0303c030f00ccc0f330003c0f0f
noncomputable def c1352tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3123) c1352trl c1352trr
noncomputable def c1352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1352tl c1352tr
noncomputable def c1352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c1352t⟩
theorem c1352tll_closed : every (GhostNGram.checkLocal c1352M c1352S 2) c1352tll.values = true := by
  decide +kernel
theorem c1352tlr_closed : every (GhostNGram.checkLocal c1352M c1352S 2) c1352tlr.values = true := by
  decide +kernel
theorem c1352tl_closed : every (GhostNGram.checkLocal c1352M c1352S 2) c1352tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c1352tll c1352tlr (by decide +kernel) c1352tll_closed c1352tlr_closed
theorem c1352trl_closed : every (GhostNGram.checkLocal c1352M c1352S 2) c1352trl.values = true := by
  decide +kernel
theorem c1352trr_closed : every (GhostNGram.checkLocal c1352M c1352S 2) c1352trr.values = true := by
  decide +kernel
theorem c1352tr_closed : every (GhostNGram.checkLocal c1352M c1352S 2) c1352tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3123) c1352trl c1352trr (by decide +kernel) c1352trl_closed c1352trr_closed
theorem c1352t_closed : every (GhostNGram.checkLocal c1352M c1352S 2) c1352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1352tl c1352tr (by decide +kernel) c1352tl_closed c1352tr_closed
noncomputable def c1352 : VerifiedNonhalting4 := ⟨c1352M,
  GhostNGram.check_neverHalts c1352M c1352S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1352t_closed)⟩
noncomputable def c1353M : Machine 4 := unpackMachine4 12367361577
noncomputable def c1353tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f20f04c3233c83fc00c03f003f00c1
noncomputable def c1353tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c03300380ce0f38333
noncomputable def c1353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1353tl c1353tr
noncomputable def c1353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1353t⟩
theorem c1353tl_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353tl.values = true := by
  decide +kernel
theorem c1353tr_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353tr.values = true := by
  decide +kernel
theorem c1353t_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1353tl c1353tr (by decide +kernel) c1353tl_closed c1353tr_closed
noncomputable def c1353 : VerifiedNonhalting4 := ⟨c1353M,
  GhostNGram.check_neverHalts c1353M c1353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1353t_closed)⟩
noncomputable def c1354M : Machine 4 := unpackMachine4 17487361577
noncomputable def c1354tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303233ff000c103f04c0fc000c00ff0003f00ffc
noncomputable def c1354tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03b3ff2000380ff200fc833f2ccfc83ff2
noncomputable def c1354tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1354tll c1354tlr
noncomputable def c1354trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff380fce0ff3833ce0c33b30ce00f3b33ce
noncomputable def c1354trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffcc3ff03ffcc0ff300ccc03f003fc03ff
noncomputable def c1354tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c1354trl c1354trr
noncomputable def c1354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208910) c1354tl c1354tr
noncomputable def c1354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1354t⟩
theorem c1354tll_closed : every (GhostNGram.checkLocal c1354M c1354S 2) c1354tll.values = true := by
  decide +kernel
theorem c1354tlr_closed : every (GhostNGram.checkLocal c1354M c1354S 2) c1354tlr.values = true := by
  decide +kernel
theorem c1354tl_closed : every (GhostNGram.checkLocal c1354M c1354S 2) c1354tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1354tll c1354tlr (by decide +kernel) c1354tll_closed c1354tlr_closed
theorem c1354trl_closed : every (GhostNGram.checkLocal c1354M c1354S 2) c1354trl.values = true := by
  decide +kernel
theorem c1354trr_closed : every (GhostNGram.checkLocal c1354M c1354S 2) c1354trr.values = true := by
  decide +kernel
theorem c1354tr_closed : every (GhostNGram.checkLocal c1354M c1354S 2) c1354tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c1354trl c1354trr (by decide +kernel) c1354trl_closed c1354trr_closed
theorem c1354t_closed : every (GhostNGram.checkLocal c1354M c1354S 2) c1354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208910) c1354tl c1354tr (by decide +kernel) c1354tl_closed c1354tr_closed
noncomputable def c1354 : VerifiedNonhalting4 := ⟨c1354M,
  GhostNGram.check_neverHalts c1354M c1354S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1354t_closed)⟩
noncomputable def c1355M : Machine 4 := unpackMachine4 18767361577
noncomputable def c1355tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f032003040fc10c0c8f0fc000c00ff0003f3f0fc
noncomputable def c1355tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf033fcf380fce000cf33ce0003803ce0cf38f3ce
noncomputable def c1355tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1355tll c1355tlr
noncomputable def c1355trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0ff303ffc0ff0c3fff03f0c0ff303f3c0fc00ff
noncomputable def c1355trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffc3fff3fffff3ff00ffc33ff3cffc0fff
noncomputable def c1355tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258303) c1355trl c1355trr
noncomputable def c1355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c1355tl c1355tr
noncomputable def c1355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1355t⟩
theorem c1355tll_closed : every (GhostNGram.checkLocal c1355M c1355S 2) c1355tll.values = true := by
  decide +kernel
theorem c1355tlr_closed : every (GhostNGram.checkLocal c1355M c1355S 2) c1355tlr.values = true := by
  decide +kernel
theorem c1355tl_closed : every (GhostNGram.checkLocal c1355M c1355S 2) c1355tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1355tll c1355tlr (by decide +kernel) c1355tll_closed c1355tlr_closed
theorem c1355trl_closed : every (GhostNGram.checkLocal c1355M c1355S 2) c1355trl.values = true := by
  decide +kernel
theorem c1355trr_closed : every (GhostNGram.checkLocal c1355M c1355S 2) c1355trr.values = true := by
  decide +kernel
theorem c1355tr_closed : every (GhostNGram.checkLocal c1355M c1355S 2) c1355tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258303) c1355trl c1355trr (by decide +kernel) c1355trl_closed c1355trr_closed
theorem c1355t_closed : every (GhostNGram.checkLocal c1355M c1355S 2) c1355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c1355tl c1355tr (by decide +kernel) c1355tl_closed c1355tr_closed
noncomputable def c1355 : VerifiedNonhalting4 := ⟨c1355M,
  GhostNGram.check_neverHalts c1355M c1355S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1355t_closed)⟩
noncomputable def c1356M : Machine 4 := unpackMachine4 21327361577
noncomputable def c1356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff00fc0ff0f3800e033803330c80c10f043f000c00f003f03f2
noncomputable def c1356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1356t⟩
theorem c1356t_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356t.values = true := by
  decide +kernel
noncomputable def c1356 : VerifiedNonhalting4 := ⟨c1356M,
  GhostNGram.check_neverHalts c1356M c1356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1356t_closed)⟩
noncomputable def c1357M : Machine 4 := unpackMachine4 22607361577
noncomputable def c1357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff00cc0ce0f3803f0fc83c130c80fc00c03f0030400e
noncomputable def c1357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1357t⟩
theorem c1357t_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357t.values = true := by
  decide +kernel
noncomputable def c1357 : VerifiedNonhalting4 := ⟨c1357M,
  GhostNGram.check_neverHalts c1357M c1357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1357t_closed)⟩
noncomputable def c1358M : Machine 4 := unpackMachine4 23887361577
noncomputable def c1358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff00fc0ff0f3800e033803303c83c130c80fc00c03f003043f2
noncomputable def c1358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1358t⟩
theorem c1358t_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358t.values = true := by
  decide +kernel
noncomputable def c1358 : VerifiedNonhalting4 := ⟨c1358M,
  GhostNGram.check_neverHalts c1358M c1358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1358t_closed)⟩
noncomputable def c1359M : Machine 4 := unpackMachine4 25167361577
noncomputable def c1359tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f23cfc83032003040fc1cc0c83ffc3fff000fc000c00ff0f03f3fffc
noncomputable def c1359tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f383fce0cf38f3cefcf38f0cefc33bf00e00038f00e0c33803ce
noncomputable def c1359tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c1359tll c1359tlr
noncomputable def c1359trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc3ff30cfccf3f3fcfccf0f3fc3cfc033fff3800330c3cc03f3
noncomputable def c1359trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33fffcfff30fffc3ff03ffcc0fff03ffc03ffffccc03f003fc03ff
noncomputable def c1359tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65523) c1359trl c1359trr
noncomputable def c1359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65486) c1359tl c1359tr
noncomputable def c1359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1359t⟩
theorem c1359tll_closed : every (GhostNGram.checkLocal c1359M c1359S 2) c1359tll.values = true := by
  decide +kernel
theorem c1359tlr_closed : every (GhostNGram.checkLocal c1359M c1359S 2) c1359tlr.values = true := by
  decide +kernel
theorem c1359tl_closed : every (GhostNGram.checkLocal c1359M c1359S 2) c1359tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c1359tll c1359tlr (by decide +kernel) c1359tll_closed c1359tlr_closed
theorem c1359trl_closed : every (GhostNGram.checkLocal c1359M c1359S 2) c1359trl.values = true := by
  decide +kernel
theorem c1359trr_closed : every (GhostNGram.checkLocal c1359M c1359S 2) c1359trr.values = true := by
  decide +kernel
theorem c1359tr_closed : every (GhostNGram.checkLocal c1359M c1359S 2) c1359tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65523) c1359trl c1359trr (by decide +kernel) c1359trl_closed c1359trr_closed
theorem c1359t_closed : every (GhostNGram.checkLocal c1359M c1359S 2) c1359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65486) c1359tl c1359tr (by decide +kernel) c1359tl_closed c1359tr_closed
noncomputable def c1359 : VerifiedNonhalting4 := ⟨c1359M,
  GhostNGram.check_neverHalts c1359M c1359S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1359t_closed)⟩
noncomputable def c1360M : Machine 4 := unpackMachine4 3407361597
noncomputable def c1360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc100cb3c1c3043c13f070fc00070f000c00f003f00c1
noncomputable def c1360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00fcfccff3ffcfcce00cf0ce00380ce33383f3
noncomputable def c1360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1360tl c1360tr
noncomputable def c1360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1360t⟩
theorem c1360tl_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360tl.values = true := by
  decide +kernel
theorem c1360tr_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360tr.values = true := by
  decide +kernel
theorem c1360t_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1360tl c1360tr (by decide +kernel) c1360tl_closed c1360tr_closed
noncomputable def c1360 : VerifiedNonhalting4 := ⟨c1360M,
  GhostNGram.check_neverHalts c1360M c1360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1360t_closed)⟩
noncomputable def c1361M : Machine 4 := unpackMachine4 4687361597
noncomputable def c1361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff040320f073c13f070fc03070f000c00f003f30c1
noncomputable def c1361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00fcfccff3ffcfcce00cf0ce00380ce33383f3
noncomputable def c1361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1361tl c1361tr
noncomputable def c1361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1361t⟩
theorem c1361tl_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361tl.values = true := by
  decide +kernel
theorem c1361tr_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361tr.values = true := by
  decide +kernel
theorem c1361t_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1361tl c1361tr (by decide +kernel) c1361tl_closed c1361tr_closed
noncomputable def c1361 : VerifiedNonhalting4 := ⟨c1361M,
  GhostNGram.check_neverHalts c1361M c1361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1361t_closed)⟩
noncomputable def c1362M : Machine 4 := unpackMachine4 11087361597
noncomputable def c1362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f33380330fccc3200c00fc030400e
noncomputable def c1362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1362t⟩
theorem c1362t_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362t.values = true := by
  decide +kernel
noncomputable def c1362 : VerifiedNonhalting4 := ⟨c1362M,
  GhostNGram.check_neverHalts c1362M c1362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1362t_closed)⟩
noncomputable def c1363M : Machine 4 := unpackMachine4 22607361597
noncomputable def c1363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xe3307cc130c80c100c00fcc3f30c1
noncomputable def c1363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcff3ffcc3f3333bcce00cf3f3
noncomputable def c1363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c1363tl c1363tr
noncomputable def c1363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1363t⟩
theorem c1363tl_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363tl.values = true := by
  decide +kernel
theorem c1363tr_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363tr.values = true := by
  decide +kernel
theorem c1363t_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c1363tl c1363tr (by decide +kernel) c1363tl_closed c1363tr_closed
noncomputable def c1363 : VerifiedNonhalting4 := ⟨c1363M,
  GhostNGram.check_neverHalts c1363M c1363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1363t_closed)⟩
noncomputable def c1364M : Machine 4 := unpackMachine4 23887361597
noncomputable def c1364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0ff0ff00cccce3f383f33fc8c3233c83fc00c00fc030400e
noncomputable def c1364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1364t⟩
theorem c1364t_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364t.values = true := by
  decide +kernel
noncomputable def c1364 : VerifiedNonhalting4 := ⟨c1364M,
  GhostNGram.check_neverHalts c1364M c1364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1364t_closed)⟩
noncomputable def c1365M : Machine 4 := unpackMachine4 847569217
noncomputable def c1365tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cb3032303340ccd3333400c1033043330000c00330cccc000cd
noncomputable def c1365tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf3333ccc033003ccc0f30cc3b330e0c03b300e00c380033
noncomputable def c1365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c1365tl c1365tr
noncomputable def c1365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1365t⟩
theorem c1365tl_closed : every (GhostNGram.checkLocal c1365M c1365S 2) c1365tl.values = true := by
  decide +kernel
theorem c1365tr_closed : every (GhostNGram.checkLocal c1365M c1365S 2) c1365tr.values = true := by
  decide +kernel
theorem c1365t_closed : every (GhostNGram.checkLocal c1365M c1365S 2) c1365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c1365tl c1365tr (by decide +kernel) c1365tl_closed c1365tr_closed
noncomputable def c1365 : VerifiedNonhalting4 := ⟨c1365M,
  GhostNGram.check_neverHalts c1365M c1365S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1365t_closed)⟩
noncomputable def c1366M : Machine 4 := unpackMachine4 2127577217
noncomputable def c1366t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c0f200380ce0f040cd00c03010304c32
noncomputable def c1366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1366t⟩
theorem c1366t_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366t.values = true := by
  decide +kernel
noncomputable def c1366 : VerifiedNonhalting4 := ⟨c1366M,
  GhostNGram.check_neverHalts c1366M c1366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1366t_closed)⟩
noncomputable def c1367M : Machine 4 := unpackMachine4 14927577217
noncomputable def c1367t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f03c800e03383c1033430100c0c300304c32
noncomputable def c1367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1367t⟩
theorem c1367t_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367t.values = true := by
  decide +kernel
noncomputable def c1367 : VerifiedNonhalting4 := ⟨c1367M,
  GhostNGram.check_neverHalts c1367M c1367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1367t_closed)⟩
noncomputable def c1368M : Machine 4 := unpackMachine4 847585217
noncomputable def c1368tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccb33320c0cb303200cc8c0cd033340cc1000c000c100334cccd
noncomputable def c1368tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf3333ccc033003ccc0f30cc3b330e0c03b300e00c380033
noncomputable def c1368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c1368tl c1368tr
noncomputable def c1368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1368t⟩
theorem c1368tl_closed : every (GhostNGram.checkLocal c1368M c1368S 2) c1368tl.values = true := by
  decide +kernel
theorem c1368tr_closed : every (GhostNGram.checkLocal c1368M c1368S 2) c1368tr.values = true := by
  decide +kernel
theorem c1368t_closed : every (GhostNGram.checkLocal c1368M c1368S 2) c1368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c1368tl c1368tr (by decide +kernel) c1368tl_closed c1368tr_closed
noncomputable def c1368 : VerifiedNonhalting4 := ⟨c1368M,
  GhostNGram.check_neverHalts c1368M c1368S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1368t_closed)⟩
noncomputable def c1369M : Machine 4 := unpackMachine4 3407649217
noncomputable def c1369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0f0403d03f400100c00f00fc00c1
noncomputable def c1369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c3ce30c800e0338033
noncomputable def c1369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1369tl c1369tr
noncomputable def c1369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1369t⟩
theorem c1369tl_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tl.values = true := by
  decide +kernel
theorem c1369tr_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tr.values = true := by
  decide +kernel
theorem c1369t_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1369tl c1369tr (by decide +kernel) c1369tl_closed c1369tr_closed
noncomputable def c1369 : VerifiedNonhalting4 := ⟨c1369M,
  GhostNGram.check_neverHalts c1369M c1369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1369t_closed)⟩
noncomputable def c1370M : Machine 4 := unpackMachine4 4687649217
noncomputable def c1370t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf00cc0ce0f3800f30c80fd00c80c100c03f00f0400e
noncomputable def c1370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1370t⟩
theorem c1370t_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370t.values = true := by
  decide +kernel
noncomputable def c1370 : VerifiedNonhalting4 := ⟨c1370M,
  GhostNGram.check_neverHalts c1370M c1370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1370t_closed)⟩
noncomputable def c1371M : Machine 4 := unpackMachine4 5967649217
noncomputable def c1371t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c03303383ce003c0fd30c80c100c03f00f0400e
noncomputable def c1371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1371t⟩
theorem c1371t_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371t.values = true := by
  decide +kernel
noncomputable def c1371 : VerifiedNonhalting4 := ⟨c1371M,
  GhostNGram.check_neverHalts c1371M c1371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1371t_closed)⟩
noncomputable def c1372M : Machine 4 := unpackMachine4 8527649217
noncomputable def c1372tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc304cc1cfc0ff003073303cc0c3000c30300cc03f0
noncomputable def c1372tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3b00e3cc8cf23fc83fdcff40fdcf04fc1c3f4c32
noncomputable def c1372tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1372tll c1372tlr
noncomputable def c1372trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cc333cf38fce00cf0ce3338f0e0c3b30e03383ce
noncomputable def c1372trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfcc3c0cfc33c00fc03c3f303cf0f3cfcc30f
noncomputable def c1372tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c1372trl c1372trr
noncomputable def c1372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1372tl c1372tr
noncomputable def c1372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1372t⟩
theorem c1372tll_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372tll.values = true := by
  decide +kernel
theorem c1372tlr_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372tlr.values = true := by
  decide +kernel
theorem c1372tl_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1372tll c1372tlr (by decide +kernel) c1372tll_closed c1372tlr_closed
theorem c1372trl_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372trl.values = true := by
  decide +kernel
theorem c1372trr_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372trr.values = true := by
  decide +kernel
theorem c1372tr_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c1372trl c1372trr (by decide +kernel) c1372trl_closed c1372trr_closed
theorem c1372t_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1372tl c1372tr (by decide +kernel) c1372tl_closed c1372tr_closed
noncomputable def c1372 : VerifiedNonhalting4 := ⟨c1372M,
  GhostNGram.check_neverHalts c1372M c1372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1372t_closed)⟩
noncomputable def c1373M : Machine 4 := unpackMachine4 9807649217
noncomputable def c1373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc320f040fd00c830100c03f000040c1
noncomputable def c1373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c3ce0fc800e0338033
noncomputable def c1373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1373tl c1373tr
noncomputable def c1373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1373t⟩
theorem c1373tl_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373tl.values = true := by
  decide +kernel
theorem c1373tr_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373tr.values = true := by
  decide +kernel
theorem c1373t_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1373tl c1373tr (by decide +kernel) c1373tl_closed c1373tr_closed
noncomputable def c1373 : VerifiedNonhalting4 := ⟨c1373M,
  GhostNGram.check_neverHalts c1373M c1373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1373t_closed)⟩
noncomputable def c1374M : Machine 4 := unpackMachine4 11087649217
noncomputable def c1374tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fd0f073c13f040c1c3073f000c03f03fc0cc1
noncomputable def c1374tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc038c0e33c8ff20038332cccb032cff403230c8f32
noncomputable def c1374tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1374tll c1374tlr
noncomputable def c1374trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccf3333f38033c0cccce0f380cecc38f0ec33b3ce
noncomputable def c1374trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f30f033f0cf003f00fc3cc3f3cfcc30f
noncomputable def c1374tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c1374trl c1374trr
noncomputable def c1374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1374tl c1374tr
noncomputable def c1374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1374t⟩
theorem c1374tll_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374tll.values = true := by
  decide +kernel
theorem c1374tlr_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374tlr.values = true := by
  decide +kernel
theorem c1374tl_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1374tll c1374tlr (by decide +kernel) c1374tll_closed c1374tlr_closed
theorem c1374trl_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374trl.values = true := by
  decide +kernel
theorem c1374trr_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374trr.values = true := by
  decide +kernel
theorem c1374tr_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c1374trl c1374trr (by decide +kernel) c1374trl_closed c1374trr_closed
theorem c1374t_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1374tl c1374tr (by decide +kernel) c1374tl_closed c1374tr_closed
noncomputable def c1374 : VerifiedNonhalting4 := ⟨c1374M,
  GhostNGram.check_neverHalts c1374M c1374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1374t_closed)⟩
noncomputable def c1375M : Machine 4 := unpackMachine4 12367649217
noncomputable def c1375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c83fd30c83c100c03f003040fd
noncomputable def c1375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c03300380ce0f38333
noncomputable def c1375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1375tl c1375tr
noncomputable def c1375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1375t⟩
theorem c1375tl_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375tl.values = true := by
  decide +kernel
theorem c1375tr_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375tr.values = true := by
  decide +kernel
theorem c1375t_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1375tl c1375tr (by decide +kernel) c1375tl_closed c1375tr_closed
noncomputable def c1375 : VerifiedNonhalting4 := ⟨c1375M,
  GhostNGram.check_neverHalts c1375M c1375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1375t_closed)⟩
noncomputable def c1376M : Machine 4 := unpackMachine4 17487649217
noncomputable def c1376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xecff4c32c3f4fc103f43fd0f040c1c3073f000c03f03fc33c1
noncomputable def c1376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03fc03fc0ff0ff00cf3ce3f38cce033b0ce0f3b033
noncomputable def c1376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1376tl c1376tr
noncomputable def c1376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1376t⟩
theorem c1376tl_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376tl.values = true := by
  decide +kernel
theorem c1376tr_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376tr.values = true := by
  decide +kernel
theorem c1376t_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1376tl c1376tr (by decide +kernel) c1376tl_closed c1376tr_closed
noncomputable def c1376 : VerifiedNonhalting4 := ⟨c1376M,
  GhostNGram.check_neverHalts c1376M c1376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1376t_closed)⟩
noncomputable def c1377M : Machine 4 := unpackMachine4 21327649217
noncomputable def c1377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff00cc0ce0f3803f30c83c103f43f000c00f0030400e
noncomputable def c1377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1377t⟩
theorem c1377t_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377t.values = true := by
  decide +kernel
noncomputable def c1377 : VerifiedNonhalting4 := ⟨c1377M,
  GhostNGram.check_neverHalts c1377M c1377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1377t_closed)⟩
noncomputable def c1378M : Machine 4 := unpackMachine4 22607649217
noncomputable def c1378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc03303383ce00fc0fd30c80c100c03f00f0400e
noncomputable def c1378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1378t⟩
theorem c1378t_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378t.values = true := by
  decide +kernel
noncomputable def c1378 : VerifiedNonhalting4 := ⟨c1378M,
  GhostNGram.check_neverHalts c1378M c1378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1378t_closed)⟩
noncomputable def c1379M : Machine 4 := unpackMachine4 23887649217
noncomputable def c1379t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff00fc0ff0f3800e033803303c80fd30c80c100c03f00f043f2
noncomputable def c1379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1379t⟩
theorem c1379t_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379t.values = true := by
  decide +kernel
noncomputable def c1379 : VerifiedNonhalting4 := ⟨c1379M,
  GhostNGram.check_neverHalts c1379M c1379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1379t_closed)⟩
noncomputable def c1380M : Machine 4 := unpackMachine4 2127657217
noncomputable def c1380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00380ce00cc0fd00c00c10f04c32
noncomputable def c1380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1380t⟩
theorem c1380t_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380t.values = true := by
  decide +kernel
noncomputable def c1380 : VerifiedNonhalting4 := ⟨c1380M,
  GhostNGram.check_neverHalts c1380M c1380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1380t_closed)⟩
noncomputable def c1381M : Machine 4 := unpackMachine4 14927657217
noncomputable def c1381t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e03380330f040fd00c0c300304c32
noncomputable def c1381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1381t⟩
theorem c1381t_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381t.values = true := by
  decide +kernel
noncomputable def c1381 : VerifiedNonhalting4 := ⟨c1381M,
  GhostNGram.check_neverHalts c1381M c1381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1381t_closed)⟩
noncomputable def c1382M : Machine 4 := unpackMachine4 2127673217
noncomputable def c1382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f3fcfff30fcfcce00cf3f3003b0fd30cb0c100c00c103f4cce
noncomputable def c1382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1382t⟩
theorem c1382t_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382t.values = true := by
  decide +kernel
noncomputable def c1382 : VerifiedNonhalting4 := ⟨c1382M,
  GhostNGram.check_neverHalts c1382M c1382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1382t_closed)⟩
noncomputable def c1383M : Machine 4 := unpackMachine4 8527673217
noncomputable def c1383t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03ccce00cc3f303f4c3200c0c30030400e
noncomputable def c1383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1383t⟩
theorem c1383t_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383t.values = true := by
  decide +kernel
noncomputable def c1383 : VerifiedNonhalting4 := ⟨c1383M,
  GhostNGram.check_neverHalts c1383M c1383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1383t_closed)⟩
noncomputable def c1384M : Machine 4 := unpackMachine4 14927673217
noncomputable def c1384t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcff3ffcc3f3f338033cfcc00ec3f4c32c30403030c00c103f4cce
noncomputable def c1384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1384t⟩
theorem c1384t_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384t.values = true := by
  decide +kernel
noncomputable def c1384 : VerifiedNonhalting4 := ⟨c1384M,
  GhostNGram.check_neverHalts c1384M c1384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1384t_closed)⟩
noncomputable def c1385M : Machine 4 := unpackMachine4 21327673217
noncomputable def c1385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0ff0ff00cccce3f383f330c80fd0ff4ff000c0cf0030400e
noncomputable def c1385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1385t⟩
theorem c1385t_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385t.values = true := by
  decide +kernel
noncomputable def c1385 : VerifiedNonhalting4 := ⟨c1385M,
  GhostNGram.check_neverHalts c1385M c1385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1385t_closed)⟩
noncomputable def c1386M : Machine 4 := unpackMachine4 14927729217
noncomputable def c1386tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc033430320f3070cc13330400cdc0304c330003040330000c03030c0cc00cc1
noncomputable def c1386tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff003f003cc0033300cf00f3c0338c30e00338030e00038300ec0c38c0ce
noncomputable def c1386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1386tl c1386tr
noncomputable def c1386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c1386t⟩
theorem c1386tl_closed : every (GhostNGram.checkLocal c1386M c1386S 2) c1386tl.values = true := by
  decide +kernel
theorem c1386tr_closed : every (GhostNGram.checkLocal c1386M c1386S 2) c1386tr.values = true := by
  decide +kernel
theorem c1386t_closed : every (GhostNGram.checkLocal c1386M c1386S 2) c1386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1386tl c1386tr (by decide +kernel) c1386tl_closed c1386tr_closed
noncomputable def c1386 : VerifiedNonhalting4 := ⟨c1386M,
  GhostNGram.check_neverHalts c1386M c1386S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1386t_closed)⟩
noncomputable def c1387M : Machine 4 := unpackMachine4 14927817217
noncomputable def c1387t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e03380330f040fd00c0c300304c32
noncomputable def c1387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1387t⟩
theorem c1387t_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387t.values = true := by
  decide +kernel
noncomputable def c1387 : VerifiedNonhalting4 := ⟨c1387M,
  GhostNGram.check_neverHalts c1387M c1387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1387t_closed)⟩
noncomputable def c1388M : Machine 4 := unpackMachine4 14927833217
noncomputable def c1388tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcec3f4c32003b0c100c0c3003040fd
noncomputable def c1388tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3fcfff300fc3f3333bcce00cf3f3
noncomputable def c1388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c1388tl c1388tr
noncomputable def c1388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1388t⟩
theorem c1388tl_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388tl.values = true := by
  decide +kernel
theorem c1388tr_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388tr.values = true := by
  decide +kernel
theorem c1388t_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c1388tl c1388tr (by decide +kernel) c1388tl_closed c1388tr_closed
noncomputable def c1388 : VerifiedNonhalting4 := ⟨c1388M,
  GhostNGram.check_neverHalts c1388M c1388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1388t_closed)⟩
noncomputable def c1389M : Machine 4 := unpackMachine4 16207689217
noncomputable def c1389tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc323304c0dc0c80c100c303030070c1
noncomputable def c1389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffcf3803300ff0ce003b00e03383ce
noncomputable def c1389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1389tl c1389tr
noncomputable def c1389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1389t⟩
theorem c1389tl_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389tl.values = true := by
  decide +kernel
theorem c1389tr_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389tr.values = true := by
  decide +kernel
theorem c1389t_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1389tl c1389tr (by decide +kernel) c1389tl_closed c1389tr_closed
noncomputable def c1389 : VerifiedNonhalting4 := ⟨c1389M,
  GhostNGram.check_neverHalts c1389M c1389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1389t_closed)⟩
noncomputable def c1390M : Machine 4 := unpackMachine4 21327681217
noncomputable def c1390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00380ce00cc3c100c00f00304c32
noncomputable def c1390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1390t⟩
theorem c1390t_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390t.values = true := by
  decide +kernel
noncomputable def c1390 : VerifiedNonhalting4 := ⟨c1390M,
  GhostNGram.check_neverHalts c1390M c1390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1390t_closed)⟩
noncomputable def c1391M : Machine 4 := unpackMachine4 2127841537
noncomputable def c1391t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c00e033803303043c100c00f000f0c32
noncomputable def c1391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1391t⟩
theorem c1391t_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391t.values = true := by
  decide +kernel
noncomputable def c1391 : VerifiedNonhalting4 := ⟨c1391M,
  GhostNGram.check_neverHalts c1391M c1391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1391t_closed)⟩
noncomputable def c1392M : Machine 4 := unpackMachine4 3407969217
noncomputable def c1392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d00c83c1cf04fc100040c100c00f0c3c30c1
noncomputable def c1392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33c0f3c3cc00fc3380330038c0e033b033
noncomputable def c1392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1392tl c1392tr
noncomputable def c1392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1392t⟩
theorem c1392tl_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392tl.values = true := by
  decide +kernel
theorem c1392tr_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392tr.values = true := by
  decide +kernel
theorem c1392t_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1392tl c1392tr (by decide +kernel) c1392tl_closed c1392tr_closed
noncomputable def c1392 : VerifiedNonhalting4 := ⟨c1392M,
  GhostNGram.check_neverHalts c1392M c1392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1392t_closed)⟩
noncomputable def c1393M : Machine 4 := unpackMachine4 8527857217
noncomputable def c1393tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33043c10c040c1c3073303cc0c3000c30300cc0001
noncomputable def c1393tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc800e03c8cf20fc8c320ccb0cd0c340cd00c8f32
noncomputable def c1393tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1393tll c1393tlr
noncomputable def c1393trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccf3333f38033c0cc0ce333b30e303830e3c383ce
noncomputable def c1393trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f30f033f0cf003f00fc3cc3f3cfcc30f
noncomputable def c1393tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c1393trl c1393trr
noncomputable def c1393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c1393tl c1393tr
noncomputable def c1393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1393t⟩
theorem c1393tll_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393tll.values = true := by
  decide +kernel
theorem c1393tlr_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393tlr.values = true := by
  decide +kernel
theorem c1393tl_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1393tll c1393tlr (by decide +kernel) c1393tll_closed c1393tlr_closed
theorem c1393trl_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393trl.values = true := by
  decide +kernel
theorem c1393trr_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393trr.values = true := by
  decide +kernel
theorem c1393tr_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c1393trl c1393trr (by decide +kernel) c1393trl_closed c1393trr_closed
theorem c1393t_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c1393tl c1393tr (by decide +kernel) c1393tl_closed c1393tr_closed
noncomputable def c1393 : VerifiedNonhalting4 := ⟨c1393M,
  GhostNGram.check_neverHalts c1393M c1393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1393t_closed)⟩
noncomputable def c1394M : Machine 4 := unpackMachine4 8527865217
noncomputable def c1394tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd03070c1330733000c0c300cc0f30
noncomputable def c1394tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3b00e3038ff230c8f3233c800e
noncomputable def c1394tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1394tll c1394tlr
noncomputable def c1394trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc333cccc0333c38cce3f3b033
noncomputable def c1394trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3f30f0fcf3f3c03c0cf
noncomputable def c1394tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c1394trl c1394trr
noncomputable def c1394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c1394tl c1394tr
noncomputable def c1394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1394t⟩
theorem c1394tll_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394tll.values = true := by
  decide +kernel
theorem c1394tlr_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394tlr.values = true := by
  decide +kernel
theorem c1394tl_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1394tll c1394tlr (by decide +kernel) c1394tll_closed c1394tlr_closed
theorem c1394trl_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394trl.values = true := by
  decide +kernel
theorem c1394trr_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394trr.values = true := by
  decide +kernel
theorem c1394tr_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c1394trl c1394trr (by decide +kernel) c1394trl_closed c1394trr_closed
theorem c1394t_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c1394tl c1394tr (by decide +kernel) c1394tl_closed c1394tr_closed
noncomputable def c1394 : VerifiedNonhalting4 := ⟨c1394M,
  GhostNGram.check_neverHalts c1394M c1394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1394t_closed)⟩
noncomputable def c1395M : Machine 4 := unpackMachine4 8527873217
noncomputable def c1395tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc13cc00c1c30433000c303030c3330
noncomputable def c1395tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30e003b00e3038cf2c334c323cc8ff2
noncomputable def c1395tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1395tll c1395tlr
noncomputable def c1395trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f30ccf33303cc0333c38cce3f3b033
noncomputable def c1395trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3c30fcfcc00fc03f30f
noncomputable def c1395tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c1395trl c1395trr
noncomputable def c1395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c1395tl c1395tr
noncomputable def c1395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1395t⟩
theorem c1395tll_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395tll.values = true := by
  decide +kernel
theorem c1395tlr_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395tlr.values = true := by
  decide +kernel
theorem c1395tl_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1395tll c1395tlr (by decide +kernel) c1395tll_closed c1395tlr_closed
theorem c1395trl_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395trl.values = true := by
  decide +kernel
theorem c1395trr_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395trr.values = true := by
  decide +kernel
theorem c1395tr_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c1395trl c1395trr (by decide +kernel) c1395trl_closed c1395trr_closed
theorem c1395t_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c1395tl c1395tr (by decide +kernel) c1395tl_closed c1395tr_closed
noncomputable def c1395 : VerifiedNonhalting4 := ⟨c1395M,
  GhostNGram.check_neverHalts c1395M c1395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1395t_closed)⟩
noncomputable def c1396M : Machine 4 := unpackMachine4 8527889217
noncomputable def c1396tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd03070c1330733000c0c300cc0f30
noncomputable def c1396tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3b00e3038ff230c8f3233c800e
noncomputable def c1396tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1396tll c1396tlr
noncomputable def c1396trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc333cccc0333c38cce3f3b033
noncomputable def c1396trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3f30f0fcf3f3c03c0cf
noncomputable def c1396tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c1396trl c1396trr
noncomputable def c1396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c1396tl c1396tr
noncomputable def c1396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1396t⟩
theorem c1396tll_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396tll.values = true := by
  decide +kernel
theorem c1396tlr_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396tlr.values = true := by
  decide +kernel
theorem c1396tl_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1396tll c1396tlr (by decide +kernel) c1396tll_closed c1396tlr_closed
theorem c1396trl_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396trl.values = true := by
  decide +kernel
theorem c1396trr_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396trr.values = true := by
  decide +kernel
theorem c1396tr_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c1396trl c1396trr (by decide +kernel) c1396trl_closed c1396trr_closed
theorem c1396t_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c1396tl c1396tr (by decide +kernel) c1396tl_closed c1396tr_closed
noncomputable def c1396 : VerifiedNonhalting4 := ⟨c1396M,
  GhostNGram.check_neverHalts c1396M c1396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1396t_closed)⟩
noncomputable def c1397M : Machine 4 := unpackMachine4 8527897217
noncomputable def c1397tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30013cc3f30000433000c0c30f0c3330
noncomputable def c1397tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33040c1c304f01f004301cc07f01
noncomputable def c1397tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c1397tlll c1397tllr
noncomputable def c1397tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3730d3c37c0d003700d303430d
noncomputable def c1397tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc8c320cc8032c334ccdf337032
noncomputable def c1397tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1397tlrl c1397tlrr
noncomputable def c1397tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c1397tll c1397tlr
noncomputable def c1397trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e3fc800ec0383f203cb0f233cb3f2
noncomputable def c1397trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3bcce3f3bf0e0c3b30e3c38cce
noncomputable def c1397trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1397trll c1397trlr
noncomputable def c1397trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccf3f3cc0f3c0cc333cccf0f3
noncomputable def c1397trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3f30f3fcfff3c03c0cf
noncomputable def c1397trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c1397trrl c1397trrr
noncomputable def c1397tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1397trl c1397trr
noncomputable def c1397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1397tl c1397tr
noncomputable def c1397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1397t⟩
theorem c1397tlll_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tlll.values = true := by
  decide +kernel
theorem c1397tllr_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tllr.values = true := by
  decide +kernel
theorem c1397tll_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c1397tlll c1397tllr (by decide +kernel) c1397tlll_closed c1397tllr_closed
theorem c1397tlrl_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tlrl.values = true := by
  decide +kernel
theorem c1397tlrr_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tlrr.values = true := by
  decide +kernel
theorem c1397tlr_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1397tlrl c1397tlrr (by decide +kernel) c1397tlrl_closed c1397tlrr_closed
theorem c1397tl_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c1397tll c1397tlr (by decide +kernel) c1397tll_closed c1397tlr_closed
theorem c1397trll_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397trll.values = true := by
  decide +kernel
theorem c1397trlr_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397trlr.values = true := by
  decide +kernel
theorem c1397trl_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1397trll c1397trlr (by decide +kernel) c1397trll_closed c1397trlr_closed
theorem c1397trrl_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397trrl.values = true := by
  decide +kernel
theorem c1397trrr_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397trrr.values = true := by
  decide +kernel
theorem c1397trr_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c1397trrl c1397trrr (by decide +kernel) c1397trrl_closed c1397trrr_closed
theorem c1397tr_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1397trl c1397trr (by decide +kernel) c1397trl_closed c1397trr_closed
theorem c1397t_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1397tl c1397tr (by decide +kernel) c1397tl_closed c1397tr_closed
noncomputable def c1397 : VerifiedNonhalting4 := ⟨c1397M,
  GhostNGram.check_neverHalts c1397M c1397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1397t_closed)⟩
noncomputable def c1398M : Machine 4 := unpackMachine4 8527905217
noncomputable def c1398tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcccc8000e00cc83032cc0c833320333400c1033043330000c00330cccc0cccd
noncomputable def c1398tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333ccccf0033c0cf3333ccc0cf003cc0033300cc330ecc038030eccc38c0f3
noncomputable def c1398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1398tl c1398tr
noncomputable def c1398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1398t⟩
theorem c1398tl_closed : every (GhostNGram.checkLocal c1398M c1398S 2) c1398tl.values = true := by
  decide +kernel
theorem c1398tr_closed : every (GhostNGram.checkLocal c1398M c1398S 2) c1398tr.values = true := by
  decide +kernel
theorem c1398t_closed : every (GhostNGram.checkLocal c1398M c1398S 2) c1398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1398tl c1398tr (by decide +kernel) c1398tl_closed c1398tr_closed
noncomputable def c1398 : VerifiedNonhalting4 := ⟨c1398M,
  GhostNGram.check_neverHalts c1398M c1398S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1398t_closed)⟩
noncomputable def c1399M : Machine 4 := unpackMachine4 8527913217
noncomputable def c1399tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x20af80fcbd00000000c8060af9f8cbd082bfc632f408af9f8cbd022be03f2f408afb18cbd082bec632f4000200fcba8000000006000005e7c790000179f1f008aff18cbd0
noncomputable def c1399tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x25e7c53e22bec65e938002000050e22920000e0bf44800038282be00028781057197d7d01147e5f5f41053197d7d00007e5e0440453197d7d0115c65f5f41051f97d7d
noncomputable def c1399tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 83423745) c1399tll c1399tlr
noncomputable def c1399trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x15fa0007e270008cbeb2ad5fa000048304327e5e7a804500004830114001f89c04cf1979ea0433c65e7a804cb1979ea22be7e5e93800800fc55e0432c65e7a804c9f979ea
noncomputable def c1399trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4532f3ff30115cbcffcc00872f3e670020cbcf99c00272f3e670414001ffcd5fa1f8c65f57e803f197d5fa318c65f0009cbeb2ac00872facab57e9c63197c00232f3e67
noncomputable def c1399tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2200939691) c1399trl c1399trr
noncomputable def c1399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 596985346638) c1399tl c1399tr
noncomputable def c1399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xbcf803f0fcbf197632fcbcd9799f8ce318c6300038000), (unpackWindows 8 3 5 0x82be457d5fa0010041402280020000), c1399t⟩
theorem c1399tll_closed : every (GhostNGram.checkLocal c1399M c1399S 2) c1399tll.values = true := by
  decide +kernel
theorem c1399tlr_closed : every (GhostNGram.checkLocal c1399M c1399S 2) c1399tlr.values = true := by
  decide +kernel
theorem c1399tl_closed : every (GhostNGram.checkLocal c1399M c1399S 2) c1399tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 83423745) c1399tll c1399tlr (by decide +kernel) c1399tll_closed c1399tlr_closed
theorem c1399trl_closed : every (GhostNGram.checkLocal c1399M c1399S 2) c1399trl.values = true := by
  decide +kernel
theorem c1399trr_closed : every (GhostNGram.checkLocal c1399M c1399S 2) c1399trr.values = true := by
  decide +kernel
theorem c1399tr_closed : every (GhostNGram.checkLocal c1399M c1399S 2) c1399tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2200939691) c1399trl c1399trr (by decide +kernel) c1399trl_closed c1399trr_closed
theorem c1399t_closed : every (GhostNGram.checkLocal c1399M c1399S 2) c1399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 596985346638) c1399tl c1399tr (by decide +kernel) c1399tl_closed c1399tr_closed
noncomputable def c1399 : VerifiedNonhalting4 := ⟨c1399M,
  GhostNGram.check_neverHalts c1399M c1399S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1399t_closed)⟩
noncomputable def c1400M : Machine 4 := unpackMachine4 8527937217
noncomputable def c1400tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30f7cc1ff070c1fc040c13307f30ccc0f30f0c0030c0c0c300cc3c01
noncomputable def c1400tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xecfc8ff2c3cb3323cc8cf2c0c8cfdf3f40fd3cf7f3dc3f4c32
noncomputable def c1400tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1400tll c1400tlr
noncomputable def c1400trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccf0330ccffcecf38fce00ccccefc3b0cecc38c0ef03830e3c3bcce
noncomputable def c1400trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfc33c3cfcc3f00f0c3c0cfffcf3f33fcfcf3c3cccf30fcc00f
noncomputable def c1400tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c1400trl c1400trr
noncomputable def c1400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c1400tl c1400tr
noncomputable def c1400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1400t⟩
theorem c1400tll_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400tll.values = true := by
  decide +kernel
theorem c1400tlr_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400tlr.values = true := by
  decide +kernel
theorem c1400tl_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1400tll c1400tlr (by decide +kernel) c1400tll_closed c1400tlr_closed
theorem c1400trl_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400trl.values = true := by
  decide +kernel
theorem c1400trr_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400trr.values = true := by
  decide +kernel
theorem c1400tr_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c1400trl c1400trr (by decide +kernel) c1400trl_closed c1400trr_closed
theorem c1400t_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c1400tl c1400tr (by decide +kernel) c1400tl_closed c1400tr_closed
noncomputable def c1400 : VerifiedNonhalting4 := ⟨c1400M,
  GhostNGram.check_neverHalts c1400M c1400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1400t_closed)⟩
noncomputable def c1401M : Machine 4 := unpackMachine4 8527945217
noncomputable def c1401tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03070c1330733000c0c300cc0f30
noncomputable def c1401tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3b00e3038ff230c8f3233c800e
noncomputable def c1401tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1401tll c1401tlr
noncomputable def c1401trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc333cccc0333c38cce3f3b033
noncomputable def c1401trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3f30f0fcf3f3c03c0cf
noncomputable def c1401tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c1401trl c1401trr
noncomputable def c1401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c1401tl c1401tr
noncomputable def c1401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1401t⟩
theorem c1401tll_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tll.values = true := by
  decide +kernel
theorem c1401tlr_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tlr.values = true := by
  decide +kernel
theorem c1401tl_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1401tll c1401tlr (by decide +kernel) c1401tll_closed c1401tlr_closed
theorem c1401trl_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401trl.values = true := by
  decide +kernel
theorem c1401trr_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401trr.values = true := by
  decide +kernel
theorem c1401tr_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c1401trl c1401trr (by decide +kernel) c1401trl_closed c1401trr_closed
theorem c1401t_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c1401tl c1401tr (by decide +kernel) c1401tl_closed c1401tr_closed
noncomputable def c1401 : VerifiedNonhalting4 := ⟨c1401M,
  GhostNGram.check_neverHalts c1401M c1401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1401t_closed)⟩
noncomputable def c1402M : Machine 4 := unpackMachine4 8527969217
noncomputable def c1402tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc304cc1cfc0ff003073303cc0c3000c30300cc03f0
noncomputable def c1402tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3b00e3cc8cf23fc83fdcff40fdcf04fc1c3f4c32
noncomputable def c1402tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1402tll c1402tlr
noncomputable def c1402trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cc333cf38fce00cf0ce3338f0e0c3b30e03383ce
noncomputable def c1402trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfcc3c0cfc33c00fc03c3f303cf0f3cfcc30f
noncomputable def c1402tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c1402trl c1402trr
noncomputable def c1402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1402tl c1402tr
noncomputable def c1402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1402t⟩
theorem c1402tll_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402tll.values = true := by
  decide +kernel
theorem c1402tlr_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402tlr.values = true := by
  decide +kernel
theorem c1402tl_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1402tll c1402tlr (by decide +kernel) c1402tll_closed c1402tlr_closed
theorem c1402trl_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402trl.values = true := by
  decide +kernel
theorem c1402trr_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402trr.values = true := by
  decide +kernel
theorem c1402tr_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c1402trl c1402trr (by decide +kernel) c1402trl_closed c1402trr_closed
theorem c1402t_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1402tl c1402tr (by decide +kernel) c1402tl_closed c1402tr_closed
noncomputable def c1402 : VerifiedNonhalting4 := ⟨c1402M,
  GhostNGram.check_neverHalts c1402M c1402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1402t_closed)⟩
noncomputable def c1403M : Machine 4 := unpackMachine4 8527977217
noncomputable def c1403tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf040c1c304cc10cc333000c303030c0f30
noncomputable def c1403tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ecc3800ec038c0e3cc8cf203f70fd30c8ff2
noncomputable def c1403tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1403tll c1403tlr
noncomputable def c1403trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333303cc033c0cc3330f3b3ce033b0ce3338fce
noncomputable def c1403trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cfc03c30f0fcf3f3003f30f
noncomputable def c1403tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c1403trl c1403trr
noncomputable def c1403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1403tl c1403tr
noncomputable def c1403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1403t⟩
theorem c1403tll_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403tll.values = true := by
  decide +kernel
theorem c1403tlr_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403tlr.values = true := by
  decide +kernel
theorem c1403tl_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1403tll c1403tlr (by decide +kernel) c1403tll_closed c1403tlr_closed
theorem c1403trl_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403trl.values = true := by
  decide +kernel
theorem c1403trr_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403trr.values = true := by
  decide +kernel
theorem c1403tr_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c1403trl c1403trr (by decide +kernel) c1403trl_closed c1403trr_closed
theorem c1403t_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1403tl c1403tr (by decide +kernel) c1403tl_closed c1403tr_closed
noncomputable def c1403 : VerifiedNonhalting4 := ⟨c1403M,
  GhostNGram.check_neverHalts c1403M c1403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1403t_closed)⟩
noncomputable def c1404M : Machine 4 := unpackMachine4 8527985217
noncomputable def c1404tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc03330cccc00f300f0c33c30000c03030cc0c00330
noncomputable def c1404tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c32333f43032cc0c8c0fd003040cc1003f40cfd
noncomputable def c1404tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212784) c1404tlll c1404tllr
noncomputable def c1404tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc83cf2cf3c803f2cfcc830f20cccb33320fccb30f2
noncomputable def c1404tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30e030383c0ecf038300e0ffcb3ff20003b300e
noncomputable def c1404tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c1404tlrl c1404tlrr
noncomputable def c1404tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c1404tll c1404tlr
noncomputable def c1404trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf383ccecf33833cecfc3830ceccc380f0e0fc3b30ce
noncomputable def c1404trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3300cccc33303ccc0c33cff380033300cccc33
noncomputable def c1404trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16334) c1404trll c1404trlr
noncomputable def c1404trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc0f03fcccff33003c03f3303cc0cf3333ccc3f3
noncomputable def c1404trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcf00f3cc3cf03f3c0ccf33c3c00cf3033ccccf
noncomputable def c1404trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49935) c1404trrl c1404trrr
noncomputable def c1404tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c1404trl c1404trr
noncomputable def c1404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c1404tl c1404tr
noncomputable def c1404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1404t⟩
theorem c1404tlll_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404tlll.values = true := by
  decide +kernel
theorem c1404tllr_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404tllr.values = true := by
  decide +kernel
theorem c1404tll_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212784) c1404tlll c1404tllr (by decide +kernel) c1404tlll_closed c1404tllr_closed
theorem c1404tlrl_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404tlrl.values = true := by
  decide +kernel
theorem c1404tlrr_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404tlrr.values = true := by
  decide +kernel
theorem c1404tlr_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c1404tlrl c1404tlrr (by decide +kernel) c1404tlrl_closed c1404tlrr_closed
theorem c1404tl_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c1404tll c1404tlr (by decide +kernel) c1404tll_closed c1404tlr_closed
theorem c1404trll_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404trll.values = true := by
  decide +kernel
theorem c1404trlr_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404trlr.values = true := by
  decide +kernel
theorem c1404trl_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16334) c1404trll c1404trlr (by decide +kernel) c1404trll_closed c1404trlr_closed
theorem c1404trrl_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404trrl.values = true := by
  decide +kernel
theorem c1404trrr_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404trrr.values = true := by
  decide +kernel
theorem c1404trr_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49935) c1404trrl c1404trrr (by decide +kernel) c1404trrl_closed c1404trrr_closed
theorem c1404tr_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c1404trl c1404trr (by decide +kernel) c1404trl_closed c1404trr_closed
theorem c1404t_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c1404tl c1404tr (by decide +kernel) c1404tl_closed c1404tr_closed
noncomputable def c1404 : VerifiedNonhalting4 := ⟨c1404M,
  GhostNGram.check_neverHalts c1404M c1404S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1404t_closed)⟩
noncomputable def c1405M : Machine 4 := unpackMachine4 8527993217
noncomputable def c1405tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3333003cc0fc3000cc033303c0c03c30000c03030cc0c33c30
noncomputable def c1405tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3032cc0cb30fd033f4ccfd003f4c0fdcfcc000c10330430fd
noncomputable def c1405tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16176) c1405tlll c1405tllr
noncomputable def c1405tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f2ccfcb30f20f3cb3cf20fccb3f32cf0c83332cccc830f2
noncomputable def c1405tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc3b3c0e00c38330ecc0380c0ecffc8000e0c0383c0e
noncomputable def c1405tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c1405tlrl c1405tlrr
noncomputable def c1405tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c1405tll c1405tlr
noncomputable def c1405trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333ce0ff3b3cce3f33833cecc338f0ce0fc3b3f0e0c3383cce
noncomputable def c1405trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f3033cc0f3333ccc00f3330cc0333000ccc033030ccc333
noncomputable def c1405trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212942) c1405trll c1405trlr
noncomputable def c1405trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cc0f30c3cc00ff003ccc0fccfcc0ff300fccc3f30cfcccff3
noncomputable def c1405trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f3c03cf30f3c0fcf3033c0ccf33c3fcf0f0033ccccf
noncomputable def c1405trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246543) c1405trrl c1405trrr
noncomputable def c1405tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52467) c1405trl c1405trr
noncomputable def c1405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3854) c1405tl c1405tr
noncomputable def c1405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 5 3 2 0xfcc3300), c1405t⟩
theorem c1405tlll_closed : every (GhostNGram.checkLocal c1405M c1405S 2) c1405tlll.values = true := by
  decide +kernel
theorem c1405tllr_closed : every (GhostNGram.checkLocal c1405M c1405S 2) c1405tllr.values = true := by
  decide +kernel
theorem c1405tll_closed : every (GhostNGram.checkLocal c1405M c1405S 2) c1405tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16176) c1405tlll c1405tllr (by decide +kernel) c1405tlll_closed c1405tllr_closed
theorem c1405tlrl_closed : every (GhostNGram.checkLocal c1405M c1405S 2) c1405tlrl.values = true := by
  decide +kernel
theorem c1405tlrr_closed : every (GhostNGram.checkLocal c1405M c1405S 2) c1405tlrr.values = true := by
  decide +kernel
theorem c1405tlr_closed : every (GhostNGram.checkLocal c1405M c1405S 2) c1405tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c1405tlrl c1405tlrr (by decide +kernel) c1405tlrl_closed c1405tlrr_closed
theorem c1405tl_closed : every (GhostNGram.checkLocal c1405M c1405S 2) c1405tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c1405tll c1405tlr (by decide +kernel) c1405tll_closed c1405tlr_closed
theorem c1405trll_closed : every (GhostNGram.checkLocal c1405M c1405S 2) c1405trll.values = true := by
  decide +kernel
theorem c1405trlr_closed : every (GhostNGram.checkLocal c1405M c1405S 2) c1405trlr.values = true := by
  decide +kernel
theorem c1405trl_closed : every (GhostNGram.checkLocal c1405M c1405S 2) c1405trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212942) c1405trll c1405trlr (by decide +kernel) c1405trll_closed c1405trlr_closed
theorem c1405trrl_closed : every (GhostNGram.checkLocal c1405M c1405S 2) c1405trrl.values = true := by
  decide +kernel
theorem c1405trrr_closed : every (GhostNGram.checkLocal c1405M c1405S 2) c1405trrr.values = true := by
  decide +kernel
theorem c1405trr_closed : every (GhostNGram.checkLocal c1405M c1405S 2) c1405trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246543) c1405trrl c1405trrr (by decide +kernel) c1405trrl_closed c1405trrr_closed
theorem c1405tr_closed : every (GhostNGram.checkLocal c1405M c1405S 2) c1405tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52467) c1405trl c1405trr (by decide +kernel) c1405trl_closed c1405trr_closed
theorem c1405t_closed : every (GhostNGram.checkLocal c1405M c1405S 2) c1405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3854) c1405tl c1405tr (by decide +kernel) c1405tl_closed c1405tr_closed
noncomputable def c1405 : VerifiedNonhalting4 := ⟨c1405M,
  GhostNGram.check_neverHalts c1405M c1405S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1405t_closed)⟩
noncomputable def c1406M : Machine 4 := unpackMachine4 9807841217
noncomputable def c1406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c800e30cb0c1c0c80f2fc073013c07c0100c0c010c040c1
noncomputable def c1406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33fff3cfccff3c03ccf3f3cc033333bccec0cc3f3
noncomputable def c1406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1406tl c1406tr
noncomputable def c1406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1406t⟩
theorem c1406tl_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406tl.values = true := by
  decide +kernel
theorem c1406tr_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406tr.values = true := by
  decide +kernel
theorem c1406t_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1406tl c1406tr (by decide +kernel) c1406tl_closed c1406tr_closed
noncomputable def c1406 : VerifiedNonhalting4 := ⟨c1406M,
  GhostNGram.check_neverHalts c1406M c1406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1406t_closed)⟩
noncomputable def c1407M : Machine 4 := unpackMachine4 14927841537
noncomputable def c1407t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33003fc30320003803ce003f000c1000c003f00c0f00fc1
noncomputable def c1407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c1407t⟩
theorem c1407t_closed : every (GhostNGram.checkLocal c1407M c1407S 2) c1407t.values = true := by
  decide +kernel
noncomputable def c1407 : VerifiedNonhalting4 := ⟨c1407M,
  GhostNGram.check_neverHalts c1407M c1407S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1407t_closed)⟩
noncomputable def c1408M : Machine 4 := unpackMachine4 21327841217
noncomputable def c1408t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc03303383ce00fc3c130c83f000c00f0030400e
noncomputable def c1408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1408t⟩
theorem c1408t_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408t.values = true := by
  decide +kernel
noncomputable def c1408 : VerifiedNonhalting4 := ⟨c1408M,
  GhostNGram.check_neverHalts c1408M c1408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1408t_closed)⟩
noncomputable def c1409M : Machine 4 := unpackMachine4 22607841217
noncomputable def c1409t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff033803300fcc3200c00c10f0400e
noncomputable def c1409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1409t⟩
theorem c1409t_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409t.values = true := by
  decide +kernel
noncomputable def c1409 : VerifiedNonhalting4 := ⟨c1409M,
  GhostNGram.check_neverHalts c1409M c1409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1409t_closed)⟩
noncomputable def c1410M : Machine 4 := unpackMachine4 2316801217
noncomputable def c1410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0ce00cc3c100c00f0030400e
noncomputable def c1410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1410t⟩
theorem c1410t_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410t.values = true := by
  decide +kernel
noncomputable def c1410 : VerifiedNonhalting4 := ⟨c1410M,
  GhostNGram.check_neverHalts c1410M c1410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1410t_closed)⟩
noncomputable def c1411M : Machine 4 := unpackMachine4 3596961217
noncomputable def c1411t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e033803303043c100c00f00004002
noncomputable def c1411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1411t⟩
theorem c1411t_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411t.values = true := by
  decide +kernel
noncomputable def c1411 : VerifiedNonhalting4 := ⟨c1411M,
  GhostNGram.check_neverHalts c1411M c1411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1411t_closed)⟩
noncomputable def c1412M : Machine 4 := unpackMachine4 3597121217
noncomputable def c1412t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e033803303043c100c00f00004002
noncomputable def c1412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1412t⟩
theorem c1412t_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412t.values = true := by
  decide +kernel
noncomputable def c1412 : VerifiedNonhalting4 := ⟨c1412M,
  GhostNGram.check_neverHalts c1412M c1412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1412t_closed)⟩
noncomputable def c1413M : Machine 4 := unpackMachine4 3597281217
noncomputable def c1413t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e033803303043c100c00f00004002
noncomputable def c1413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1413t⟩
theorem c1413t_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413t.values = true := by
  decide +kernel
noncomputable def c1413 : VerifiedNonhalting4 := ⟨c1413M,
  GhostNGram.check_neverHalts c1413M c1413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1413t_closed)⟩
noncomputable def c1414M : Machine 4 := unpackMachine4 3597441217
noncomputable def c1414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e033803303043c100c00f00004002
noncomputable def c1414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1414t⟩
theorem c1414t_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414t.values = true := by
  decide +kernel
noncomputable def c1414 : VerifiedNonhalting4 := ⟨c1414M,
  GhostNGram.check_neverHalts c1414M c1414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1414t_closed)⟩
noncomputable def c1415M : Machine 4 := unpackMachine4 3597761217
noncomputable def c1415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e033803303043c100c00f00004002
noncomputable def c1415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1415t⟩
theorem c1415t_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415t.values = true := by
  decide +kernel
noncomputable def c1415 : VerifiedNonhalting4 := ⟨c1415M,
  GhostNGram.check_neverHalts c1415M c1415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1415t_closed)⟩
noncomputable def c1416M : Machine 4 := unpackMachine4 3597921217
noncomputable def c1416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e033803303043c100c00f00004002
noncomputable def c1416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1416t⟩
theorem c1416t_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416t.values = true := by
  decide +kernel
noncomputable def c1416 : VerifiedNonhalting4 := ⟨c1416M,
  GhostNGram.check_neverHalts c1416M c1416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1416t_closed)⟩
noncomputable def c1417M : Machine 4 := unpackMachine4 3598081217
noncomputable def c1417t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e033803303043c100c00f00004002
noncomputable def c1417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1417t⟩
theorem c1417t_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417t.values = true := by
  decide +kernel
noncomputable def c1417 : VerifiedNonhalting4 := ⟨c1417M,
  GhostNGram.check_neverHalts c1417M c1417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1417t_closed)⟩
noncomputable def c1418M : Machine 4 := unpackMachine4 3598241217
noncomputable def c1418t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e033803303043c100c00f00004002
noncomputable def c1418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1418t⟩
theorem c1418t_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418t.values = true := by
  decide +kernel
noncomputable def c1418 : VerifiedNonhalting4 := ⟨c1418M,
  GhostNGram.check_neverHalts c1418M c1418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1418t_closed)⟩
noncomputable def c1419M : Machine 4 := unpackMachine4 3598577217
noncomputable def c1419t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003c00e033403203380c10f040f000c0c30000400d
noncomputable def c1419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1419t⟩
theorem c1419t_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419t.values = true := by
  decide +kernel
noncomputable def c1419 : VerifiedNonhalting4 := ⟨c1419M,
  GhostNGram.check_neverHalts c1419M c1419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1419t_closed)⟩
noncomputable def c1420M : Machine 4 := unpackMachine4 3598585217
noncomputable def c1420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f00c800e03380c10f040f000c0c3000040cd
noncomputable def c1420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1420t⟩
theorem c1420t_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420t.values = true := by
  decide +kernel
noncomputable def c1420 : VerifiedNonhalting4 := ⟨c1420M,
  GhostNGram.check_neverHalts c1420M c1420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1420t_closed)⟩
noncomputable def c1421M : Machine 4 := unpackMachine4 3598593217
noncomputable def c1421t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f00c800e03380c10f040f000c0c3000040cd
noncomputable def c1421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1421t⟩
theorem c1421t_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421t.values = true := by
  decide +kernel
noncomputable def c1421 : VerifiedNonhalting4 := ⟨c1421M,
  GhostNGram.check_neverHalts c1421M c1421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1421t_closed)⟩
noncomputable def c1422M : Machine 4 := unpackMachine4 3598609217
noncomputable def c1422tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0400c10330403c1003c003f0000c0303000cc00001
noncomputable def c1422tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c0033003cc000f00c3800ce0033400320003803ce
noncomputable def c1422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c1422tl c1422tr
noncomputable def c1422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 1 3 2 0x0), c1422t⟩
theorem c1422tl_closed : every (GhostNGram.checkLocal c1422M c1422S 2) c1422tl.values = true := by
  decide +kernel
theorem c1422tr_closed : every (GhostNGram.checkLocal c1422M c1422S 2) c1422tr.values = true := by
  decide +kernel
theorem c1422t_closed : every (GhostNGram.checkLocal c1422M c1422S 2) c1422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c1422tl c1422tr (by decide +kernel) c1422tl_closed c1422tr_closed
noncomputable def c1422 : VerifiedNonhalting4 := ⟨c1422M,
  GhostNGram.check_neverHalts c1422M c1422S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1422t_closed)⟩
noncomputable def c1423M : Machine 4 := unpackMachine4 3598625217
noncomputable def c1423tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340c10f0400d33c0ff000c0c3003c0001
noncomputable def c1423tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf00cc00f033c0ce00c833200383ce
noncomputable def c1423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1423tl c1423tr
noncomputable def c1423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1423t⟩
theorem c1423tl_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423tl.values = true := by
  decide +kernel
theorem c1423tr_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423tr.values = true := by
  decide +kernel
theorem c1423t_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1423tl c1423tr (by decide +kernel) c1423tl_closed c1423tr_closed
noncomputable def c1423 : VerifiedNonhalting4 := ⟨c1423M,
  GhostNGram.check_neverHalts c1423M c1423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1423t_closed)⟩
noncomputable def c1424M : Machine 4 := unpackMachine4 3598633217
noncomputable def c1424tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x18ac0000201c314393f7819650e4fde0b594393f7815880009aa800000000603043800018000080026aa00c50e4fde0
noncomputable def c1424tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x18ac0135641c32d27eeca596b49fbb29b5ad27eeca558649fbb29000004d5845582000391d001927eeca40cb49fbb29
noncomputable def c1424tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c1424tll c1424tlr
noncomputable def c1424trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x196b0e4f56e561800255580cb0e4f56ec32c393d5b9588000050eb2b0000e1255820000382000800014380060009556
noncomputable def c1424trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb59401cb0ff0c50000c27659401cb0fecac00727930114000120f105000048362b001c9e4c0c50000c27
noncomputable def c1424tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3121114051950) c1424trl c1424trr
noncomputable def c1424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3069829142081) c1424tl c1424tr
noncomputable def c1424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x721c9e00240018000), (unpackWindows 16 3 5 0xb2b0c562d6b32d6c32c06595882b0c00196b29965618a0314ac100020000), c1424t⟩
theorem c1424tll_closed : every (GhostNGram.checkLocal c1424M c1424S 2) c1424tll.values = true := by
  decide +kernel
theorem c1424tlr_closed : every (GhostNGram.checkLocal c1424M c1424S 2) c1424tlr.values = true := by
  decide +kernel
theorem c1424tl_closed : every (GhostNGram.checkLocal c1424M c1424S 2) c1424tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c1424tll c1424tlr (by decide +kernel) c1424tll_closed c1424tlr_closed
theorem c1424trl_closed : every (GhostNGram.checkLocal c1424M c1424S 2) c1424trl.values = true := by
  decide +kernel
theorem c1424trr_closed : every (GhostNGram.checkLocal c1424M c1424S 2) c1424trr.values = true := by
  decide +kernel
theorem c1424tr_closed : every (GhostNGram.checkLocal c1424M c1424S 2) c1424tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3121114051950) c1424trl c1424trr (by decide +kernel) c1424trl_closed c1424trr_closed
theorem c1424t_closed : every (GhostNGram.checkLocal c1424M c1424S 2) c1424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3069829142081) c1424tl c1424tr (by decide +kernel) c1424tl_closed c1424tr_closed
noncomputable def c1424 : VerifiedNonhalting4 := ⟨c1424M,
  GhostNGram.check_neverHalts c1424M c1424S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1424t_closed)⟩
noncomputable def c1425M : Machine 4 := unpackMachine4 3598657217
noncomputable def c1425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c13f040c1c3043c1c3c000100c0c3003c3c01
noncomputable def c1425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0cec33803300cb03230f40fdc3f400e
noncomputable def c1425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1425tl c1425tr
noncomputable def c1425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1425t⟩
theorem c1425tl_closed : every (GhostNGram.checkLocal c1425M c1425S 1) c1425tl.values = true := by
  decide +kernel
theorem c1425tr_closed : every (GhostNGram.checkLocal c1425M c1425S 1) c1425tr.values = true := by
  decide +kernel
theorem c1425t_closed : every (GhostNGram.checkLocal c1425M c1425S 1) c1425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1425tl c1425tr (by decide +kernel) c1425tl_closed c1425tr_closed
noncomputable def c1425 : VerifiedNonhalting4 := ⟨c1425M,
  GhostNGram.check_neverHalts c1425M c1425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1425t_closed)⟩
noncomputable def c1426M : Machine 4 := unpackMachine4 3598665217
noncomputable def c1426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f040fdc3043c1cf04cf000040f000c0c30c3c00c1
noncomputable def c1426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00f3338033c0ccc0e03380320ff73fd003b0ce
noncomputable def c1426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1426tl c1426tr
noncomputable def c1426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1426t⟩
theorem c1426tl_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426tl.values = true := by
  decide +kernel
theorem c1426tr_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426tr.values = true := by
  decide +kernel
theorem c1426t_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1426tl c1426tr (by decide +kernel) c1426tl_closed c1426tr_closed
noncomputable def c1426 : VerifiedNonhalting4 := ⟨c1426M,
  GhostNGram.check_neverHalts c1426M c1426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1426t_closed)⟩
noncomputable def c1427M : Machine 4 := unpackMachine4 3598673217
noncomputable def c1427tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf040c1c3043c1c3c000100c0c3003c3001
noncomputable def c1427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fc338033003c00e03f70fd00c80ce
noncomputable def c1427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1427tl c1427tr
noncomputable def c1427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1427t⟩
theorem c1427tl_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427tl.values = true := by
  decide +kernel
theorem c1427tr_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427tr.values = true := by
  decide +kernel
theorem c1427t_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1427tl c1427tr (by decide +kernel) c1427tl_closed c1427tr_closed
noncomputable def c1427 : VerifiedNonhalting4 := ⟨c1427M,
  GhostNGram.check_neverHalts c1427M c1427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1427t_closed)⟩
noncomputable def c1428M : Machine 4 := unpackMachine4 3598689217
noncomputable def c1428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03043c100f43f000c0c3003c0001
noncomputable def c1428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c3ce00c800e0338033
noncomputable def c1428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1428tl c1428tr
noncomputable def c1428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1428t⟩
theorem c1428tl_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428tl.values = true := by
  decide +kernel
theorem c1428tr_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428tr.values = true := by
  decide +kernel
theorem c1428t_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1428tl c1428tr (by decide +kernel) c1428tl_closed c1428tr_closed
noncomputable def c1428 : VerifiedNonhalting4 := ⟨c1428M,
  GhostNGram.check_neverHalts c1428M c1428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1428t_closed)⟩
noncomputable def c1429M : Machine 4 := unpackMachine4 3598697217
noncomputable def c1429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f00c800e03380c10f040f000c0c3000040fd
noncomputable def c1429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1429t⟩
theorem c1429t_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429t.values = true := by
  decide +kernel
noncomputable def c1429 : VerifiedNonhalting4 := ⟨c1429M,
  GhostNGram.check_neverHalts c1429M c1429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1429t_closed)⟩
noncomputable def c1430M : Machine 4 := unpackMachine4 3598713217
noncomputable def c1430tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff43c100f40fd0fc000100c0c3003c00c1
noncomputable def c1430tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0fcc00f033c03300380ce0f380f3
noncomputable def c1430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1430tl c1430tr
noncomputable def c1430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1430t⟩
theorem c1430tl_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430tl.values = true := by
  decide +kernel
theorem c1430tr_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430tr.values = true := by
  decide +kernel
theorem c1430t_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1430tl c1430tr (by decide +kernel) c1430tl_closed c1430tr_closed
noncomputable def c1430 : VerifiedNonhalting4 := ⟨c1430M,
  GhostNGram.check_neverHalts c1430M c1430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1430t_closed)⟩
noncomputable def c1431M : Machine 4 := unpackMachine4 3598721217
noncomputable def c1431tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040c1c30400100c00f0c3c0c01
noncomputable def c1431tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0ce00cc00e3f04032c0c80ce
noncomputable def c1431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1431tl c1431tr
noncomputable def c1431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1431t⟩
theorem c1431tl_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431tl.values = true := by
  decide +kernel
theorem c1431tr_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431tr.values = true := by
  decide +kernel
theorem c1431t_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1431tl c1431tr (by decide +kernel) c1431tl_closed c1431tr_closed
noncomputable def c1431 : VerifiedNonhalting4 := ⟨c1431M,
  GhostNGram.check_neverHalts c1431M c1431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1431t_closed)⟩
noncomputable def c1432M : Machine 4 := unpackMachine4 3598881217
noncomputable def c1432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00ff0c800e03383c100c800100c00f00304c32
noncomputable def c1432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1432t⟩
theorem c1432t_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432t.values = true := by
  decide +kernel
noncomputable def c1432 : VerifiedNonhalting4 := ⟨c1432M,
  GhostNGram.check_neverHalts c1432M c1432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1432t_closed)⟩
noncomputable def c1433M : Machine 4 := unpackMachine4 3599041237
noncomputable def c1433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33003c0ce00c800e00cc001030400c00c00f003303c1
noncomputable def c1433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1433t⟩
theorem c1433t_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433t.values = true := by
  decide +kernel
noncomputable def c1433 : VerifiedNonhalting4 := ⟨c1433M,
  GhostNGram.check_neverHalts c1433M c1433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1433t_closed)⟩
noncomputable def c1434M : Machine 4 := unpackMachine4 3599041277
noncomputable def c1434t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc00f00380ce00cc0c10f040cc00c00f00004032
noncomputable def c1434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1434t⟩
theorem c1434t_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434t.values = true := by
  decide +kernel
noncomputable def c1434 : VerifiedNonhalting4 := ⟨c1434M,
  GhostNGram.check_neverHalts c1434M c1434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1434t_closed)⟩
noncomputable def c1435M : Machine 4 := unpackMachine4 3599041297
noncomputable def c1435t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc00f00380ce00cc0c10f040cc00c00f00004032
noncomputable def c1435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1435t⟩
theorem c1435t_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435t.values = true := by
  decide +kernel
noncomputable def c1435 : VerifiedNonhalting4 := ⟨c1435M,
  GhostNGram.check_neverHalts c1435M c1435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1435t_closed)⟩
noncomputable def c1436M : Machine 4 := unpackMachine4 3599041357
noncomputable def c1436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3070c10c073013c070cc00070f000c00f00333001
noncomputable def c1436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0fc33803330cf0f20038032cf04fc103c80ce
noncomputable def c1436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1436tl c1436tr
noncomputable def c1436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1436t⟩
theorem c1436tl_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436tl.values = true := by
  decide +kernel
theorem c1436tr_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436tr.values = true := by
  decide +kernel
theorem c1436t_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1436tl c1436tr (by decide +kernel) c1436tl_closed c1436tr_closed
noncomputable def c1436 : VerifiedNonhalting4 := ⟨c1436M,
  GhostNGram.check_neverHalts c1436M c1436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1436t_closed)⟩
noncomputable def c1437M : Machine 4 := unpackMachine4 3599041377
noncomputable def c1437tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x320000400c100f0403cc000c000f0003300fcc
noncomputable def c1437tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0c3cc33f30ffcc003303cc8000e003383033
noncomputable def c1437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1437tl c1437tr
noncomputable def c1437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c1437t⟩
theorem c1437tl_closed : every (GhostNGram.checkLocal c1437M c1437S 2) c1437tl.values = true := by
  decide +kernel
theorem c1437tr_closed : every (GhostNGram.checkLocal c1437M c1437S 2) c1437tr.values = true := by
  decide +kernel
theorem c1437t_closed : every (GhostNGram.checkLocal c1437M c1437S 2) c1437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1437tl c1437tr (by decide +kernel) c1437tl_closed c1437tr_closed
noncomputable def c1437 : VerifiedNonhalting4 := ⟨c1437M,
  GhostNGram.check_neverHalts c1437M c1437S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1437t_closed)⟩
noncomputable def c1438M : Machine 4 := unpackMachine4 3599041397
noncomputable def c1438tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1cad0000201d3949947ba1d652651ee8b5949947ba15a60009ae0000000006015a2000991c00080026aa00e52651ee8
noncomputable def c1438tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2cad013573175ad28f6ca6d6b4a3db2972b404d5cc40eb4a3db29000004d5c440074a3db29569d28f6ca74eb4a3db29
noncomputable def c1438tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c1438tll c1438tlr
noncomputable def c1438trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2d6b265157603ac99455db4eb265157675ac99455d8007000955656880000e08002000050e569800030995a70009556
noncomputable def c1438trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb59404cb51f4e50000d27759404cb51ecad01328930114000120f4cc000048372b404ca24c0e50000d27
noncomputable def c1438tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3591532184707) c1438trl c1438trr
noncomputable def c1438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3070096348745) c1438tl c1438tr
noncomputable def c1438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26499440048000), (unpackWindows 16 3 5 0xb2b4e56ad6b3ad6d3ac07595a7000e56996b29d6569ca0394ad100020000), c1438t⟩
theorem c1438tll_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438tll.values = true := by
  decide +kernel
theorem c1438tlr_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438tlr.values = true := by
  decide +kernel
theorem c1438tl_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c1438tll c1438tlr (by decide +kernel) c1438tll_closed c1438tlr_closed
theorem c1438trl_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438trl.values = true := by
  decide +kernel
theorem c1438trr_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438trr.values = true := by
  decide +kernel
theorem c1438tr_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3591532184707) c1438trl c1438trr (by decide +kernel) c1438trl_closed c1438trr_closed
theorem c1438t_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3070096348745) c1438tl c1438tr (by decide +kernel) c1438tl_closed c1438tr_closed
noncomputable def c1438 : VerifiedNonhalting4 := ⟨c1438M,
  GhostNGram.check_neverHalts c1438M c1438S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1438t_closed)⟩
noncomputable def c1439M : Machine 4 := unpackMachine4 3599041497
noncomputable def c1439tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0700103070c103f30fc00c00f0c3c0001
noncomputable def c1439tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00ccc33003c0ce3f04032003b0ce
noncomputable def c1439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1439tl c1439tr
noncomputable def c1439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1439t⟩
theorem c1439tl_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439tl.values = true := by
  decide +kernel
theorem c1439tr_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439tr.values = true := by
  decide +kernel
theorem c1439t_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1439tl c1439tr (by decide +kernel) c1439tl_closed c1439tr_closed
noncomputable def c1439 : VerifiedNonhalting4 := ⟨c1439M,
  GhostNGram.check_neverHalts c1439M c1439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1439t_closed)⟩
noncomputable def c1440M : Machine 4 := unpackMachine4 3599041557
noncomputable def c1440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc00f00380ce00cc0c10f040fc00c00f00004032
noncomputable def c1440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1440t⟩
theorem c1440t_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440t.values = true := by
  decide +kernel
noncomputable def c1440 : VerifiedNonhalting4 := ⟨c1440M,
  GhostNGram.check_neverHalts c1440M c1440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1440t_closed)⟩
noncomputable def c1441M : Machine 4 := unpackMachine4 3599361217
noncomputable def c1441t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e033803303043c100c00f00004032
noncomputable def c1441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1441t⟩
theorem c1441t_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441t.values = true := by
  decide +kernel
noncomputable def c1441 : VerifiedNonhalting4 := ⟨c1441M,
  GhostNGram.check_neverHalts c1441M c1441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1441t_closed)⟩
noncomputable def c1442M : Machine 4 := unpackMachine4 3599521217
noncomputable def c1442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e033803303043c100c00f00004032
noncomputable def c1442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1442t⟩
theorem c1442t_closed : every (GhostNGram.checkLocal c1442M c1442S 1) c1442t.values = true := by
  decide +kernel
noncomputable def c1442 : VerifiedNonhalting4 := ⟨c1442M,
  GhostNGram.check_neverHalts c1442M c1442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1442t_closed)⟩
noncomputable def c1443M : Machine 4 := unpackMachine4 3599681217
noncomputable def c1443t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330003c000e00fc80ff20033803c1000c80001000c000f00030400f2
noncomputable def c1443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c1443t⟩
theorem c1443t_closed : every (GhostNGram.checkLocal c1443M c1443S 2) c1443t.values = true := by
  decide +kernel
noncomputable def c1443 : VerifiedNonhalting4 := ⟨c1443M,
  GhostNGram.check_neverHalts c1443M c1443S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1443t_closed)⟩
noncomputable def c1444M : Machine 4 := unpackMachine4 3599849217
noncomputable def c1444t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c00f30003c03ce0003800ce000cc000d00f040fc1000040030003c003f0003040032
noncomputable def c1444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c1444t⟩
theorem c1444t_closed : every (GhostNGram.checkLocal c1444M c1444S 2) c1444t.values = true := by
  decide +kernel
noncomputable def c1444 : VerifiedNonhalting4 := ⟨c1444M,
  GhostNGram.check_neverHalts c1444M c1444S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1444t_closed)⟩
noncomputable def c1445M : Machine 4 := unpackMachine4 3599945217
noncomputable def c1445tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1cfc0ff00004cf000c00f0c3c03f0
noncomputable def c1445tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc83fdcff403d0f073c13f040fd
noncomputable def c1445tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1445tll c1445tlr
noncomputable def c1445trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f3b3ce3f3b0ce0038c0e0338cce
noncomputable def c1445trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3f00f03cf0f3003c0cf
noncomputable def c1445tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1445trl c1445trr
noncomputable def c1445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1445tl c1445tr
noncomputable def c1445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1445t⟩
theorem c1445tll_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445tll.values = true := by
  decide +kernel
theorem c1445tlr_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445tlr.values = true := by
  decide +kernel
theorem c1445tl_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1445tll c1445tlr (by decide +kernel) c1445tll_closed c1445tlr_closed
theorem c1445trl_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445trl.values = true := by
  decide +kernel
theorem c1445trr_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445trr.values = true := by
  decide +kernel
theorem c1445tr_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1445trl c1445trr (by decide +kernel) c1445trl_closed c1445trr_closed
theorem c1445t_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1445tl c1445tr (by decide +kernel) c1445tl_closed c1445tr_closed
noncomputable def c1445 : VerifiedNonhalting4 := ⟨c1445M,
  GhostNGram.check_neverHalts c1445M c1445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1445t_closed)⟩
noncomputable def c1446M : Machine 4 := unpackMachine4 4876961217
noncomputable def c1446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00380ce00cc3c100c00f00304002
noncomputable def c1446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1446t⟩
theorem c1446t_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446t.values = true := by
  decide +kernel
noncomputable def c1446 : VerifiedNonhalting4 := ⟨c1446M,
  GhostNGram.check_neverHalts c1446M c1446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1446t_closed)⟩
noncomputable def c1447M : Machine 4 := unpackMachine4 4877121217
noncomputable def c1447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e033803303043c100c00f00004002
noncomputable def c1447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1447t⟩
theorem c1447t_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447t.values = true := by
  decide +kernel
noncomputable def c1447 : VerifiedNonhalting4 := ⟨c1447M,
  GhostNGram.check_neverHalts c1447M c1447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1447t_closed)⟩
noncomputable def c1448M : Machine 4 := unpackMachine4 4878577217
noncomputable def c1448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003c00e033403203380c10f040f000c0c30000400d
noncomputable def c1448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1448t⟩
theorem c1448t_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448t.values = true := by
  decide +kernel
noncomputable def c1448 : VerifiedNonhalting4 := ⟨c1448M,
  GhostNGram.check_neverHalts c1448M c1448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1448t_closed)⟩
noncomputable def c1449M : Machine 4 := unpackMachine4 4878585217
noncomputable def c1449t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c03200380ce03043c100c0c3003c00cd
noncomputable def c1449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1449t⟩
theorem c1449t_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449t.values = true := by
  decide +kernel
noncomputable def c1449 : VerifiedNonhalting4 := ⟨c1449M,
  GhostNGram.check_neverHalts c1449M c1449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1449t_closed)⟩
noncomputable def c1450M : Machine 4 := unpackMachine4 4878593217
noncomputable def c1450t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c03200380ce03043c100c0c3003c00cd
noncomputable def c1450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1450t⟩
theorem c1450t_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450t.values = true := by
  decide +kernel
noncomputable def c1450 : VerifiedNonhalting4 := ⟨c1450M,
  GhostNGram.check_neverHalts c1450M c1450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1450t_closed)⟩
noncomputable def c1451M : Machine 4 := unpackMachine4 4878609217
noncomputable def c1451tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc1003040cc100f0400f0000c0303000cc003f0
noncomputable def c1451tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf000cc00f30003c00ce000c8000e00c3803ce
noncomputable def c1451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1451tl c1451tr
noncomputable def c1451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 1 3 2 0x0), c1451t⟩
theorem c1451tl_closed : every (GhostNGram.checkLocal c1451M c1451S 2) c1451tl.values = true := by
  decide +kernel
theorem c1451tr_closed : every (GhostNGram.checkLocal c1451M c1451S 2) c1451tr.values = true := by
  decide +kernel
theorem c1451t_closed : every (GhostNGram.checkLocal c1451M c1451S 2) c1451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1451tl c1451tr (by decide +kernel) c1451tl_closed c1451tr_closed
noncomputable def c1451 : VerifiedNonhalting4 := ⟨c1451M,
  GhostNGram.check_neverHalts c1451M c1451S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1451t_closed)⟩
noncomputable def c1452M : Machine 4 := unpackMachine4 4878625217
noncomputable def c1452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd03043c10334cf000c0c3003c0ff0
noncomputable def c1452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c3ce0cc800e0338033
noncomputable def c1452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1452tl c1452tr
noncomputable def c1452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1452t⟩
theorem c1452tl_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452tl.values = true := by
  decide +kernel
theorem c1452tr_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452tr.values = true := by
  decide +kernel
theorem c1452t_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1452tl c1452tr (by decide +kernel) c1452tl_closed c1452tr_closed
noncomputable def c1452 : VerifiedNonhalting4 := ⟨c1452M,
  GhostNGram.check_neverHalts c1452M c1452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1452t_closed)⟩
noncomputable def c1453M : Machine 4 := unpackMachine4 4878657217
noncomputable def c1453tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f070c10f073c1c3c3c0100c0c3003c00c1
noncomputable def c1453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0cec33803300cb03230f40fdc3f400e
noncomputable def c1453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1453tl c1453tr
noncomputable def c1453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1453t⟩
theorem c1453tl_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453tl.values = true := by
  decide +kernel
theorem c1453tr_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453tr.values = true := by
  decide +kernel
theorem c1453t_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1453tl c1453tr (by decide +kernel) c1453tl_closed c1453tr_closed
noncomputable def c1453 : VerifiedNonhalting4 := ⟨c1453M,
  GhostNGram.check_neverHalts c1453M c1453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1453t_closed)⟩
noncomputable def c1454M : Machine 4 := unpackMachine4 4878665217
noncomputable def c1454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fd0f073c13f04cf003040f000c0c30c3c30c1
noncomputable def c1454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03ccce00cf03330380cecff4032003b0ce
noncomputable def c1454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1454tl c1454tr
noncomputable def c1454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1454t⟩
theorem c1454tl_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454tl.values = true := by
  decide +kernel
theorem c1454tr_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454tr.values = true := by
  decide +kernel
theorem c1454t_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1454tl c1454tr (by decide +kernel) c1454tl_closed c1454tr_closed
noncomputable def c1454 : VerifiedNonhalting4 := ⟨c1454M,
  GhostNGram.check_neverHalts c1454M c1454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1454t_closed)⟩
noncomputable def c1455M : Machine 4 := unpackMachine4 4878673217
noncomputable def c1455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf070f000c0c3003c00c1
noncomputable def c1455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fc338033003c00ec3f4032c0c80ce
noncomputable def c1455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1455tl c1455tr
noncomputable def c1455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1455t⟩
theorem c1455tl_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455tl.values = true := by
  decide +kernel
theorem c1455tr_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455tr.values = true := by
  decide +kernel
theorem c1455t_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1455tl c1455tr (by decide +kernel) c1455tl_closed c1455tr_closed
noncomputable def c1455 : VerifiedNonhalting4 := ⟨c1455M,
  GhostNGram.check_neverHalts c1455M c1455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1455t_closed)⟩
noncomputable def c1456M : Machine 4 := unpackMachine4 4878689217
noncomputable def c1456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf003c0cf0f3800e033803303f40c10f040f000c0c300fc0032
noncomputable def c1456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1456t⟩
theorem c1456t_closed : every (GhostNGram.checkLocal c1456M c1456S 1) c1456t.values = true := by
  decide +kernel
noncomputable def c1456 : VerifiedNonhalting4 := ⟨c1456M,
  GhostNGram.check_neverHalts c1456M c1456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1456t_closed)⟩
noncomputable def c1457M : Machine 4 := unpackMachine4 4878697217
noncomputable def c1457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c03200380ce03043c100c0c3003c00fd
noncomputable def c1457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1457t⟩
theorem c1457t_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457t.values = true := by
  decide +kernel
noncomputable def c1457 : VerifiedNonhalting4 := ⟨c1457M,
  GhostNGram.check_neverHalts c1457M c1457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1457t_closed)⟩
noncomputable def c1458M : Machine 4 := unpackMachine4 4878713217
noncomputable def c1458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c03303383ce0fcc0320f040fd0fc003030c00f0030400e
noncomputable def c1458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1458t⟩
theorem c1458t_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458t.values = true := by
  decide +kernel
noncomputable def c1458 : VerifiedNonhalting4 := ⟨c1458M,
  GhostNGram.check_neverHalts c1458M c1458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1458t_closed)⟩
noncomputable def c1459M : Machine 4 := unpackMachine4 4878721217
noncomputable def c1459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0ce00cc00e00cb032033b3c1c3043c1300403003c30f00304fc1
noncomputable def c1459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1459t⟩
theorem c1459t_closed : every (GhostNGram.checkLocal c1459M c1459S 1) c1459t.values = true := by
  decide +kernel
noncomputable def c1459 : VerifiedNonhalting4 := ⟨c1459M,
  GhostNGram.check_neverHalts c1459M c1459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1459t_closed)⟩
noncomputable def c1460M : Machine 4 := unpackMachine4 4878881217
noncomputable def c1460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003fc3200380ce0f0403200c00f00304c32
noncomputable def c1460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1460t⟩
theorem c1460t_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460t.values = true := by
  decide +kernel
noncomputable def c1460 : VerifiedNonhalting4 := ⟨c1460M,
  GhostNGram.check_neverHalts c1460M c1460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1460t_closed)⟩
noncomputable def c1461M : Machine 4 := unpackMachine4 4879041237
noncomputable def c1461t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc00f00380ce00cc0c10f0400c00c00f00330032
noncomputable def c1461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1461t⟩
theorem c1461t_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461t.values = true := by
  decide +kernel
noncomputable def c1461 : VerifiedNonhalting4 := ⟨c1461M,
  GhostNGram.check_neverHalts c1461M c1461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1461t_closed)⟩
noncomputable def c1462M : Machine 4 := unpackMachine4 4879041277
noncomputable def c1462t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33003c00e033803303043c100c00f00330032
noncomputable def c1462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1462t⟩
theorem c1462t_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462t.values = true := by
  decide +kernel
noncomputable def c1462 : VerifiedNonhalting4 := ⟨c1462M,
  GhostNGram.check_neverHalts c1462M c1462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1462t_closed)⟩
noncomputable def c1463M : Machine 4 := unpackMachine4 4879041297
noncomputable def c1463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33003c00e033803303043c100c00f00330032
noncomputable def c1463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1463t⟩
theorem c1463t_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463t.values = true := by
  decide +kernel
noncomputable def c1463 : VerifiedNonhalting4 := ⟨c1463M,
  GhostNGram.check_neverHalts c1463M c1463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1463t_closed)⟩
noncomputable def c1464M : Machine 4 := unpackMachine4 4879041337
noncomputable def c1464tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc1003040cc100f0403f0000c00330003c000cc
noncomputable def c1464tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf0c0cc00f30003c03ce00038030e003380033
noncomputable def c1464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1464tl c1464tr
noncomputable def c1464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 1 3 2 0x0), c1464t⟩
theorem c1464tl_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464tl.values = true := by
  decide +kernel
theorem c1464tr_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464tr.values = true := by
  decide +kernel
theorem c1464t_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1464tl c1464tr (by decide +kernel) c1464tl_closed c1464tr_closed
noncomputable def c1464 : VerifiedNonhalting4 := ⟨c1464M,
  GhostNGram.check_neverHalts c1464M c1464S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1464t_closed)⟩
noncomputable def c1465M : Machine 4 := unpackMachine4 4879041357
noncomputable def c1465tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf073c13c040c1c3070cc0c070f000c00f00333301
noncomputable def c1465tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303f0ce00ccc33c3c800e00cb03203c80ce
noncomputable def c1465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1465tl c1465tr
noncomputable def c1465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1465t⟩
theorem c1465tl_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tl.values = true := by
  decide +kernel
theorem c1465tr_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tr.values = true := by
  decide +kernel
theorem c1465t_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1465tl c1465tr (by decide +kernel) c1465tl_closed c1465tr_closed
noncomputable def c1465 : VerifiedNonhalting4 := ⟨c1465M,
  GhostNGram.check_neverHalts c1465M c1465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1465t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part112

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part112
noncomputable def c1466M : Machine 4 := unpackMachine4 4879041377
noncomputable def c1466tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xe0f040320cc83cc00c00f003300c1
noncomputable def c1466tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033ccf30f3803330ccff3
noncomputable def c1466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1466tl c1466tr
noncomputable def c1466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1466t⟩
theorem c1466tl_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466tl.values = true := by
  decide +kernel
theorem c1466tr_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466tr.values = true := by
  decide +kernel
theorem c1466t_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1466tl c1466tr (by decide +kernel) c1466tl_closed c1466tr_closed
noncomputable def c1466 : VerifiedNonhalting4 := ⟨c1466M,
  GhostNGram.check_neverHalts c1466M c1466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1466t_closed)⟩
noncomputable def c1467M : Machine 4 := unpackMachine4 4879041397
noncomputable def c1467tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccf2303c80cf2300c803c1000c800f233330c0cc033300cf0000c000f00033000c1
noncomputable def c1467tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3f330fcc03c000f0c03c030f0cccf303300ccc0033003380cce0c0cf3333
noncomputable def c1467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c1467tl c1467tr
noncomputable def c1467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1467t⟩
theorem c1467tl_closed : every (GhostNGram.checkLocal c1467M c1467S 2) c1467tl.values = true := by
  decide +kernel
theorem c1467tr_closed : every (GhostNGram.checkLocal c1467M c1467S 2) c1467tr.values = true := by
  decide +kernel
theorem c1467t_closed : every (GhostNGram.checkLocal c1467M c1467S 2) c1467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c1467tl c1467tr (by decide +kernel) c1467tl_closed c1467tr_closed
noncomputable def c1467 : VerifiedNonhalting4 := ⟨c1467M,
  GhostNGram.check_neverHalts c1467M c1467S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1467t_closed)⟩
noncomputable def c1468M : Machine 4 := unpackMachine4 4879041497
noncomputable def c1468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f040fc00c00f0c3c30fc
noncomputable def c1468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00ccc33003c0ce00cb032003b0ce
noncomputable def c1468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1468tl c1468tr
noncomputable def c1468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1468t⟩
theorem c1468tl_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468tl.values = true := by
  decide +kernel
theorem c1468tr_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468tr.values = true := by
  decide +kernel
theorem c1468t_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1468tl c1468tr (by decide +kernel) c1468tl_closed c1468tr_closed
noncomputable def c1468 : VerifiedNonhalting4 := ⟨c1468M,
  GhostNGram.check_neverHalts c1468M c1468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1468t_closed)⟩
noncomputable def c1469M : Machine 4 := unpackMachine4 4879041537
noncomputable def c1469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf003c0cf00cc0ce0f38c3300c80c10f043f000c00f003f000e
noncomputable def c1469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1469t⟩
theorem c1469t_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469t.values = true := by
  decide +kernel
noncomputable def c1469 : VerifiedNonhalting4 := ⟨c1469M,
  GhostNGram.check_neverHalts c1469M c1469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1469t_closed)⟩
noncomputable def c1470M : Machine 4 := unpackMachine4 4879041557
noncomputable def c1470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33003c00e033803303043c100c00f003f0032
noncomputable def c1470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1470t⟩
theorem c1470t_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470t.values = true := by
  decide +kernel
noncomputable def c1470 : VerifiedNonhalting4 := ⟨c1470M,
  GhostNGram.check_neverHalts c1470M c1470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1470t_closed)⟩
noncomputable def c1471M : Machine 4 := unpackMachine4 4879041577
noncomputable def c1471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff040320f073c13f070fc03070f000c00f003f30c1
noncomputable def c1471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf00ccc33003f00e033bff2cfc8ff2003b0ce
noncomputable def c1471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1471tl c1471tr
noncomputable def c1471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1471t⟩
theorem c1471tl_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471tl.values = true := by
  decide +kernel
theorem c1471tr_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471tr.values = true := by
  decide +kernel
theorem c1471t_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1471tl c1471tr (by decide +kernel) c1471tl_closed c1471tr_closed
noncomputable def c1471 : VerifiedNonhalting4 := ⟨c1471M,
  GhostNGram.check_neverHalts c1471M c1471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1471t_closed)⟩
noncomputable def c1472M : Machine 4 := unpackMachine4 4879041597
noncomputable def c1472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033cc330f380330fcc00e0f0403203f003003c03f003040ce
noncomputable def c1472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1472t⟩
theorem c1472t_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472t.values = true := by
  decide +kernel
noncomputable def c1472 : VerifiedNonhalting4 := ⟨c1472M,
  GhostNGram.check_neverHalts c1472M c1472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1472t_closed)⟩
noncomputable def c1473M : Machine 4 := unpackMachine4 9996961217
noncomputable def c1473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e033803303043c100c00f00004002
noncomputable def c1473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1473t⟩
theorem c1473t_closed : every (GhostNGram.checkLocal c1473M c1473S 1) c1473t.values = true := by
  decide +kernel
noncomputable def c1473 : VerifiedNonhalting4 := ⟨c1473M,
  GhostNGram.check_neverHalts c1473M c1473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1473t_closed)⟩
noncomputable def c1474M : Machine 4 := unpackMachine4 9997121217
noncomputable def c1474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e033803303043c100c00f00004002
noncomputable def c1474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1474t⟩
theorem c1474t_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474t.values = true := by
  decide +kernel
noncomputable def c1474 : VerifiedNonhalting4 := ⟨c1474M,
  GhostNGram.check_neverHalts c1474M c1474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1474t_closed)⟩
noncomputable def c1475M : Machine 4 := unpackMachine4 9998577217
noncomputable def c1475t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003c00e033403203380c10f040f000c0c30000400d
noncomputable def c1475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1475t⟩
theorem c1475t_closed : every (GhostNGram.checkLocal c1475M c1475S 1) c1475t.values = true := by
  decide +kernel
noncomputable def c1475 : VerifiedNonhalting4 := ⟨c1475M,
  GhostNGram.check_neverHalts c1475M c1475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1475t_closed)⟩
noncomputable def c1476M : Machine 4 := unpackMachine4 9998585217
noncomputable def c1476t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f00c800e03380c10f040f000c0c3000040cd
noncomputable def c1476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1476t⟩
theorem c1476t_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476t.values = true := by
  decide +kernel
noncomputable def c1476 : VerifiedNonhalting4 := ⟨c1476M,
  GhostNGram.check_neverHalts c1476M c1476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1476t_closed)⟩
noncomputable def c1477M : Machine 4 := unpackMachine4 9998593217
noncomputable def c1477t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f00c800e03380c10f040f000c0c3000040cd
noncomputable def c1477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1477t⟩
theorem c1477t_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477t.values = true := by
  decide +kernel
noncomputable def c1477 : VerifiedNonhalting4 := ⟨c1477M,
  GhostNGram.check_neverHalts c1477M c1477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1477t_closed)⟩
noncomputable def c1478M : Machine 4 := unpackMachine4 9998625217
noncomputable def c1478tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c10ffc000010030430f0000c03030003c033f0
noncomputable def c1478tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0003800ce000cc033200f340fcd000c80f32
noncomputable def c1478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1478tl c1478tr
noncomputable def c1478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c1478t⟩
theorem c1478tl_closed : every (GhostNGram.checkLocal c1478M c1478S 2) c1478tl.values = true := by
  decide +kernel
theorem c1478tr_closed : every (GhostNGram.checkLocal c1478M c1478S 2) c1478tr.values = true := by
  decide +kernel
theorem c1478t_closed : every (GhostNGram.checkLocal c1478M c1478S 2) c1478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1478tl c1478tr (by decide +kernel) c1478tl_closed c1478tr_closed
noncomputable def c1478 : VerifiedNonhalting4 := ⟨c1478M,
  GhostNGram.check_neverHalts c1478M c1478S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1478t_closed)⟩
noncomputable def c1479M : Machine 4 := unpackMachine4 9998633217
noncomputable def c1479tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c1003340c010ffc00001003040cf00f3c000f0000c030300c3c033f0
noncomputable def c1479tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f03c3c0f33000cc03330003c000e00338033203f34003203cc80cce
noncomputable def c1479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1479tl c1479tr
noncomputable def c1479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c1479t⟩
theorem c1479tl_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479tl.values = true := by
  decide +kernel
theorem c1479tr_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479tr.values = true := by
  decide +kernel
theorem c1479t_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1479tl c1479tr (by decide +kernel) c1479tl_closed c1479tr_closed
noncomputable def c1479 : VerifiedNonhalting4 := ⟨c1479M,
  GhostNGram.check_neverHalts c1479M c1479S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1479t_closed)⟩
noncomputable def c1480M : Machine 4 := unpackMachine4 9998657217
noncomputable def c1480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf07c0103070c1c3c000100c0c3003c3001
noncomputable def c1480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003c00e033b0cec3f4032ff04c3d03f7032
noncomputable def c1480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1480tl c1480tr
noncomputable def c1480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1480t⟩
theorem c1480tl_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480tl.values = true := by
  decide +kernel
theorem c1480tr_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480tr.values = true := by
  decide +kernel
theorem c1480t_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1480tl c1480tr (by decide +kernel) c1480tl_closed c1480tr_closed
noncomputable def c1480 : VerifiedNonhalting4 := ⟨c1480M,
  GhostNGram.check_neverHalts c1480M c1480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1480t_closed)⟩
noncomputable def c1481M : Machine 4 := unpackMachine4 9998665217
noncomputable def c1481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f040fd0f040c1c3073c1c004cf000040f000c0c30c3c0c01
noncomputable def c1481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc03c033c338ccec0cc00e30380320ff73fdc0c80ce
noncomputable def c1481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1481tl c1481tr
noncomputable def c1481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1481t⟩
theorem c1481tl_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481tl.values = true := by
  decide +kernel
theorem c1481tr_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481tr.values = true := by
  decide +kernel
theorem c1481t_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1481tl c1481tr (by decide +kernel) c1481tl_closed c1481tr_closed
noncomputable def c1481 : VerifiedNonhalting4 := ⟨c1481M,
  GhostNGram.check_neverHalts c1481M c1481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1481t_closed)⟩
noncomputable def c1482M : Machine 4 := unpackMachine4 9998697217
noncomputable def c1482t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f00c800e03380c10f040f000c0c3000040fd
noncomputable def c1482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1482t⟩
theorem c1482t_closed : every (GhostNGram.checkLocal c1482M c1482S 1) c1482t.values = true := by
  decide +kernel
noncomputable def c1482 : VerifiedNonhalting4 := ⟨c1482M,
  GhostNGram.check_neverHalts c1482M c1482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1482t_closed)⟩
noncomputable def c1483M : Machine 4 := unpackMachine4 9998721217
noncomputable def c1483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c130040c1c30400100c00f0c3c3001
noncomputable def c1483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0ce00cc00e3f04032c0c80ce
noncomputable def c1483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1483tl c1483tr
noncomputable def c1483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1483t⟩
theorem c1483tl_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483tl.values = true := by
  decide +kernel
theorem c1483tr_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483tr.values = true := by
  decide +kernel
theorem c1483t_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1483tl c1483tr (by decide +kernel) c1483tl_closed c1483tr_closed
noncomputable def c1483 : VerifiedNonhalting4 := ⟨c1483M,
  GhostNGram.check_neverHalts c1483M c1483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1483t_closed)⟩
noncomputable def c1484M : Machine 4 := unpackMachine4 9998881217
noncomputable def c1484t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00ff0c800e03383c100c800100c00f00304c32
noncomputable def c1484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1484t⟩
theorem c1484t_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484t.values = true := by
  decide +kernel
noncomputable def c1484 : VerifiedNonhalting4 := ⟨c1484M,
  GhostNGram.check_neverHalts c1484M c1484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1484t_closed)⟩
noncomputable def c1485M : Machine 4 := unpackMachine4 9999041237
noncomputable def c1485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33003c0ce00c800e00cc001030400c00c00f003303c1
noncomputable def c1485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1485t⟩
theorem c1485t_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485t.values = true := by
  decide +kernel
noncomputable def c1485 : VerifiedNonhalting4 := ⟨c1485M,
  GhostNGram.check_neverHalts c1485M c1485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1485t_closed)⟩
noncomputable def c1486M : Machine 4 := unpackMachine4 9999041277
noncomputable def c1486t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc00f00380ce00cc0c10f040cc00c00f00004032
noncomputable def c1486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1486t⟩
theorem c1486t_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486t.values = true := by
  decide +kernel
noncomputable def c1486 : VerifiedNonhalting4 := ⟨c1486M,
  GhostNGram.check_neverHalts c1486M c1486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1486t_closed)⟩
noncomputable def c1487M : Machine 4 := unpackMachine4 9999041297
noncomputable def c1487t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc00f00380ce00cc0c10f040cc00c00f00004032
noncomputable def c1487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1487t⟩
theorem c1487t_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487t.values = true := by
  decide +kernel
noncomputable def c1487 : VerifiedNonhalting4 := ⟨c1487M,
  GhostNGram.check_neverHalts c1487M c1487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1487t_closed)⟩
noncomputable def c1488M : Machine 4 := unpackMachine4 9999041377
noncomputable def c1488tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x320000400c100f0403cc000c000f0003300fcc
noncomputable def c1488tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0c3cc33f30ffcc003303cc8000e003383033
noncomputable def c1488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1488tl c1488tr
noncomputable def c1488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c1488t⟩
theorem c1488tl_closed : every (GhostNGram.checkLocal c1488M c1488S 2) c1488tl.values = true := by
  decide +kernel
theorem c1488tr_closed : every (GhostNGram.checkLocal c1488M c1488S 2) c1488tr.values = true := by
  decide +kernel
theorem c1488t_closed : every (GhostNGram.checkLocal c1488M c1488S 2) c1488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1488tl c1488tr (by decide +kernel) c1488tl_closed c1488tr_closed
noncomputable def c1488 : VerifiedNonhalting4 := ⟨c1488M,
  GhostNGram.check_neverHalts c1488M c1488S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1488t_closed)⟩
noncomputable def c1489M : Machine 4 := unpackMachine4 9999041397
noncomputable def c1489tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33203cc803c10300400c1000c803cc03f300cf0000c000f0003300001
noncomputable def c1489tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f03c3c3ff30f3cc33f30003c033303ccc0033003380cce0c0cc30f3
noncomputable def c1489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c1489tl c1489tr
noncomputable def c1489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c1489t⟩
theorem c1489tl_closed : every (GhostNGram.checkLocal c1489M c1489S 2) c1489tl.values = true := by
  decide +kernel
theorem c1489tr_closed : every (GhostNGram.checkLocal c1489M c1489S 2) c1489tr.values = true := by
  decide +kernel
theorem c1489t_closed : every (GhostNGram.checkLocal c1489M c1489S 2) c1489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c1489tl c1489tr (by decide +kernel) c1489tl_closed c1489tr_closed
noncomputable def c1489 : VerifiedNonhalting4 := ⟨c1489M,
  GhostNGram.check_neverHalts c1489M c1489S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1489t_closed)⟩
noncomputable def c1490M : Machine 4 := unpackMachine4 9999041557
noncomputable def c1490t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc00f00380ce00cc0c10f040fc00c00f00004032
noncomputable def c1490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1490t⟩
theorem c1490t_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490t.values = true := by
  decide +kernel
noncomputable def c1490 : VerifiedNonhalting4 := ⟨c1490M,
  GhostNGram.check_neverHalts c1490M c1490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1490t_closed)⟩
noncomputable def c1491M : Machine 4 := unpackMachine4 11277121217
noncomputable def c1491t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e033803303043c100c00f00004002
noncomputable def c1491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1491t⟩
theorem c1491t_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491t.values = true := by
  decide +kernel
noncomputable def c1491 : VerifiedNonhalting4 := ⟨c1491M,
  GhostNGram.check_neverHalts c1491M c1491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1491t_closed)⟩
noncomputable def c1492M : Machine 4 := unpackMachine4 11278577217
noncomputable def c1492t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003c00e033403203380c10f040f000c0c30000400d
noncomputable def c1492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1492t⟩
theorem c1492t_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492t.values = true := by
  decide +kernel
noncomputable def c1492 : VerifiedNonhalting4 := ⟨c1492M,
  GhostNGram.check_neverHalts c1492M c1492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1492t_closed)⟩
noncomputable def c1493M : Machine 4 := unpackMachine4 11278657217
noncomputable def c1493tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f070c10f073c1c3c3c0100c0c3003c00c1
noncomputable def c1493tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0cec33803300cb03230f40fdc3f400e
noncomputable def c1493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1493tl c1493tr
noncomputable def c1493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1493t⟩
theorem c1493tl_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493tl.values = true := by
  decide +kernel
theorem c1493tr_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493tr.values = true := by
  decide +kernel
theorem c1493t_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1493tl c1493tr (by decide +kernel) c1493tl_closed c1493tr_closed
noncomputable def c1493 : VerifiedNonhalting4 := ⟨c1493M,
  GhostNGram.check_neverHalts c1493M c1493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1493t_closed)⟩
noncomputable def c1494M : Machine 4 := unpackMachine4 11278721217
noncomputable def c1494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0ce00cc00e00cb032033b3c1c3043c1300403003c30f00304fc1
noncomputable def c1494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1494t⟩
theorem c1494t_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494t.values = true := by
  decide +kernel
noncomputable def c1494 : VerifiedNonhalting4 := ⟨c1494M,
  GhostNGram.check_neverHalts c1494M c1494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1494t_closed)⟩
noncomputable def c1495M : Machine 4 := unpackMachine4 11278881217
noncomputable def c1495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003fc3200380ce0f0403200c00f00304c32
noncomputable def c1495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1495t⟩
theorem c1495t_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495t.values = true := by
  decide +kernel
noncomputable def c1495 : VerifiedNonhalting4 := ⟨c1495M,
  GhostNGram.check_neverHalts c1495M c1495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1495t_closed)⟩
noncomputable def c1496M : Machine 4 := unpackMachine4 15116977217
noncomputable def c1496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fc00e033400203380c10f040f000c0c30000400d
noncomputable def c1496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1496t⟩
theorem c1496t_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496t.values = true := by
  decide +kernel
noncomputable def c1496 : VerifiedNonhalting4 := ⟨c1496M,
  GhostNGram.check_neverHalts c1496M c1496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1496t_closed)⟩
noncomputable def c1497M : Machine 4 := unpackMachine4 15117137217
noncomputable def c1497t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fc00e033400203380c10f040f000c0c30000400d
noncomputable def c1497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1497t⟩
theorem c1497t_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497t.values = true := by
  decide +kernel
noncomputable def c1497 : VerifiedNonhalting4 := ⟨c1497M,
  GhostNGram.check_neverHalts c1497M c1497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1497t_closed)⟩
noncomputable def c1498M : Machine 4 := unpackMachine4 15117297217
noncomputable def c1498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fc00e033400203380c10f040f000c0c30000400d
noncomputable def c1498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1498t⟩
theorem c1498t_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498t.values = true := by
  decide +kernel
noncomputable def c1498 : VerifiedNonhalting4 := ⟨c1498M,
  GhostNGram.check_neverHalts c1498M c1498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1498t_closed)⟩
noncomputable def c1499M : Machine 4 := unpackMachine4 15117457217
noncomputable def c1499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fc00e033400203380c10f040f000c0c30000400d
noncomputable def c1499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1499t⟩
theorem c1499t_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499t.values = true := by
  decide +kernel
noncomputable def c1499 : VerifiedNonhalting4 := ⟨c1499M,
  GhostNGram.check_neverHalts c1499M c1499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1499t_closed)⟩
noncomputable def c1500M : Machine 4 := unpackMachine4 15117777217
noncomputable def c1500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fc00e033400203380c10f040f000c0c30000400d
noncomputable def c1500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1500t⟩
theorem c1500t_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500t.values = true := by
  decide +kernel
noncomputable def c1500 : VerifiedNonhalting4 := ⟨c1500M,
  GhostNGram.check_neverHalts c1500M c1500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1500t_closed)⟩
noncomputable def c1501M : Machine 4 := unpackMachine4 15117937217
noncomputable def c1501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fc00e033400203380c10f040f000c0c30000400d
noncomputable def c1501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1501t⟩
theorem c1501t_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501t.values = true := by
  decide +kernel
noncomputable def c1501 : VerifiedNonhalting4 := ⟨c1501M,
  GhostNGram.check_neverHalts c1501M c1501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1501t_closed)⟩
noncomputable def c1502M : Machine 4 := unpackMachine4 15118097217
noncomputable def c1502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fc00e033400203380c10f040f000c0c30000400d
noncomputable def c1502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1502t⟩
theorem c1502t_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502t.values = true := by
  decide +kernel
noncomputable def c1502 : VerifiedNonhalting4 := ⟨c1502M,
  GhostNGram.check_neverHalts c1502M c1502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1502t_closed)⟩
noncomputable def c1503M : Machine 4 := unpackMachine4 15118257217
noncomputable def c1503t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fc00e033400203380c10f040f000c0c30000400d
noncomputable def c1503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1503t⟩
theorem c1503t_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503t.values = true := by
  decide +kernel
noncomputable def c1503 : VerifiedNonhalting4 := ⟨c1503M,
  GhostNGram.check_neverHalts c1503M c1503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1503t_closed)⟩
noncomputable def c1504M : Machine 4 := unpackMachine4 15118577217
noncomputable def c1504t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fc00e033403203380c10f040f000c0c30000400d
noncomputable def c1504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1504t⟩
theorem c1504t_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504t.values = true := by
  decide +kernel
noncomputable def c1504 : VerifiedNonhalting4 := ⟨c1504M,
  GhostNGram.check_neverHalts c1504M c1504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1504t_closed)⟩
noncomputable def c1505M : Machine 4 := unpackMachine4 15118737217
noncomputable def c1505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf040c1c3043c1c3c000100c0c3003c0c01
noncomputable def c1505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0cec33803300cb03200340cdc33400e
noncomputable def c1505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1505tl c1505tr
noncomputable def c1505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1505t⟩
theorem c1505tl_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505tl.values = true := by
  decide +kernel
theorem c1505tr_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505tr.values = true := by
  decide +kernel
theorem c1505t_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1505tl c1505tr (by decide +kernel) c1505tl_closed c1505tr_closed
noncomputable def c1505 : VerifiedNonhalting4 := ⟨c1505M,
  GhostNGram.check_neverHalts c1505M c1505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1505t_closed)⟩
noncomputable def c1506M : Machine 4 := unpackMachine4 15118897217
noncomputable def c1506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0338033f0c803230c800e00340c10f040f000c0c3000040cd
noncomputable def c1506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1506t⟩
theorem c1506t_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506t.values = true := by
  decide +kernel
noncomputable def c1506 : VerifiedNonhalting4 := ⟨c1506M,
  GhostNGram.check_neverHalts c1506M c1506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1506t_closed)⟩
noncomputable def c1507M : Machine 4 := unpackMachine4 15119377217
noncomputable def c1507t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fc00e033403203380c10f040f000c0c30000400d
noncomputable def c1507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1507t⟩
theorem c1507t_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507t.values = true := by
  decide +kernel
noncomputable def c1507 : VerifiedNonhalting4 := ⟨c1507M,
  GhostNGram.check_neverHalts c1507M c1507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1507t_closed)⟩
noncomputable def c1508M : Machine 4 := unpackMachine4 15119537217
noncomputable def c1508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fc00e033403203380c10f040f000c0c30000400d
noncomputable def c1508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1508t⟩
theorem c1508t_closed : every (GhostNGram.checkLocal c1508M c1508S 1) c1508t.values = true := by
  decide +kernel
noncomputable def c1508 : VerifiedNonhalting4 := ⟨c1508M,
  GhostNGram.check_neverHalts c1508M c1508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1508t_closed)⟩
noncomputable def c1509M : Machine 4 := unpackMachine4 15119697217
noncomputable def c1509t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc00ce000cc0ff2003c803f20003800cd00f04000d0000400300c0c000f0003040032
noncomputable def c1509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c1509t⟩
theorem c1509t_closed : every (GhostNGram.checkLocal c1509M c1509S 2) c1509t.values = true := by
  decide +kernel
noncomputable def c1509 : VerifiedNonhalting4 := ⟨c1509M,
  GhostNGram.check_neverHalts c1509M c1509S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1509t_closed)⟩
noncomputable def c1510M : Machine 4 := unpackMachine4 15116825217
noncomputable def c1510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e033803303043c100c0c3003c00cd
noncomputable def c1510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1510t⟩
theorem c1510t_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510t.values = true := by
  decide +kernel
noncomputable def c1510 : VerifiedNonhalting4 := ⟨c1510M,
  GhostNGram.check_neverHalts c1510M c1510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1510t_closed)⟩
noncomputable def c1511M : Machine 4 := unpackMachine4 15116833217
noncomputable def c1511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e033803303043c100c0c3003c00cd
noncomputable def c1511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1511t⟩
theorem c1511t_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511t.values = true := by
  decide +kernel
noncomputable def c1511 : VerifiedNonhalting4 := ⟨c1511M,
  GhostNGram.check_neverHalts c1511M c1511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1511t_closed)⟩
noncomputable def c1512M : Machine 4 := unpackMachine4 15117177217
noncomputable def c1512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f033803303080cd000800e0f0430103040f000c0c30000400d
noncomputable def c1512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1512t⟩
theorem c1512t_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512t.values = true := by
  decide +kernel
noncomputable def c1512 : VerifiedNonhalting4 := ⟨c1512M,
  GhostNGram.check_neverHalts c1512M c1512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1512t_closed)⟩
noncomputable def c1513M : Machine 4 := unpackMachine4 15117337217
noncomputable def c1513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f030800e03380c10f040f000c0c300c040cd
noncomputable def c1513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1513t⟩
theorem c1513t_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513t.values = true := by
  decide +kernel
noncomputable def c1513 : VerifiedNonhalting4 := ⟨c1513M,
  GhostNGram.check_neverHalts c1513M c1513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1513t_closed)⟩
noncomputable def c1514M : Machine 4 := unpackMachine4 15117497217
noncomputable def c1514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f030800e03380c10f040f000c0c300c040cd
noncomputable def c1514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1514t⟩
theorem c1514t_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514t.values = true := by
  decide +kernel
noncomputable def c1514 : VerifiedNonhalting4 := ⟨c1514M,
  GhostNGram.check_neverHalts c1514M c1514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1514t_closed)⟩
noncomputable def c1515M : Machine 4 := unpackMachine4 15117977217
noncomputable def c1515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f030800e03380c10f040f000c0c300c040cd
noncomputable def c1515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1515t⟩
theorem c1515t_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515t.values = true := by
  decide +kernel
noncomputable def c1515 : VerifiedNonhalting4 := ⟨c1515M,
  GhostNGram.check_neverHalts c1515M c1515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1515t_closed)⟩
noncomputable def c1516M : Machine 4 := unpackMachine4 15118137217
noncomputable def c1516tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf0003c030f0033c03330000c030300f0c03f30
noncomputable def c1516tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcd003340ccd00f3400c10ffc0030103c0403c1
noncomputable def c1516tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13296) c1516tll c1516tlr
noncomputable def c1516trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0e00f080fc20003800c203008030203c080cc2
noncomputable def c1516trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f000fc0c3f00cfc0333033380033030cc0f33
noncomputable def c1516tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c1516trl c1516trr
noncomputable def c1516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c1516tl c1516tr
noncomputable def c1516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c1516t⟩
theorem c1516tll_closed : every (GhostNGram.checkLocal c1516M c1516S 2) c1516tll.values = true := by
  decide +kernel
theorem c1516tlr_closed : every (GhostNGram.checkLocal c1516M c1516S 2) c1516tlr.values = true := by
  decide +kernel
theorem c1516tl_closed : every (GhostNGram.checkLocal c1516M c1516S 2) c1516tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13296) c1516tll c1516tlr (by decide +kernel) c1516tll_closed c1516tlr_closed
theorem c1516trl_closed : every (GhostNGram.checkLocal c1516M c1516S 2) c1516trl.values = true := by
  decide +kernel
theorem c1516trr_closed : every (GhostNGram.checkLocal c1516M c1516S 2) c1516trr.values = true := by
  decide +kernel
theorem c1516tr_closed : every (GhostNGram.checkLocal c1516M c1516S 2) c1516tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c1516trl c1516trr (by decide +kernel) c1516trl_closed c1516trr_closed
theorem c1516t_closed : every (GhostNGram.checkLocal c1516M c1516S 2) c1516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c1516tl c1516tr (by decide +kernel) c1516tl_closed c1516tr_closed
noncomputable def c1516 : VerifiedNonhalting4 := ⟨c1516M,
  GhostNGram.check_neverHalts c1516M c1516S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1516t_closed)⟩
noncomputable def c1517M : Machine 4 := unpackMachine4 15118297217
noncomputable def c1517tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33403cd00304030103c0403c10cfc00cf00f3c000f0000c030300c3c03ff0
noncomputable def c1517tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f03cfc0f33000cc0333000fc000e0033803c2003080cc203f080cce
noncomputable def c1517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1517tl c1517tr
noncomputable def c1517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c1517t⟩
theorem c1517tl_closed : every (GhostNGram.checkLocal c1517M c1517S 2) c1517tl.values = true := by
  decide +kernel
theorem c1517tr_closed : every (GhostNGram.checkLocal c1517M c1517S 2) c1517tr.values = true := by
  decide +kernel
theorem c1517t_closed : every (GhostNGram.checkLocal c1517M c1517S 2) c1517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1517tl c1517tr (by decide +kernel) c1517tl_closed c1517tr_closed
noncomputable def c1517 : VerifiedNonhalting4 := ⟨c1517M,
  GhostNGram.check_neverHalts c1517M c1517S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1517t_closed)⟩
noncomputable def c1518M : Machine 4 := unpackMachine4 15118777217
noncomputable def c1518tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf073c103073013c070c13004001c0040f000c0c30c3c0301
noncomputable def c1518tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc03f033b0f2003b0cec0cb0cd00c8c0d003700d03340f2
noncomputable def c1518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1518tl c1518tr
noncomputable def c1518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1518t⟩
theorem c1518tl_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518tl.values = true := by
  decide +kernel
theorem c1518tr_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518tr.values = true := by
  decide +kernel
theorem c1518t_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1518tl c1518tr (by decide +kernel) c1518tl_closed c1518tr_closed
noncomputable def c1518 : VerifiedNonhalting4 := ⟨c1518M,
  GhostNGram.check_neverHalts c1518M c1518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1518t_closed)⟩
noncomputable def c1519M : Machine 4 := unpackMachine4 15118937217
noncomputable def c1519tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3033403c1003373f0103c043f01003043301cc3c00301003c000300c0c330300c3c33301
noncomputable def c1519tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc03f300cc003fcc33800ce0c33800330c038c3f200038c0f230f3400f200fcb300e
noncomputable def c1519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1519tl c1519tr
noncomputable def c1519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1519t⟩
theorem c1519tl_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519tl.values = true := by
  decide +kernel
theorem c1519tr_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519tr.values = true := by
  decide +kernel
theorem c1519t_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1519tl c1519tr (by decide +kernel) c1519tl_closed c1519tr_closed
noncomputable def c1519 : VerifiedNonhalting4 := ⟨c1519M,
  GhostNGram.check_neverHalts c1519M c1519S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1519t_closed)⟩
noncomputable def c1520M : Machine 4 := unpackMachine4 15119577217
noncomputable def c1520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f03c800e03380c10f040f000c0c300c040cd
noncomputable def c1520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1520t⟩
theorem c1520t_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520t.values = true := by
  decide +kernel
noncomputable def c1520 : VerifiedNonhalting4 := ⟨c1520M,
  GhostNGram.check_neverHalts c1520M c1520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1520t_closed)⟩
noncomputable def c1521M : Machine 4 := unpackMachine4 15119737217
noncomputable def c1521t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc003f0003803f203fc800ce0033400c100f0400f0000c0303000c0400f2
noncomputable def c1521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c1521t⟩
theorem c1521t_closed : every (GhostNGram.checkLocal c1521M c1521S 2) c1521t.values = true := by
  decide +kernel
noncomputable def c1521 : VerifiedNonhalting4 := ⟨c1521M,
  GhostNGram.check_neverHalts c1521M c1521S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1521t_closed)⟩
noncomputable def c1522M : Machine 4 := unpackMachine4 15117025217
noncomputable def c1522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fc30200380ce03043c100c0c3003c00cd
noncomputable def c1522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1522t⟩
theorem c1522t_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522t.values = true := by
  decide +kernel
noncomputable def c1522 : VerifiedNonhalting4 := ⟨c1522M,
  GhostNGram.check_neverHalts c1522M c1522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1522t_closed)⟩
noncomputable def c1523M : Machine 4 := unpackMachine4 15117185217
noncomputable def c1523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fc30200380ce03043c100c0c3003c00cd
noncomputable def c1523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1523t⟩
theorem c1523t_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523t.values = true := by
  decide +kernel
noncomputable def c1523 : VerifiedNonhalting4 := ⟨c1523M,
  GhostNGram.check_neverHalts c1523M c1523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1523t_closed)⟩
noncomputable def c1524M : Machine 4 := unpackMachine4 15117345217
noncomputable def c1524t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f030800e03383c103340f000c0c300304302
noncomputable def c1524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1524t⟩
theorem c1524t_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524t.values = true := by
  decide +kernel
noncomputable def c1524 : VerifiedNonhalting4 := ⟨c1524M,
  GhostNGram.check_neverHalts c1524M c1524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1524t_closed)⟩
noncomputable def c1525M : Machine 4 := unpackMachine4 15117825217
noncomputable def c1525tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333403c1003343ff00f3c033f00030430f00fcc000f00f0c000300c0c00c300ccc00cf0
noncomputable def c1525tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3f030fc033f03ccc0c3300ccc003f033380c0e003380f0203f340302000380033
noncomputable def c1525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1525tl c1525tr
noncomputable def c1525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c1525t⟩
theorem c1525tl_closed : every (GhostNGram.checkLocal c1525M c1525S 2) c1525tl.values = true := by
  decide +kernel
theorem c1525tr_closed : every (GhostNGram.checkLocal c1525M c1525S 2) c1525tr.values = true := by
  decide +kernel
theorem c1525t_closed : every (GhostNGram.checkLocal c1525M c1525S 2) c1525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1525tl c1525tr (by decide +kernel) c1525tl_closed c1525tr_closed
noncomputable def c1525 : VerifiedNonhalting4 := ⟨c1525M,
  GhostNGram.check_neverHalts c1525M c1525S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1525t_closed)⟩
noncomputable def c1526M : Machine 4 := unpackMachine4 15117985217
noncomputable def c1526t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc003f00c08000e0033800c100f0400f0000c030300300400cd
noncomputable def c1526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c1526t⟩
theorem c1526t_closed : every (GhostNGram.checkLocal c1526M c1526S 2) c1526t.values = true := by
  decide +kernel
noncomputable def c1526 : VerifiedNonhalting4 := ⟨c1526M,
  GhostNGram.check_neverHalts c1526M c1526S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1526t_closed)⟩
noncomputable def c1527M : Machine 4 := unpackMachine4 15118145217
noncomputable def c1527tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3400cd0333400c10cfc03ff000f040cf0003c030f00ccc000300c0c03c300fcc03cf0
noncomputable def c1527tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cfc0c3f00cfc0f33030cc0333000fc0cce0303800ce03c080002030080302000380033
noncomputable def c1527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1527tl c1527tr
noncomputable def c1527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c1527t⟩
theorem c1527tl_closed : every (GhostNGram.checkLocal c1527M c1527S 2) c1527tl.values = true := by
  decide +kernel
theorem c1527tr_closed : every (GhostNGram.checkLocal c1527M c1527S 2) c1527tr.values = true := by
  decide +kernel
theorem c1527t_closed : every (GhostNGram.checkLocal c1527M c1527S 2) c1527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1527tl c1527tr (by decide +kernel) c1527tl_closed c1527tr_closed
noncomputable def c1527 : VerifiedNonhalting4 := ⟨c1527M,
  GhostNGram.check_neverHalts c1527M c1527S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1527t_closed)⟩
noncomputable def c1528M : Machine 4 := unpackMachine4 15118305217
noncomputable def c1528tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccd00f0400cd0ffc03cf00cfc000c10c3c03f30003c03c30000c030300ccc00cf0
noncomputable def c1528tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3f030fc033f03ccc0c3300ccc003f033380c0e003380f0203f340302000380033
noncomputable def c1528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1528tl c1528tr
noncomputable def c1528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c1528t⟩
theorem c1528tl_closed : every (GhostNGram.checkLocal c1528M c1528S 2) c1528tl.values = true := by
  decide +kernel
theorem c1528tr_closed : every (GhostNGram.checkLocal c1528M c1528S 2) c1528tr.values = true := by
  decide +kernel
theorem c1528t_closed : every (GhostNGram.checkLocal c1528M c1528S 2) c1528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1528tl c1528tr (by decide +kernel) c1528tl_closed c1528tr_closed
noncomputable def c1528 : VerifiedNonhalting4 := ⟨c1528M,
  GhostNGram.check_neverHalts c1528M c1528S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1528t_closed)⟩
noncomputable def c1529M : Machine 4 := unpackMachine4 15118625217
noncomputable def c1529tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf043ff00030430f0000c03030003c033f0
noncomputable def c1529tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc00ce000cc0f3200f340fcd00cc8000e
noncomputable def c1529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1529tl c1529tr
noncomputable def c1529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c1529t⟩
theorem c1529tl_closed : every (GhostNGram.checkLocal c1529M c1529S 2) c1529tl.values = true := by
  decide +kernel
theorem c1529tr_closed : every (GhostNGram.checkLocal c1529M c1529S 2) c1529tr.values = true := by
  decide +kernel
theorem c1529t_closed : every (GhostNGram.checkLocal c1529M c1529S 2) c1529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1529tl c1529tr (by decide +kernel) c1529tl_closed c1529tr_closed
noncomputable def c1529 : VerifiedNonhalting4 := ⟨c1529M,
  GhostNGram.check_neverHalts c1529M c1529S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1529t_closed)⟩
noncomputable def c1530M : Machine 4 := unpackMachine4 15118785217
noncomputable def c1530tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f07fc1f3043c1cf040c1c3040f000c0c30c3c0cc1
noncomputable def c1530tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300ff00e033b0ce3ccbf32c334332ccc800e
noncomputable def c1530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1530tl c1530tr
noncomputable def c1530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1530t⟩
theorem c1530tl_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530tl.values = true := by
  decide +kernel
theorem c1530tr_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530tr.values = true := by
  decide +kernel
theorem c1530t_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1530tl c1530tr (by decide +kernel) c1530tl_closed c1530tr_closed
noncomputable def c1530 : VerifiedNonhalting4 := ⟨c1530M,
  GhostNGram.check_neverHalts c1530M c1530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1530t_closed)⟩
noncomputable def c1531M : Machine 4 := unpackMachine4 15119425217
noncomputable def c1531tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c10033433f00ffc000c10c3c00cf0000c03030003c03cf0
noncomputable def c1531tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc0033000fc033f0003800ce03f34033203cc80cce
noncomputable def c1531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1531tl c1531tr
noncomputable def c1531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c1531t⟩
theorem c1531tl_closed : every (GhostNGram.checkLocal c1531M c1531S 2) c1531tl.values = true := by
  decide +kernel
theorem c1531tr_closed : every (GhostNGram.checkLocal c1531M c1531S 2) c1531tr.values = true := by
  decide +kernel
theorem c1531t_closed : every (GhostNGram.checkLocal c1531M c1531S 2) c1531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1531tl c1531tr (by decide +kernel) c1531tl_closed c1531tr_closed
noncomputable def c1531 : VerifiedNonhalting4 := ⟨c1531M,
  GhostNGram.check_neverHalts c1531M c1531S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1531t_closed)⟩
noncomputable def c1532M : Machine 4 := unpackMachine4 15119745217
noncomputable def c1532tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf340fcd0030403c1003343cf00cfc000f0000c030300c3c03ff0
noncomputable def c1532tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f03cfc0cce000cc003f03fc8000e03cc80cf200fc800ce
noncomputable def c1532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1532tl c1532tr
noncomputable def c1532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c1532t⟩
theorem c1532tl_closed : every (GhostNGram.checkLocal c1532M c1532S 2) c1532tl.values = true := by
  decide +kernel
theorem c1532tr_closed : every (GhostNGram.checkLocal c1532M c1532S 2) c1532tr.values = true := by
  decide +kernel
theorem c1532t_closed : every (GhostNGram.checkLocal c1532M c1532S 2) c1532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1532tl c1532tr (by decide +kernel) c1532tl_closed c1532tr_closed
noncomputable def c1532 : VerifiedNonhalting4 := ⟨c1532M,
  GhostNGram.check_neverHalts c1532M c1532S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1532t_closed)⟩
noncomputable def c1533M : Machine 4 := unpackMachine4 15116873217
noncomputable def c1533tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c10033433f00ffc000c10c3c00cf0000c03030003c03cf0
noncomputable def c1533tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc0f33000fc033f03338003303f34000e003380333
noncomputable def c1533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1533tl c1533tr
noncomputable def c1533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c1533t⟩
theorem c1533tl_closed : every (GhostNGram.checkLocal c1533M c1533S 2) c1533tl.values = true := by
  decide +kernel
theorem c1533tr_closed : every (GhostNGram.checkLocal c1533M c1533S 2) c1533tr.values = true := by
  decide +kernel
theorem c1533t_closed : every (GhostNGram.checkLocal c1533M c1533S 2) c1533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1533tl c1533tr (by decide +kernel) c1533tl_closed c1533tr_closed
noncomputable def c1533 : VerifiedNonhalting4 := ⟨c1533M,
  GhostNGram.check_neverHalts c1533M c1533S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1533t_closed)⟩
noncomputable def c1534M : Machine 4 := unpackMachine4 15117057217
noncomputable def c1534tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f070c10f073c1c3c3c0100c0c3003c00c1
noncomputable def c1534tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f033b0ce00cf00230f40fdc3f400e
noncomputable def c1534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1534tl c1534tr
noncomputable def c1534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1534t⟩
theorem c1534tl_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534tl.values = true := by
  decide +kernel
theorem c1534tr_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534tr.values = true := by
  decide +kernel
theorem c1534t_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1534tl c1534tr (by decide +kernel) c1534tl_closed c1534tr_closed
noncomputable def c1534 : VerifiedNonhalting4 := ⟨c1534M,
  GhostNGram.check_neverHalts c1534M c1534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1534t_closed)⟩
noncomputable def c1535M : Machine 4 := unpackMachine4 15117217217
noncomputable def c1535tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c13f040c1c3043c1c3c000100c0c3003c3c01
noncomputable def c1535tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0cec338033000b00230f40fdc3f400e
noncomputable def c1535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1535tl c1535tr
noncomputable def c1535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1535t⟩
theorem c1535tl_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535tl.values = true := by
  decide +kernel
theorem c1535tr_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535tr.values = true := by
  decide +kernel
theorem c1535t_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1535tl c1535tr (by decide +kernel) c1535tl_closed c1535tr_closed
noncomputable def c1535 : VerifiedNonhalting4 := ⟨c1535M,
  GhostNGram.check_neverHalts c1535M c1535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1535t_closed)⟩
noncomputable def c1536M : Machine 4 := unpackMachine4 15117377217
noncomputable def c1536tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f070c10f073c1c3c3c0100c0c3003c00c1
noncomputable def c1536tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0cec338033000b00230f40fdc3f400e
noncomputable def c1536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1536tl c1536tr
noncomputable def c1536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1536t⟩
theorem c1536tl_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536tl.values = true := by
  decide +kernel
theorem c1536tr_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536tr.values = true := by
  decide +kernel
theorem c1536t_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1536tl c1536tr (by decide +kernel) c1536tl_closed c1536tr_closed
noncomputable def c1536 : VerifiedNonhalting4 := ⟨c1536M,
  GhostNGram.check_neverHalts c1536M c1536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1536t_closed)⟩
noncomputable def c1537M : Machine 4 := unpackMachine4 15117537217
noncomputable def c1537tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f070c10f073c1c3c3c0100c0c3003c00c1
noncomputable def c1537tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f033b0ce00cf00230f40fdc3f400e
noncomputable def c1537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1537tl c1537tr
noncomputable def c1537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1537t⟩
theorem c1537tl_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537tl.values = true := by
  decide +kernel
theorem c1537tr_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537tr.values = true := by
  decide +kernel
theorem c1537t_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1537tl c1537tr (by decide +kernel) c1537tl_closed c1537tr_closed
noncomputable def c1537 : VerifiedNonhalting4 := ⟨c1537M,
  GhostNGram.check_neverHalts c1537M c1537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1537t_closed)⟩
noncomputable def c1538M : Machine 4 := unpackMachine4 15117857217
noncomputable def c1538tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f40c10f040f000c0c30f0c3c01
noncomputable def c1538tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0ce00cf00203f4cfdf3f400e
noncomputable def c1538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1538tl c1538tr
noncomputable def c1538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1538t⟩
theorem c1538tl_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538tl.values = true := by
  decide +kernel
theorem c1538tr_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538tr.values = true := by
  decide +kernel
theorem c1538t_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1538tl c1538tr (by decide +kernel) c1538tl_closed c1538tr_closed
noncomputable def c1538 : VerifiedNonhalting4 := ⟨c1538M,
  GhostNGram.check_neverHalts c1538M c1538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1538t_closed)⟩
noncomputable def c1539M : Machine 4 := unpackMachine4 15118017217
noncomputable def c1539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc03f00380fdc0080ce0f07c0103040f000c0c303004c3d
noncomputable def c1539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1539t⟩
theorem c1539t_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539t.values = true := by
  decide +kernel
noncomputable def c1539 : VerifiedNonhalting4 := ⟨c1539M,
  GhostNGram.check_neverHalts c1539M c1539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1539t_closed)⟩
noncomputable def c1540M : Machine 4 := unpackMachine4 15118177217
noncomputable def c1540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f7c3d0f04c3d03f7cf0f0040f000c0c3033c00c1
noncomputable def c1540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cc03ff0380ce00cfc02003b0023ff7ffd3008c0e
noncomputable def c1540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1540tl c1540tr
noncomputable def c1540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1540t⟩
theorem c1540tl_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540tl.values = true := by
  decide +kernel
theorem c1540tr_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540tr.values = true := by
  decide +kernel
theorem c1540t_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1540tl c1540tr (by decide +kernel) c1540tl_closed c1540tr_closed
noncomputable def c1540 : VerifiedNonhalting4 := ⟨c1540M,
  GhostNGram.check_neverHalts c1540M c1540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1540t_closed)⟩
noncomputable def c1541M : Machine 4 := unpackMachine4 15118657217
noncomputable def c1541tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f070c10f073c1c3c3c0100c0c3003c00c1
noncomputable def c1541tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f033b0ce00cf03230f40fdc3f400e
noncomputable def c1541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1541tl c1541tr
noncomputable def c1541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1541t⟩
theorem c1541tl_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541tl.values = true := by
  decide +kernel
theorem c1541tr_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541tr.values = true := by
  decide +kernel
theorem c1541t_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1541tl c1541tr (by decide +kernel) c1541tl_closed c1541tr_closed
noncomputable def c1541 : VerifiedNonhalting4 := ⟨c1541M,
  GhostNGram.check_neverHalts c1541M c1541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1541t_closed)⟩
noncomputable def c1542M : Machine 4 := unpackMachine4 15118817217
noncomputable def c1542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf040c1c3043c1c3c0c0100c0c3003c3c01
noncomputable def c1542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0cec338033c3f7032ff04c3d03f400e
noncomputable def c1542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1542tl c1542tr
noncomputable def c1542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1542t⟩
theorem c1542tl_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542tl.values = true := by
  decide +kernel
theorem c1542tr_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542tr.values = true := by
  decide +kernel
theorem c1542t_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1542tl c1542tr (by decide +kernel) c1542tl_closed c1542tr_closed
noncomputable def c1542 : VerifiedNonhalting4 := ⟨c1542M,
  GhostNGram.check_neverHalts c1542M c1542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1542t_closed)⟩
noncomputable def c1543M : Machine 4 := unpackMachine4 15118977217
noncomputable def c1543tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc1ff070c10f073c1c3c3c0100c0c3003c00c1
noncomputable def c1543tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0cec33803330cbc3203f70fdc0c800e
noncomputable def c1543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1543tl c1543tr
noncomputable def c1543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1543t⟩
theorem c1543tl_closed : every (GhostNGram.checkLocal c1543M c1543S 1) c1543tl.values = true := by
  decide +kernel
theorem c1543tr_closed : every (GhostNGram.checkLocal c1543M c1543S 1) c1543tr.values = true := by
  decide +kernel
theorem c1543t_closed : every (GhostNGram.checkLocal c1543M c1543S 1) c1543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1543tl c1543tr (by decide +kernel) c1543tl_closed c1543tr_closed
noncomputable def c1543 : VerifiedNonhalting4 := ⟨c1543M,
  GhostNGram.check_neverHalts c1543M c1543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1543t_closed)⟩
noncomputable def c1544M : Machine 4 := unpackMachine4 15119457217
noncomputable def c1544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f40c10f04c3d33c3cf000c0c3003c3c01
noncomputable def c1544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e03380333ff7ffd33f7cfd0ff7032
noncomputable def c1544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1544tl c1544tr
noncomputable def c1544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1544t⟩
theorem c1544tl_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544tl.values = true := by
  decide +kernel
theorem c1544tr_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544tr.values = true := by
  decide +kernel
theorem c1544t_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1544tl c1544tr (by decide +kernel) c1544tl_closed c1544tr_closed
noncomputable def c1544 : VerifiedNonhalting4 := ⟨c1544M,
  GhostNGram.check_neverHalts c1544M c1544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1544t_closed)⟩
noncomputable def c1545M : Machine 4 := unpackMachine4 15119617217
noncomputable def c1545tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf070c13307cc1c3c3c0100c0c3003c00c1
noncomputable def c1545tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300ff00e033b0cec3f7032ff04c3d03f400e
noncomputable def c1545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1545tl c1545tr
noncomputable def c1545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1545t⟩
theorem c1545tl_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545tl.values = true := by
  decide +kernel
theorem c1545tr_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545tr.values = true := by
  decide +kernel
theorem c1545t_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1545tl c1545tr (by decide +kernel) c1545tl_closed c1545tr_closed
noncomputable def c1545 : VerifiedNonhalting4 := ⟨c1545M,
  GhostNGram.check_neverHalts c1545M c1545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1545t_closed)⟩
noncomputable def c1546M : Machine 4 := unpackMachine4 15116905217
noncomputable def c1546tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc103f70c10f073c1c3c0cf000c0c3003c00c1
noncomputable def c1546tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0fccce00cf03330380ce0ff73fd003b0ce
noncomputable def c1546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1546tl c1546tr
noncomputable def c1546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1546t⟩
theorem c1546tl_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546tl.values = true := by
  decide +kernel
theorem c1546tr_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546tr.values = true := by
  decide +kernel
theorem c1546t_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1546tl c1546tr (by decide +kernel) c1546tl_closed c1546tr_closed
noncomputable def c1546 : VerifiedNonhalting4 := ⟨c1546M,
  GhostNGram.check_neverHalts c1546M c1546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1546t_closed)⟩
noncomputable def c1547M : Machine 4 := unpackMachine4 15116913217
noncomputable def c1547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f00fcc3f033bcfd003803303f40c10f07c3000c0c3003c0cfd
noncomputable def c1547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1547t⟩
theorem c1547t_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547t.values = true := by
  decide +kernel
noncomputable def c1547 : VerifiedNonhalting4 := ⟨c1547M,
  GhostNGram.check_neverHalts c1547M c1547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1547t_closed)⟩
noncomputable def c1548M : Machine 4 := unpackMachine4 15116937217
noncomputable def c1548t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e033803303043c100c0c3003c00fd
noncomputable def c1548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1548t⟩
theorem c1548t_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548t.values = true := by
  decide +kernel
noncomputable def c1548 : VerifiedNonhalting4 := ⟨c1548M,
  GhostNGram.check_neverHalts c1548M c1548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1548t_closed)⟩
noncomputable def c1549M : Machine 4 := unpackMachine4 15117265217
noncomputable def c1549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fc3c200380ce03043c100c0c3003c00fd
noncomputable def c1549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1549t⟩
theorem c1549t_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549t.values = true := by
  decide +kernel
noncomputable def c1549 : VerifiedNonhalting4 := ⟨c1549M,
  GhostNGram.check_neverHalts c1549M c1549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1549t_closed)⟩
noncomputable def c1550M : Machine 4 := unpackMachine4 15117425217
noncomputable def c1550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fc3c200380ce03043c100c0c3003c00fd
noncomputable def c1550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1550t⟩
theorem c1550t_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550t.values = true := by
  decide +kernel
noncomputable def c1550 : VerifiedNonhalting4 := ⟨c1550M,
  GhostNGram.check_neverHalts c1550M c1550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1550t_closed)⟩
noncomputable def c1551M : Machine 4 := unpackMachine4 15118065217
noncomputable def c1551t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc003f00f08000e0033800c100f0400f0000c0303003c0400fd
noncomputable def c1551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c1551t⟩
theorem c1551t_closed : every (GhostNGram.checkLocal c1551M c1551S 2) c1551t.values = true := by
  decide +kernel
noncomputable def c1551 : VerifiedNonhalting4 := ⟨c1551M,
  GhostNGram.check_neverHalts c1551M c1551S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1551t_closed)⟩
noncomputable def c1552M : Machine 4 := unpackMachine4 15118225217
noncomputable def c1552tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff40002003f400c100f040cfd0cfc000f0033c03c30000c030300fcc03ff0
noncomputable def c1552tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3f03cfc0f33000cc0c33000fc0c0e003380fc203c0803c2000380cce
noncomputable def c1552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3074) c1552tl c1552tr
noncomputable def c1552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 1 3 2 0x0), c1552t⟩
theorem c1552tl_closed : every (GhostNGram.checkLocal c1552M c1552S 2) c1552tl.values = true := by
  decide +kernel
theorem c1552tr_closed : every (GhostNGram.checkLocal c1552M c1552S 2) c1552tr.values = true := by
  decide +kernel
theorem c1552t_closed : every (GhostNGram.checkLocal c1552M c1552S 2) c1552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3074) c1552tl c1552tr (by decide +kernel) c1552tl_closed c1552tr_closed
noncomputable def c1552 : VerifiedNonhalting4 := ⟨c1552M,
  GhostNGram.check_neverHalts c1552M c1552S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1552t_closed)⟩
noncomputable def c1553M : Machine 4 := unpackMachine4 15118385217
noncomputable def c1553tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfd0ffc000c100f040cf0000c03030003c033f0
noncomputable def c1553tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f000cc0f33000fc00ce00f080fc2000380cce
noncomputable def c1553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c1553tl c1553tr
noncomputable def c1553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 1 3 2 0x0), c1553t⟩
theorem c1553tl_closed : every (GhostNGram.checkLocal c1553M c1553S 2) c1553tl.values = true := by
  decide +kernel
theorem c1553tr_closed : every (GhostNGram.checkLocal c1553M c1553S 2) c1553tr.values = true := by
  decide +kernel
theorem c1553t_closed : every (GhostNGram.checkLocal c1553M c1553S 2) c1553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c1553tl c1553tr (by decide +kernel) c1553tl_closed c1553tr_closed
noncomputable def c1553 : VerifiedNonhalting4 := ⟨c1553M,
  GhostNGram.check_neverHalts c1553M c1553S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1553t_closed)⟩
noncomputable def c1554M : Machine 4 := unpackMachine4 15119025217
noncomputable def c1554tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdcf04fc1ff040c1c3040f000c0c30c3c03c1
noncomputable def c1554tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0fcccef33803300380cecfc8ff2ffcb0ce
noncomputable def c1554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1554tl c1554tr
noncomputable def c1554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1554t⟩
theorem c1554tl_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554tl.values = true := by
  decide +kernel
theorem c1554tr_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554tr.values = true := by
  decide +kernel
theorem c1554t_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1554tl c1554tr (by decide +kernel) c1554tl_closed c1554tr_closed
noncomputable def c1554 : VerifiedNonhalting4 := ⟨c1554M,
  GhostNGram.check_neverHalts c1554M c1554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1554t_closed)⟩
noncomputable def c1555M : Machine 4 := unpackMachine4 15119825217
noncomputable def c1555t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc003f03fc8000e0033803c1003f400f0000c030300030403f2
noncomputable def c1555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c1555t⟩
theorem c1555t_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555t.values = true := by
  decide +kernel
noncomputable def c1555 : VerifiedNonhalting4 := ⟨c1555M,
  GhostNGram.check_neverHalts c1555M c1555S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1555t_closed)⟩
noncomputable def c1556M : Machine 4 := unpackMachine4 15116953257
noncomputable def c1556tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1029d0005526c00428024d79d0001055b357280000038593d01029d0002526c0001096cd5ca0001025b357280000000000c01029d000003000001000075ca0000455b35728
noncomputable def c1556tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x429e00025b3540a7800096cd400000075d01100001b3574044a75200001525000000003100400008593c40100428054d79d0040a01535e7410a7400034a10a7520000090d
noncomputable def c1556tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 4441005842036) c1556tll c1556tlr
noncomputable def c1556trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x10a00000703010280000747c00100001ca5e0004096cd2978001055b34a5e01028000385d4000400000a0e40a7800156cd400006cd5d04129d480000555400040e164a3e
noncomputable def c1556trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x10a0156cd7b01028055b35ec010a00385d6700428025b35ec040a0096cd7b40a740009352c429d00054d4b01028025b74dc040a0156dd3710a740009352d029d00054d4b
noncomputable def c1556tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 68723169579) c1556trl c1556trr
noncomputable def c1556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 73246372617013) c1556tl c1556tr
noncomputable def c1556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 6 0xe10156c025b0e164001555b3496cd0002400070000c0000), (unpackWindows 7 3 6 0x1029d10a74001001028010a000100000), c1556t⟩
theorem c1556tll_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556tll.values = true := by
  decide +kernel
theorem c1556tlr_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556tlr.values = true := by
  decide +kernel
theorem c1556tl_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 4441005842036) c1556tll c1556tlr (by decide +kernel) c1556tll_closed c1556tlr_closed
theorem c1556trl_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556trl.values = true := by
  decide +kernel
theorem c1556trr_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556trr.values = true := by
  decide +kernel
theorem c1556tr_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 68723169579) c1556trl c1556trr (by decide +kernel) c1556trl_closed c1556trr_closed
theorem c1556t_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 73246372617013) c1556tl c1556tr (by decide +kernel) c1556tl_closed c1556tr_closed
noncomputable def c1556 : VerifiedNonhalting4 := ⟨c1556M,
  GhostNGram.check_neverHalts c1556M c1556S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1556t_closed)⟩
noncomputable def c1557M : Machine 4 := unpackMachine4 15116953277
noncomputable def c1557tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x88c800396c2232fddd72248cbf775c82232bddd72248c8f777b000003dddf0248caf775c84664001ea800003f777900008001ea8208c80001800000000060188c80001800000bddde4088c8f777b0
noncomputable def c1557tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xcc91bbaf7940446eefde50410000f79648c80f5649cb10000f7940446eebde5000003d604400000032010001bbbc80488ceeef96c2233bbae5b248ceeeb96c9233bbbe5b088c80f5649
noncomputable def c1557tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2511616358764) c1557tll c1557tlr
noncomputable def c1557trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x20001d15804400003834664fddd0f91992f7743e0008fddd0f9196000745646643ddd0f91993f7742e00083ddd0f91990f7742e00080001039199000040e4664bddd0b80022f7743e
noncomputable def c1557trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x11177ef37f3245dfbcdf011175ef37c044007bcdfcc9001ef37f3245d7bcdf000977eee8c0025d7bba3466575eee8d196007bba3cb10000327c1040000c9f002001eee8d1995dfbba3
noncomputable def c1557tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3514356990851) c1557trl c1557trr
noncomputable def c1557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3514473315813) c1557tl c1557tr
noncomputable def c1557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x177eeebd807b7eeebddc7bbeeefddd6001c0018000), (unpackWindows 11 3 5 0x1246488ca33200208cb33240208cb1002200020000), c1557t⟩
theorem c1557tll_closed : every (GhostNGram.checkLocal c1557M c1557S 2) c1557tll.values = true := by
  decide +kernel
theorem c1557tlr_closed : every (GhostNGram.checkLocal c1557M c1557S 2) c1557tlr.values = true := by
  decide +kernel
theorem c1557tl_closed : every (GhostNGram.checkLocal c1557M c1557S 2) c1557tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2511616358764) c1557tll c1557tlr (by decide +kernel) c1557tll_closed c1557tlr_closed
theorem c1557trl_closed : every (GhostNGram.checkLocal c1557M c1557S 2) c1557trl.values = true := by
  decide +kernel
theorem c1557trr_closed : every (GhostNGram.checkLocal c1557M c1557S 2) c1557trr.values = true := by
  decide +kernel
theorem c1557tr_closed : every (GhostNGram.checkLocal c1557M c1557S 2) c1557tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3514356990851) c1557trl c1557trr (by decide +kernel) c1557trl_closed c1557trr_closed
theorem c1557t_closed : every (GhostNGram.checkLocal c1557M c1557S 2) c1557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3514473315813) c1557tl c1557tr (by decide +kernel) c1557tl_closed c1557tr_closed
noncomputable def c1557 : VerifiedNonhalting4 := ⟨c1557M,
  GhostNGram.check_neverHalts c1557M c1557S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1557t_closed)⟩
noncomputable def c1558M : Machine 4 := unpackMachine4 16396961217
noncomputable def c1558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc3380330038fc1c0080ce0f040c1c3070f000c00f030073c1
noncomputable def c1558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1558t⟩
theorem c1558t_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558t.values = true := by
  decide +kernel
noncomputable def c1558 : VerifiedNonhalting4 := ⟨c1558M,
  GhostNGram.check_neverHalts c1558M c1558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1558t_closed)⟩
noncomputable def c1559M : Machine 4 := unpackMachine4 16397121217
noncomputable def c1559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040c1c30400100c00f0c3c0c01
noncomputable def c1559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0ce00cc00e3f04002c0080ce
noncomputable def c1559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1559tl c1559tr
noncomputable def c1559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1559t⟩
theorem c1559tl_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559tl.values = true := by
  decide +kernel
theorem c1559tr_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559tr.values = true := by
  decide +kernel
theorem c1559t_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1559tl c1559tr (by decide +kernel) c1559tl_closed c1559tr_closed
noncomputable def c1559 : VerifiedNonhalting4 := ⟨c1559M,
  GhostNGram.check_neverHalts c1559M c1559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1559t_closed)⟩
noncomputable def c1560M : Machine 4 := unpackMachine4 16397281217
noncomputable def c1560t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff0ce00cc00e000b002033b3c1c3043c1300403003c30f00304fc1
noncomputable def c1560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1560t⟩
theorem c1560t_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560t.values = true := by
  decide +kernel
noncomputable def c1560 : VerifiedNonhalting4 := ⟨c1560M,
  GhostNGram.check_neverHalts c1560M c1560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1560t_closed)⟩
noncomputable def c1561M : Machine 4 := unpackMachine4 16397441217
noncomputable def c1561t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc3380330038fc1c0080ce0f040c1c3070f000c00f030073c1
noncomputable def c1561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1561t⟩
theorem c1561t_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561t.values = true := by
  decide +kernel
noncomputable def c1561 : VerifiedNonhalting4 := ⟨c1561M,
  GhostNGram.check_neverHalts c1561M c1561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1561t_closed)⟩
noncomputable def c1562M : Machine 4 := unpackMachine4 16397825217
noncomputable def c1562tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c03c300ccc30c30000c03030030c0cc30
noncomputable def c1562tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0430010f004ccf0303c00cf0c33c0c3f0
noncomputable def c1562tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196848) c1562tlll c1562tllr
noncomputable def c1562tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0703c130f043cc1c0304c0c10c30403c1
noncomputable def c1562tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300080ccdc333400cd0c0343c0d0cc3700cd
noncomputable def c1562tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16321) c1562tlrl c1562tlrr
noncomputable def c1562tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1562tll c1562tlr
noncomputable def c1562trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30038000ec0038c0c200c0b030230c08ccc2
noncomputable def c1562trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3338c0ce0333800cec3038cc0e30c3b00ce
noncomputable def c1562trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3086) c1562trll c1562trlr
noncomputable def c1562trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03cc0333c0ccc0c3330f380033c00cf0c33
noncomputable def c1562trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33ff033fc03ff0c3f000ff003f030fc033f
noncomputable def c1562trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199923) c1562trrl c1562trrr
noncomputable def c1562tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52430) c1562trl c1562trr
noncomputable def c1562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52226) c1562tl c1562tr
noncomputable def c1562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0xccc00), c1562t⟩
theorem c1562tlll_closed : every (GhostNGram.checkLocal c1562M c1562S 2) c1562tlll.values = true := by
  decide +kernel
theorem c1562tllr_closed : every (GhostNGram.checkLocal c1562M c1562S 2) c1562tllr.values = true := by
  decide +kernel
theorem c1562tll_closed : every (GhostNGram.checkLocal c1562M c1562S 2) c1562tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196848) c1562tlll c1562tllr (by decide +kernel) c1562tlll_closed c1562tllr_closed
theorem c1562tlrl_closed : every (GhostNGram.checkLocal c1562M c1562S 2) c1562tlrl.values = true := by
  decide +kernel
theorem c1562tlrr_closed : every (GhostNGram.checkLocal c1562M c1562S 2) c1562tlrr.values = true := by
  decide +kernel
theorem c1562tlr_closed : every (GhostNGram.checkLocal c1562M c1562S 2) c1562tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16321) c1562tlrl c1562tlrr (by decide +kernel) c1562tlrl_closed c1562tlrr_closed
theorem c1562tl_closed : every (GhostNGram.checkLocal c1562M c1562S 2) c1562tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1562tll c1562tlr (by decide +kernel) c1562tll_closed c1562tlr_closed
theorem c1562trll_closed : every (GhostNGram.checkLocal c1562M c1562S 2) c1562trll.values = true := by
  decide +kernel
theorem c1562trlr_closed : every (GhostNGram.checkLocal c1562M c1562S 2) c1562trlr.values = true := by
  decide +kernel
theorem c1562trl_closed : every (GhostNGram.checkLocal c1562M c1562S 2) c1562trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3086) c1562trll c1562trlr (by decide +kernel) c1562trll_closed c1562trlr_closed
theorem c1562trrl_closed : every (GhostNGram.checkLocal c1562M c1562S 2) c1562trrl.values = true := by
  decide +kernel
theorem c1562trrr_closed : every (GhostNGram.checkLocal c1562M c1562S 2) c1562trrr.values = true := by
  decide +kernel
theorem c1562trr_closed : every (GhostNGram.checkLocal c1562M c1562S 2) c1562trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199923) c1562trrl c1562trrr (by decide +kernel) c1562trrl_closed c1562trrr_closed
theorem c1562tr_closed : every (GhostNGram.checkLocal c1562M c1562S 2) c1562tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52430) c1562trl c1562trr (by decide +kernel) c1562trl_closed c1562trr_closed
theorem c1562t_closed : every (GhostNGram.checkLocal c1562M c1562S 2) c1562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52226) c1562tl c1562tr (by decide +kernel) c1562tl_closed c1562tr_closed
noncomputable def c1562 : VerifiedNonhalting4 := ⟨c1562M,
  GhostNGram.check_neverHalts c1562M c1562S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1562t_closed)⟩
noncomputable def c1563M : Machine 4 := unpackMachine4 16397833217
noncomputable def c1563tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cf0c03c0c0f0033c03f30000c030300ccc000f0
noncomputable def c1563tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c10fc0400c1c030430010f3c0c3f033fc03301
noncomputable def c1563tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52464) c1563tlll c1563tllr
noncomputable def c1563tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcd0c034330d0fc3433c100f0703c130f043fc1
noncomputable def c1563tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc002c0f3433cd0ff343ccd0c3340ccdc333403cd
noncomputable def c1563tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196813) c1563tlrl c1563tlrr
noncomputable def c1563tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c1563tll c1563tlr
noncomputable def c1563trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300ce30c38cf0e00338000e33308c3c233f08c00e
noncomputable def c1563trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30333000cf003300cccc3ce0333b0cce33338cfce
noncomputable def c1563trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c1563trll c1563trlr
noncomputable def c1563trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003fc0fcf0ff3000ff00f303ccf0f3333ccf0cf3
noncomputable def c1563trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fffc03ff0cffc0ffc0f3fc30fc033fc0cff0f3f
noncomputable def c1563trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3135) c1563trrl c1563trrr
noncomputable def c1563tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49971) c1563trl c1563trr
noncomputable def c1563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49346) c1563tl c1563tr
noncomputable def c1563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xccc00), c1563t⟩
theorem c1563tlll_closed : every (GhostNGram.checkLocal c1563M c1563S 2) c1563tlll.values = true := by
  decide +kernel
theorem c1563tllr_closed : every (GhostNGram.checkLocal c1563M c1563S 2) c1563tllr.values = true := by
  decide +kernel
theorem c1563tll_closed : every (GhostNGram.checkLocal c1563M c1563S 2) c1563tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52464) c1563tlll c1563tllr (by decide +kernel) c1563tlll_closed c1563tllr_closed
theorem c1563tlrl_closed : every (GhostNGram.checkLocal c1563M c1563S 2) c1563tlrl.values = true := by
  decide +kernel
theorem c1563tlrr_closed : every (GhostNGram.checkLocal c1563M c1563S 2) c1563tlrr.values = true := by
  decide +kernel
theorem c1563tlr_closed : every (GhostNGram.checkLocal c1563M c1563S 2) c1563tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196813) c1563tlrl c1563tlrr (by decide +kernel) c1563tlrl_closed c1563tlrr_closed
theorem c1563tl_closed : every (GhostNGram.checkLocal c1563M c1563S 2) c1563tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c1563tll c1563tlr (by decide +kernel) c1563tll_closed c1563tlr_closed
theorem c1563trll_closed : every (GhostNGram.checkLocal c1563M c1563S 2) c1563trll.values = true := by
  decide +kernel
theorem c1563trlr_closed : every (GhostNGram.checkLocal c1563M c1563S 2) c1563trlr.values = true := by
  decide +kernel
theorem c1563trl_closed : every (GhostNGram.checkLocal c1563M c1563S 2) c1563trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c1563trll c1563trlr (by decide +kernel) c1563trll_closed c1563trlr_closed
theorem c1563trrl_closed : every (GhostNGram.checkLocal c1563M c1563S 2) c1563trrl.values = true := by
  decide +kernel
theorem c1563trrr_closed : every (GhostNGram.checkLocal c1563M c1563S 2) c1563trrr.values = true := by
  decide +kernel
theorem c1563trr_closed : every (GhostNGram.checkLocal c1563M c1563S 2) c1563trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3135) c1563trrl c1563trrr (by decide +kernel) c1563trrl_closed c1563trrr_closed
theorem c1563tr_closed : every (GhostNGram.checkLocal c1563M c1563S 2) c1563tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49971) c1563trl c1563trr (by decide +kernel) c1563trl_closed c1563trr_closed
theorem c1563t_closed : every (GhostNGram.checkLocal c1563M c1563S 2) c1563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49346) c1563tl c1563tr (by decide +kernel) c1563tl_closed c1563tr_closed
noncomputable def c1563 : VerifiedNonhalting4 := ⟨c1563M,
  GhostNGram.check_neverHalts c1563M c1563S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1563t_closed)⟩
noncomputable def c1564M : Machine 4 := unpackMachine4 16397865217
noncomputable def c1564tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f040fdc3043c1cf04cf030040f000c0c30c3c00c1
noncomputable def c1564tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03f3338033c0ccc0e033b0020ff73fd003b0ce
noncomputable def c1564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1564tl c1564tr
noncomputable def c1564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1564t⟩
theorem c1564tl_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564tl.values = true := by
  decide +kernel
theorem c1564tr_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564tr.values = true := by
  decide +kernel
theorem c1564t_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1564tl c1564tr (by decide +kernel) c1564tl_closed c1564tr_closed
noncomputable def c1564 : VerifiedNonhalting4 := ⟨c1564M,
  GhostNGram.check_neverHalts c1564M c1564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1564t_closed)⟩
noncomputable def c1565M : Machine 4 := unpackMachine4 16397873217
noncomputable def c1565tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdf0040c10f040f000c0c30f0c0c01
noncomputable def c1565tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fc0cef3f70020038033
noncomputable def c1565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1565tl c1565tr
noncomputable def c1565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1565t⟩
theorem c1565tl_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565tl.values = true := by
  decide +kernel
theorem c1565tr_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565tr.values = true := by
  decide +kernel
theorem c1565t_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1565tl c1565tr (by decide +kernel) c1565tl_closed c1565tr_closed
noncomputable def c1565 : VerifiedNonhalting4 := ⟨c1565M,
  GhostNGram.check_neverHalts c1565M c1565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1565t_closed)⟩
noncomputable def c1566M : Machine 4 := unpackMachine4 16397905217
noncomputable def c1566tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3f433fd0c0f403c103f0400fd003040ff00c0040f30000c03030003c00cc1
noncomputable def c1566tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffc0fff000fc03f303fcc00ff03f3800ce00f38000e3000803c203c380033
noncomputable def c1566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c1566tl c1566tr
noncomputable def c1566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 2 3 2 0xc0), c1566t⟩
theorem c1566tl_closed : every (GhostNGram.checkLocal c1566M c1566S 2) c1566tl.values = true := by
  decide +kernel
theorem c1566tr_closed : every (GhostNGram.checkLocal c1566M c1566S 2) c1566tr.values = true := by
  decide +kernel
theorem c1566t_closed : every (GhostNGram.checkLocal c1566M c1566S 2) c1566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c1566tl c1566tr (by decide +kernel) c1566tl_closed c1566tr_closed
noncomputable def c1566 : VerifiedNonhalting4 := ⟨c1566M,
  GhostNGram.check_neverHalts c1566M c1566S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1566t_closed)⟩
noncomputable def c1567M : Machine 4 := unpackMachine4 16397913217
noncomputable def c1567tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f43c130f40fd0fc0c0100c0c3003c00c1
noncomputable def c1567tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0fcc03f03fc3cec00800e0338033
noncomputable def c1567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1567tl c1567tr
noncomputable def c1567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1567t⟩
theorem c1567tl_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567tl.values = true := by
  decide +kernel
theorem c1567tr_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567tr.values = true := by
  decide +kernel
theorem c1567t_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1567tl c1567tr (by decide +kernel) c1567tl_closed c1567tr_closed
noncomputable def c1567 : VerifiedNonhalting4 := ⟨c1567M,
  GhostNGram.check_neverHalts c1567M c1567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1567t_closed)⟩
noncomputable def c1568M : Machine 4 := unpackMachine4 16397921217
noncomputable def c1568t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e033803303043c100c00f03007002
noncomputable def c1568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1568t⟩
theorem c1568t_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568t.values = true := by
  decide +kernel
noncomputable def c1568 : VerifiedNonhalting4 := ⟨c1568M,
  GhostNGram.check_neverHalts c1568M c1568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1568t_closed)⟩
noncomputable def c1569M : Machine 4 := unpackMachine4 16398081217
noncomputable def c1569t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fcc0200380ce03043c100c00f03007002
noncomputable def c1569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1569t⟩
theorem c1569t_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569t.values = true := by
  decide +kernel
noncomputable def c1569 : VerifiedNonhalting4 := ⟨c1569M,
  GhostNGram.check_neverHalts c1569M c1569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1569t_closed)⟩
noncomputable def c1570M : Machine 4 := unpackMachine4 16398241237
noncomputable def c1570t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3300fc0cec00800e00ccc01030400c00c00f003303c1
noncomputable def c1570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1570t⟩
theorem c1570t_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570t.values = true := by
  decide +kernel
noncomputable def c1570 : VerifiedNonhalting4 := ⟨c1570M,
  GhostNGram.check_neverHalts c1570M c1570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1570t_closed)⟩
noncomputable def c1571M : Machine 4 := unpackMachine4 16398241277
noncomputable def c1571t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc03f00380ce00cc0c10f040cc00c00f03007002
noncomputable def c1571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1571t⟩
theorem c1571t_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571t.values = true := by
  decide +kernel
noncomputable def c1571 : VerifiedNonhalting4 := ⟨c1571M,
  GhostNGram.check_neverHalts c1571M c1571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1571t_closed)⟩
noncomputable def c1572M : Machine 4 := unpackMachine4 16398241297
noncomputable def c1572t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc03f00380ce00cc0c10f040cc00c00f03007002
noncomputable def c1572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1572t⟩
theorem c1572t_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572t.values = true := by
  decide +kernel
noncomputable def c1572 : VerifiedNonhalting4 := ⟨c1572M,
  GhostNGram.check_neverHalts c1572M c1572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1572t_closed)⟩
noncomputable def c1573M : Machine 4 := unpackMachine4 16398241377
noncomputable def c1573tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x72b200008040454591d640395164759004500d1d64000000006000006ad118000080026aa00e500d1d64
noncomputable def c1573tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x868eaca8002000050e0009ab454388acb23a9590001688c804000013571122b268ea5655920000302
noncomputable def c1573tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c1573tll c1573tlr
noncomputable def c1573tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x72b2c8b232dcac9a2c8cb22b2c8b232c0454756cc70394000329c00047568bb22b268b232dcac80068930114000120c8ac8006893566403459a8002323ab2a001cc8eaca80070009556566516459a80004756893
noncomputable def c1573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1906551594) c1573tl c1573tr
noncomputable def c1573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xc8e8d1d4756d5a31644068b22c345800240030000), (unpackWindows 7 3 5 0xe5648ac800e039402280020000), c1573t⟩
theorem c1573tll_closed : every (GhostNGram.checkLocal c1573M c1573S 2) c1573tll.values = true := by
  decide +kernel
theorem c1573tlr_closed : every (GhostNGram.checkLocal c1573M c1573S 2) c1573tlr.values = true := by
  decide +kernel
theorem c1573tl_closed : every (GhostNGram.checkLocal c1573M c1573S 2) c1573tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c1573tll c1573tlr (by decide +kernel) c1573tll_closed c1573tlr_closed
theorem c1573tr_closed : every (GhostNGram.checkLocal c1573M c1573S 2) c1573tr.values = true := by
  decide +kernel
theorem c1573t_closed : every (GhostNGram.checkLocal c1573M c1573S 2) c1573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1906551594) c1573tl c1573tr (by decide +kernel) c1573tl_closed c1573tr_closed
noncomputable def c1573 : VerifiedNonhalting4 := ⟨c1573M,
  GhostNGram.check_neverHalts c1573M c1573S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1573t_closed)⟩
noncomputable def c1574M : Machine 4 := unpackMachine4 16398241497
noncomputable def c1574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c13007c010304cfc00c00f003f3cfc
noncomputable def c1574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcc3300380ce00cfc33
noncomputable def c1574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1574tl c1574tr
noncomputable def c1574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1574t⟩
theorem c1574tl_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574tl.values = true := by
  decide +kernel
theorem c1574tr_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574tr.values = true := by
  decide +kernel
theorem c1574t_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1574tl c1574tr (by decide +kernel) c1574tl_closed c1574tr_closed
noncomputable def c1574 : VerifiedNonhalting4 := ⟨c1574M,
  GhostNGram.check_neverHalts c1574M c1574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1574t_closed)⟩
noncomputable def c1575M : Machine 4 := unpackMachine4 16398241557
noncomputable def c1575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc03f00380ce00cc0c10f040fc00c00f03007002
noncomputable def c1575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1575t⟩
theorem c1575t_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575t.values = true := by
  decide +kernel
noncomputable def c1575 : VerifiedNonhalting4 := ⟨c1575M,
  GhostNGram.check_neverHalts c1575M c1575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1575t_closed)⟩
noncomputable def c1576M : Machine 4 := unpackMachine4 16398241577
noncomputable def c1576tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc8040005a232010395bb477933266ed1de472b200008040e500d1de4cc9803477900020009aa8000000006000006ed1180011403477900456ed1de4
noncomputable def c1576tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x21a3bb2a001c68eeca99990000302000800014380026ed150e22b368ee5664ccda3b959933200024648ac9a3b959933268ee5655920000302
noncomputable def c1576tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1267473) c1576tll c1576tlr
noncomputable def c1576trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x19996ed166e0114000120d59900d166e666403459b95996ed166e566568eecc99995a3bb32001d68eeca95991a3bb32666468eecc80070009556
noncomputable def c1576trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1cacc7768cb93331dda32f3264776cc79332001a32c8acc7768cb00011dda2ef3260006cc772b2001a24c00047768930394000329c0454776cc7
noncomputable def c1576tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 596060956819) c1576trl c1576trr
noncomputable def c1576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 631487274) c1576tl c1576tr
noncomputable def c1576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xb47668ee3bb6ed101a200240030000), (unpackWindows 11 3 5 0x12665cac91596664acc8007664c039402280020000), c1576t⟩
theorem c1576tll_closed : every (GhostNGram.checkLocal c1576M c1576S 2) c1576tll.values = true := by
  decide +kernel
theorem c1576tlr_closed : every (GhostNGram.checkLocal c1576M c1576S 2) c1576tlr.values = true := by
  decide +kernel
theorem c1576tl_closed : every (GhostNGram.checkLocal c1576M c1576S 2) c1576tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1267473) c1576tll c1576tlr (by decide +kernel) c1576tll_closed c1576tlr_closed
theorem c1576trl_closed : every (GhostNGram.checkLocal c1576M c1576S 2) c1576trl.values = true := by
  decide +kernel
theorem c1576trr_closed : every (GhostNGram.checkLocal c1576M c1576S 2) c1576trr.values = true := by
  decide +kernel
theorem c1576tr_closed : every (GhostNGram.checkLocal c1576M c1576S 2) c1576tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 596060956819) c1576trl c1576trr (by decide +kernel) c1576trl_closed c1576trr_closed
theorem c1576t_closed : every (GhostNGram.checkLocal c1576M c1576S 2) c1576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 631487274) c1576tl c1576tr (by decide +kernel) c1576tl_closed c1576tr_closed
noncomputable def c1576 : VerifiedNonhalting4 := ⟨c1576M,
  GhostNGram.check_neverHalts c1576M c1576S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1576t_closed)⟩
noncomputable def c1577M : Machine 4 := unpackMachine4 16398577217
noncomputable def c1577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf040c1c3043c1c3c000100c0c3003c0c01
noncomputable def c1577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0cec33803300cb03200340cdc33400e
noncomputable def c1577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1577tl c1577tr
noncomputable def c1577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1577t⟩
theorem c1577tl_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577tl.values = true := by
  decide +kernel
theorem c1577tr_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577tr.values = true := by
  decide +kernel
theorem c1577t_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1577tl c1577tr (by decide +kernel) c1577tl_closed c1577tr_closed
noncomputable def c1577 : VerifiedNonhalting4 := ⟨c1577M,
  GhostNGram.check_neverHalts c1577M c1577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1577t_closed)⟩
noncomputable def c1578M : Machine 4 := unpackMachine4 16398585217
noncomputable def c1578tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f070f000c0c3003c0c01
noncomputable def c1578tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0ce00cc00e03370cdc0c80ce
noncomputable def c1578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1578tl c1578tr
noncomputable def c1578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1578t⟩
theorem c1578tl_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578tl.values = true := by
  decide +kernel
theorem c1578tr_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578tr.values = true := by
  decide +kernel
theorem c1578t_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1578tl c1578tr (by decide +kernel) c1578tl_closed c1578tr_closed
noncomputable def c1578 : VerifiedNonhalting4 := ⟨c1578M,
  GhostNGram.check_neverHalts c1578M c1578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1578t_closed)⟩
noncomputable def c1579M : Machine 4 := unpackMachine4 16398593217
noncomputable def c1579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f070f000c0c3003c0c01
noncomputable def c1579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0ce00cc00e03370cdc0c80ce
noncomputable def c1579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1579tl c1579tr
noncomputable def c1579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1579t⟩
theorem c1579tl_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579tl.values = true := by
  decide +kernel
theorem c1579tr_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579tr.values = true := by
  decide +kernel
theorem c1579t_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1579tl c1579tr (by decide +kernel) c1579tl_closed c1579tr_closed
noncomputable def c1579 : VerifiedNonhalting4 := ⟨c1579M,
  GhostNGram.check_neverHalts c1579M c1579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1579t_closed)⟩
noncomputable def c1580M : Machine 4 := unpackMachine4 16398625217
noncomputable def c1580tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc03f0cfc0ff0c3c0cf000c0c3003c3cf0
noncomputable def c1580tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd30340cdc3373c103070c10f04fc1
noncomputable def c1580tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c1580tll c1580tlr
noncomputable def c1580trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3800ec03830e0ccb332cf34fcdc0c8f32
noncomputable def c1580trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0fcc03f03fc033c3383cecf380f3
noncomputable def c1580tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1580trl c1580trr
noncomputable def c1580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1580tl c1580tr
noncomputable def c1580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1580t⟩
theorem c1580tll_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580tll.values = true := by
  decide +kernel
theorem c1580tlr_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580tlr.values = true := by
  decide +kernel
theorem c1580tl_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c1580tll c1580tlr (by decide +kernel) c1580tll_closed c1580tlr_closed
theorem c1580trl_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580trl.values = true := by
  decide +kernel
theorem c1580trr_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580trr.values = true := by
  decide +kernel
theorem c1580tr_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1580trl c1580trr (by decide +kernel) c1580trl_closed c1580trr_closed
theorem c1580t_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1580tl c1580tr (by decide +kernel) c1580tl_closed c1580tr_closed
noncomputable def c1580 : VerifiedNonhalting4 := ⟨c1580M,
  GhostNGram.check_neverHalts c1580M c1580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1580t_closed)⟩
noncomputable def c1581M : Machine 4 := unpackMachine4 16398657217
noncomputable def c1581tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf040c1c3043c1c3c0c0100c0c3003c3c01
noncomputable def c1581tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0cec338033c3f7032ff04c3d03f400e
noncomputable def c1581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1581tl c1581tr
noncomputable def c1581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1581t⟩
theorem c1581tl_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581tl.values = true := by
  decide +kernel
theorem c1581tr_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581tr.values = true := by
  decide +kernel
theorem c1581t_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1581tl c1581tr (by decide +kernel) c1581tl_closed c1581tr_closed
noncomputable def c1581 : VerifiedNonhalting4 := ⟨c1581M,
  GhostNGram.check_neverHalts c1581M c1581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1581t_closed)⟩
noncomputable def c1582M : Machine 4 := unpackMachine4 16398665217
noncomputable def c1582tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f040fdc3043c1cf04cf030040f000c0c30c3c00c1
noncomputable def c1582tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03f3338033c0ccc0e033b0320ff73fd003b0ce
noncomputable def c1582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1582tl c1582tr
noncomputable def c1582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1582t⟩
theorem c1582tl_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582tl.values = true := by
  decide +kernel
theorem c1582tr_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582tr.values = true := by
  decide +kernel
theorem c1582t_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1582tl c1582tr (by decide +kernel) c1582tl_closed c1582tr_closed
noncomputable def c1582 : VerifiedNonhalting4 := ⟨c1582M,
  GhostNGram.check_neverHalts c1582M c1582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1582t_closed)⟩
noncomputable def c1583M : Machine 4 := unpackMachine4 16398673217
noncomputable def c1583tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf040c1c3043c1c3c0c0100c0c3003c3c01
noncomputable def c1583tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ff0ce00cc03fc0c800eff040fdc3f40ce
noncomputable def c1583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1583tl c1583tr
noncomputable def c1583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1583t⟩
theorem c1583tl_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583tl.values = true := by
  decide +kernel
theorem c1583tr_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583tr.values = true := by
  decide +kernel
theorem c1583t_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1583tl c1583tr (by decide +kernel) c1583tl_closed c1583tr_closed
noncomputable def c1583 : VerifiedNonhalting4 := ⟨c1583M,
  GhostNGram.check_neverHalts c1583M c1583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1583t_closed)⟩
noncomputable def c1584M : Machine 4 := unpackMachine4 16398697217
noncomputable def c1584tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f070f000c0c3003c0c01
noncomputable def c1584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0ce00cc00e03f70fdc0c80ce
noncomputable def c1584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1584tl c1584tr
noncomputable def c1584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1584t⟩
theorem c1584tl_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584tl.values = true := by
  decide +kernel
theorem c1584tr_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584tr.values = true := by
  decide +kernel
theorem c1584t_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1584tl c1584tr (by decide +kernel) c1584tl_closed c1584tr_closed
noncomputable def c1584 : VerifiedNonhalting4 := ⟨c1584M,
  GhostNGram.check_neverHalts c1584M c1584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1584t_closed)⟩
noncomputable def c1585M : Machine 4 := unpackMachine4 16398721217
noncomputable def c1585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc3380330038fc1c0c80ce0f040c1c3070f000c00f030073c1
noncomputable def c1585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1585t⟩
theorem c1585t_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585t.values = true := by
  decide +kernel
noncomputable def c1585 : VerifiedNonhalting4 := ⟨c1585M,
  GhostNGram.check_neverHalts c1585M c1585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1585t_closed)⟩
noncomputable def c1586M : Machine 4 := unpackMachine4 16398881217
noncomputable def c1586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf04c0100c00f0c3c00c1
noncomputable def c1586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0ce00cc00ec0c8c32f0c80ce
noncomputable def c1586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1586tl c1586tr
noncomputable def c1586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1586t⟩
theorem c1586tl_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tl.values = true := by
  decide +kernel
theorem c1586tr_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tr.values = true := by
  decide +kernel
theorem c1586t_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1586tl c1586tr (by decide +kernel) c1586tl_closed c1586tr_closed
noncomputable def c1586 : VerifiedNonhalting4 := ⟨c1586M,
  GhostNGram.check_neverHalts c1586M c1586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1586t_closed)⟩
noncomputable def c1587M : Machine 4 := unpackMachine4 16399041237
noncomputable def c1587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c330c01030400c00c00f0c3c00cc
noncomputable def c1587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc33803330cc00ecf04fc1c0c80ce
noncomputable def c1587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1587tl c1587tr
noncomputable def c1587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1587t⟩
theorem c1587tl_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587tl.values = true := by
  decide +kernel
theorem c1587tr_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587tr.values = true := by
  decide +kernel
theorem c1587t_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1587tl c1587tr (by decide +kernel) c1587tl_closed c1587tr_closed
noncomputable def c1587 : VerifiedNonhalting4 := ⟨c1587M,
  GhostNGram.check_neverHalts c1587M c1587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1587t_closed)⟩
noncomputable def c1588M : Machine 4 := unpackMachine4 16399041277
noncomputable def c1588tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c130040c1c3040cc00c00f0c3c30cc
noncomputable def c1588tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc03330cc0ce3f07032003b0ce
noncomputable def c1588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1588tl c1588tr
noncomputable def c1588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1588t⟩
theorem c1588tl_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588tl.values = true := by
  decide +kernel
theorem c1588tr_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588tr.values = true := by
  decide +kernel
theorem c1588t_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1588tl c1588tr (by decide +kernel) c1588tl_closed c1588tr_closed
noncomputable def c1588 : VerifiedNonhalting4 := ⟨c1588M,
  GhostNGram.check_neverHalts c1588M c1588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1588t_closed)⟩
noncomputable def c1589M : Machine 4 := unpackMachine4 16399041297
noncomputable def c1589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c130040c1c3040cc00c00f0c3c30cc
noncomputable def c1589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc03330cc0ce3f07032003b0ce
noncomputable def c1589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1589tl c1589tr
noncomputable def c1589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1589t⟩
theorem c1589tl_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589tl.values = true := by
  decide +kernel
theorem c1589tr_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589tr.values = true := by
  decide +kernel
theorem c1589t_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1589tl c1589tr (by decide +kernel) c1589tl_closed c1589tr_closed
noncomputable def c1589 : VerifiedNonhalting4 := ⟨c1589M,
  GhostNGram.check_neverHalts c1589M c1589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1589t_closed)⟩
noncomputable def c1590M : Machine 4 := unpackMachine4 16399041357
noncomputable def c1590tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc1c304f010c07301fc070cc30070f000c00f00333c01
noncomputable def c1590tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30fc033033b0ce30cc0f2c3cbfc1cf04fc1c0c800e
noncomputable def c1590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1590tl c1590tr
noncomputable def c1590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1590t⟩
theorem c1590tl_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590tl.values = true := by
  decide +kernel
theorem c1590tr_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590tr.values = true := by
  decide +kernel
theorem c1590t_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1590tl c1590tr (by decide +kernel) c1590tl_closed c1590tr_closed
noncomputable def c1590 : VerifiedNonhalting4 := ⟨c1590M,
  GhostNGram.check_neverHalts c1590M c1590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1590t_closed)⟩
noncomputable def c1591M : Machine 4 := unpackMachine4 16399041497
noncomputable def c1591tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf07c0103070c103f30fc00c00f0c3c0c01
noncomputable def c1591tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc03330cc03f00380ce3f07fc1c0cb0ce
noncomputable def c1591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1591tl c1591tr
noncomputable def c1591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1591t⟩
theorem c1591tl_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591tl.values = true := by
  decide +kernel
theorem c1591tr_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591tr.values = true := by
  decide +kernel
theorem c1591t_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1591tl c1591tr (by decide +kernel) c1591tl_closed c1591tr_closed
noncomputable def c1591 : VerifiedNonhalting4 := ⟨c1591M,
  GhostNGram.check_neverHalts c1591M c1591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1591t_closed)⟩
noncomputable def c1592M : Machine 4 := unpackMachine4 16399041557
noncomputable def c1592tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c130040c1c3040fc00c00f0c3c30fc
noncomputable def c1592tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc03330cc0ce3f07032003b0ce
noncomputable def c1592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1592tl c1592tr
noncomputable def c1592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1592t⟩
theorem c1592tl_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tl.values = true := by
  decide +kernel
theorem c1592tr_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tr.values = true := by
  decide +kernel
theorem c1592t_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1592tl c1592tr (by decide +kernel) c1592tl_closed c1592tr_closed
noncomputable def c1592 : VerifiedNonhalting4 := ⟨c1592M,
  GhostNGram.check_neverHalts c1592M c1592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1592t_closed)⟩
noncomputable def c1593M : Machine 4 := unpackMachine4 16399425217
noncomputable def c1593tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf34c3c10cf0403c10030700c1c0f043cf0c33c0ccf00c3c00030003c300f0033c03001
noncomputable def c1593tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3cff003f03cfc0033c3338ccce000fcc0ce0033b00ce33cc8c03203ccb0f32000380cce
noncomputable def c1593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197581) c1593tl c1593tr
noncomputable def c1593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0xccc00), c1593t⟩
theorem c1593tl_closed : every (GhostNGram.checkLocal c1593M c1593S 2) c1593tl.values = true := by
  decide +kernel
theorem c1593tr_closed : every (GhostNGram.checkLocal c1593M c1593S 2) c1593tr.values = true := by
  decide +kernel
theorem c1593t_closed : every (GhostNGram.checkLocal c1593M c1593S 2) c1593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197581) c1593tl c1593tr (by decide +kernel) c1593tl_closed c1593tr_closed
noncomputable def c1593 : VerifiedNonhalting4 := ⟨c1593M,
  GhostNGram.check_neverHalts c1593M c1593S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1593t_closed)⟩
noncomputable def c1594M : Machine 4 := unpackMachine4 16399433217
noncomputable def c1594tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf34c3c10cf0403c10030700c1c0f043cf0c33c0ccf00c3c00030003c300f0033c03001
noncomputable def c1594tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3cff003f03cfccf3303ccf0f33000fcccce0333b0ccec0338c0320003800ce303380033
noncomputable def c1594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197581) c1594tl c1594tr
noncomputable def c1594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0xccc00), c1594t⟩
theorem c1594tl_closed : every (GhostNGram.checkLocal c1594M c1594S 2) c1594tl.values = true := by
  decide +kernel
theorem c1594tr_closed : every (GhostNGram.checkLocal c1594M c1594S 2) c1594tr.values = true := by
  decide +kernel
theorem c1594t_closed : every (GhostNGram.checkLocal c1594M c1594S 2) c1594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197581) c1594tl c1594tr (by decide +kernel) c1594tl_closed c1594tr_closed
noncomputable def c1594 : VerifiedNonhalting4 := ⟨c1594M,
  GhostNGram.check_neverHalts c1594M c1594S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1594t_closed)⟩
noncomputable def c1595M : Machine 4 := unpackMachine4 16399465217
noncomputable def c1595tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f070c10f073c133c0c0100c00f0c3c00c1
noncomputable def c1595tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f333803300fc0cecff7032003b0ce
noncomputable def c1595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1595tl c1595tr
noncomputable def c1595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1595t⟩
theorem c1595tl_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595tl.values = true := by
  decide +kernel
theorem c1595tr_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595tr.values = true := by
  decide +kernel
theorem c1595t_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1595tl c1595tr (by decide +kernel) c1595tl_closed c1595tr_closed
noncomputable def c1595 : VerifiedNonhalting4 := ⟨c1595M,
  GhostNGram.check_neverHalts c1595M c1595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1595t_closed)⟩
noncomputable def c1596M : Machine 4 := unpackMachine4 16399505217
noncomputable def c1596tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff43c130f4cfd0fc0c0100c00f033c00c1
noncomputable def c1596tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00cc03f03fc0cec0c83f200383ce
noncomputable def c1596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1596tl c1596tr
noncomputable def c1596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1596t⟩
theorem c1596tl_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tl.values = true := by
  decide +kernel
theorem c1596tr_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tr.values = true := by
  decide +kernel
theorem c1596t_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1596tl c1596tr (by decide +kernel) c1596tl_closed c1596tr_closed
noncomputable def c1596 : VerifiedNonhalting4 := ⟨c1596M,
  GhostNGram.check_neverHalts c1596M c1596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1596t_closed)⟩
noncomputable def c1597M : Machine 4 := unpackMachine4 16399513217
noncomputable def c1597tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff43c130f4cfd0fc0c0100c00f033c00c1
noncomputable def c1597tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0fcc03f03fc3cec0c800e0338033
noncomputable def c1597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1597tl c1597tr
noncomputable def c1597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1597t⟩
theorem c1597tl_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597tl.values = true := by
  decide +kernel
theorem c1597tr_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597tr.values = true := by
  decide +kernel
theorem c1597t_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1597tl c1597tr (by decide +kernel) c1597tl_closed c1597tr_closed
noncomputable def c1597 : VerifiedNonhalting4 := ⟨c1597M,
  GhostNGram.check_neverHalts c1597M c1597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1597t_closed)⟩
noncomputable def c1598M : Machine 4 := unpackMachine4 16399521217
noncomputable def c1598tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf070c13304c0100c00f0c3c00c1
noncomputable def c1598tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0ce00cf00e3f0703200380ce
noncomputable def c1598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1598tl c1598tr
noncomputable def c1598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1598t⟩
theorem c1598tl_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598tl.values = true := by
  decide +kernel
theorem c1598tr_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598tr.values = true := by
  decide +kernel
theorem c1598t_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1598tl c1598tr (by decide +kernel) c1598tl_closed c1598tr_closed
noncomputable def c1598 : VerifiedNonhalting4 := ⟨c1598M,
  GhostNGram.check_neverHalts c1598M c1598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1598t_closed)⟩
noncomputable def c1599M : Machine 4 := unpackMachine4 16399689217
noncomputable def c1599tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c13f070c133043c1c3c0c0100c303003c00c1
noncomputable def c1599tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03fc3cecf38033c0380cec0c8cf2003b0ce
noncomputable def c1599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1599tl c1599tr
noncomputable def c1599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1599t⟩
theorem c1599tl_closed : every (GhostNGram.checkLocal c1599M c1599S 1) c1599tl.values = true := by
  decide +kernel
theorem c1599tr_closed : every (GhostNGram.checkLocal c1599M c1599S 1) c1599tr.values = true := by
  decide +kernel
theorem c1599t_closed : every (GhostNGram.checkLocal c1599M c1599S 1) c1599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1599tl c1599tr (by decide +kernel) c1599tl_closed c1599tr_closed
noncomputable def c1599 : VerifiedNonhalting4 := ⟨c1599M,
  GhostNGram.check_neverHalts c1599M c1599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1599t_closed)⟩
noncomputable def c1600M : Machine 4 := unpackMachine4 16399753217
noncomputable def c1600t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0ff0f3800e0338033c0c83c13034c0100c00f00304cf2
noncomputable def c1600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1600t⟩
theorem c1600t_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600t.values = true := by
  decide +kernel
noncomputable def c1600 : VerifiedNonhalting4 := ⟨c1600M,
  GhostNGram.check_neverHalts c1600M c1600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1600t_closed)⟩
noncomputable def c1601M : Machine 4 := unpackMachine4 16399833217
noncomputable def c1601t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0ff0f3800e0338033c0c83c130f4c0100c00f00304cf2
noncomputable def c1601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1601t⟩
theorem c1601t_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601t.values = true := by
  decide +kernel
noncomputable def c1601 : VerifiedNonhalting4 := ⟨c1601M,
  GhostNGram.check_neverHalts c1601M c1601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1601t_closed)⟩
noncomputable def c1602M : Machine 4 := unpackMachine4 16399841237
noncomputable def c1602t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cc03f033b032003803303043cc300400c00c00f003303c1
noncomputable def c1602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1602t⟩
theorem c1602t_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602t.values = true := by
  decide +kernel
noncomputable def c1602 : VerifiedNonhalting4 := ⟨c1602M,
  GhostNGram.check_neverHalts c1602M c1602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1602t_closed)⟩
noncomputable def c1603M : Machine 4 := unpackMachine4 16399841277
noncomputable def c1603t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cc03f00380ce00cc0c10f043cc00c00f03007032
noncomputable def c1603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1603t⟩
theorem c1603t_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603t.values = true := by
  decide +kernel
noncomputable def c1603 : VerifiedNonhalting4 := ⟨c1603M,
  GhostNGram.check_neverHalts c1603M c1603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1603t_closed)⟩
noncomputable def c1604M : Machine 4 := unpackMachine4 16399841477
noncomputable def c1604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf040c1c3043c10ff33fc00c00f0c3c0c01
noncomputable def c1604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f00cccf300ff0cec0c800e0338cce
noncomputable def c1604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1604tl c1604tr
noncomputable def c1604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1604t⟩
theorem c1604tl_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tl.values = true := by
  decide +kernel
theorem c1604tr_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tr.values = true := by
  decide +kernel
theorem c1604t_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1604tl c1604tr (by decide +kernel) c1604tl_closed c1604tr_closed
noncomputable def c1604 : VerifiedNonhalting4 := ⟨c1604M,
  GhostNGram.check_neverHalts c1604M c1604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1604t_closed)⟩
noncomputable def c1605M : Machine 4 := unpackMachine4 17676961217
noncomputable def c1605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf070c133070f000c303003c00c1
noncomputable def c1605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0ce00cf00e3f04c0200380ce
noncomputable def c1605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1605tl c1605tr
noncomputable def c1605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1605t⟩
theorem c1605tl_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605tl.values = true := by
  decide +kernel
theorem c1605tr_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605tr.values = true := by
  decide +kernel
theorem c1605t_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1605tl c1605tr (by decide +kernel) c1605tl_closed c1605tr_closed
noncomputable def c1605 : VerifiedNonhalting4 := ⟨c1605M,
  GhostNGram.check_neverHalts c1605M c1605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1605t_closed)⟩
noncomputable def c1606M : Machine 4 := unpackMachine4 17677121217
noncomputable def c1606tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040c1c30400100c00f0c3c3001
noncomputable def c1606tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0ce00cc00e3f0400230080ce
noncomputable def c1606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1606tl c1606tr
noncomputable def c1606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1606t⟩
theorem c1606tl_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606tl.values = true := by
  decide +kernel
theorem c1606tr_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606tr.values = true := by
  decide +kernel
theorem c1606t_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1606tl c1606tr (by decide +kernel) c1606tl_closed c1606tr_closed
noncomputable def c1606 : VerifiedNonhalting4 := ⟨c1606M,
  GhostNGram.check_neverHalts c1606M c1606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1606t_closed)⟩
noncomputable def c1607M : Machine 4 := unpackMachine4 17677281217
noncomputable def c1607t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff0ce00cc00ec008c020338fc10f073c1030403003c30f0c304002
noncomputable def c1607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1607t⟩
theorem c1607t_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607t.values = true := by
  decide +kernel
noncomputable def c1607 : VerifiedNonhalting4 := ⟨c1607M,
  GhostNGram.check_neverHalts c1607M c1607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1607t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part112

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part112
noncomputable def c1608M : Machine 4 := unpackMachine4 17677489217
noncomputable def c1608tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c13304ff00fc33f003040f0c3c333000c03303cc0cf0
noncomputable def c1608tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3b00e3c08cc23f083cdcf340cdcf04fc1c334c02
noncomputable def c1608tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1608tll c1608tlr
noncomputable def c1608trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cc333cf38fce00cf0ce3338f0e0c3b30e03383ce
noncomputable def c1608trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffccfc0ffc3fc03fc0fc3f303cf0f3cfcc33f
noncomputable def c1608tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c1608trl c1608trr
noncomputable def c1608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1608tl c1608tr
noncomputable def c1608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1608t⟩
theorem c1608tll_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tll.values = true := by
  decide +kernel
theorem c1608tlr_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tlr.values = true := by
  decide +kernel
theorem c1608tl_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1608tll c1608tlr (by decide +kernel) c1608tll_closed c1608tlr_closed
theorem c1608trl_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608trl.values = true := by
  decide +kernel
theorem c1608trr_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608trr.values = true := by
  decide +kernel
theorem c1608tr_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c1608trl c1608trr (by decide +kernel) c1608trl_closed c1608trr_closed
theorem c1608t_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1608tl c1608tr (by decide +kernel) c1608tl_closed c1608tr_closed
noncomputable def c1608 : VerifiedNonhalting4 := ⟨c1608M,
  GhostNGram.check_neverHalts c1608M c1608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1608t_closed)⟩
noncomputable def c1609M : Machine 4 := unpackMachine4 17677569217
noncomputable def c1609tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc020ff73fdcf070c10f04fc13fc03f0cfc30f000c00f033c00c1
noncomputable def c1609tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffc0ff03300fc0ff3f383cecf3b0ce30380ce3338033
noncomputable def c1609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1609tl c1609tr
noncomputable def c1609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1609t⟩
theorem c1609tl_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609tl.values = true := by
  decide +kernel
theorem c1609tr_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609tr.values = true := by
  decide +kernel
theorem c1609t_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1609tl c1609tr (by decide +kernel) c1609tl_closed c1609tr_closed
noncomputable def c1609 : VerifiedNonhalting4 := ⟨c1609M,
  GhostNGram.check_neverHalts c1609M c1609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1609t_closed)⟩
noncomputable def c1610M : Machine 4 := unpackMachine4 17677761237
noncomputable def c1610t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e033803303043c100c00f00030c02
noncomputable def c1610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1610t⟩
theorem c1610t_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610t.values = true := by
  decide +kernel
noncomputable def c1610 : VerifiedNonhalting4 := ⟨c1610M,
  GhostNGram.check_neverHalts c1610M c1610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1610t_closed)⟩
noncomputable def c1611M : Machine 4 := unpackMachine4 17677761257
noncomputable def c1611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f300800e03380c10f0400c00c00f00004002
noncomputable def c1611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1611t⟩
theorem c1611t_closed : every (GhostNGram.checkLocal c1611M c1611S 1) c1611t.values = true := by
  decide +kernel
noncomputable def c1611 : VerifiedNonhalting4 := ⟨c1611M,
  GhostNGram.check_neverHalts c1611M c1611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1611t_closed)⟩
noncomputable def c1612M : Machine 4 := unpackMachine4 17677761277
noncomputable def c1612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fcc0200380ce03043c100c00f00030002
noncomputable def c1612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1612t⟩
theorem c1612t_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612t.values = true := by
  decide +kernel
noncomputable def c1612 : VerifiedNonhalting4 := ⟨c1612M,
  GhostNGram.check_neverHalts c1612M c1612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1612t_closed)⟩
noncomputable def c1613M : Machine 4 := unpackMachine4 17677761297
noncomputable def c1613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e033803303043c100c00f00030c02
noncomputable def c1613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1613t⟩
theorem c1613t_closed : every (GhostNGram.checkLocal c1613M c1613S 1) c1613t.values = true := by
  decide +kernel
noncomputable def c1613 : VerifiedNonhalting4 := ⟨c1613M,
  GhostNGram.check_neverHalts c1613M c1613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1613t_closed)⟩
noncomputable def c1614M : Machine 4 := unpackMachine4 17677761337
noncomputable def c1614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e033803303043c100c00f00030c02
noncomputable def c1614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1614t⟩
theorem c1614t_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614t.values = true := by
  decide +kernel
noncomputable def c1614 : VerifiedNonhalting4 := ⟨c1614M,
  GhostNGram.check_neverHalts c1614M c1614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1614t_closed)⟩
noncomputable def c1615M : Machine 4 := unpackMachine4 17677761357
noncomputable def c1615t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f300800e03380c10f0400c00c00f00004002
noncomputable def c1615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1615t⟩
theorem c1615t_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615t.values = true := by
  decide +kernel
noncomputable def c1615 : VerifiedNonhalting4 := ⟨c1615M,
  GhostNGram.check_neverHalts c1615M c1615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1615t_closed)⟩
noncomputable def c1616M : Machine 4 := unpackMachine4 17677761377
noncomputable def c1616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fcc0200380ce03043c100c00f00030002
noncomputable def c1616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1616t⟩
theorem c1616t_closed : every (GhostNGram.checkLocal c1616M c1616S 1) c1616t.values = true := by
  decide +kernel
noncomputable def c1616 : VerifiedNonhalting4 := ⟨c1616M,
  GhostNGram.check_neverHalts c1616M c1616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1616t_closed)⟩
noncomputable def c1617M : Machine 4 := unpackMachine4 17677761397
noncomputable def c1617t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e033803303043c100c00f00030c02
noncomputable def c1617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1617t⟩
theorem c1617t_closed : every (GhostNGram.checkLocal c1617M c1617S 1) c1617t.values = true := by
  decide +kernel
noncomputable def c1617 : VerifiedNonhalting4 := ⟨c1617M,
  GhostNGram.check_neverHalts c1617M c1617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1617t_closed)⟩
noncomputable def c1618M : Machine 4 := unpackMachine4 17677761477
noncomputable def c1618t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e033803303043c100c00f000f0c02
noncomputable def c1618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1618t⟩
theorem c1618t_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618t.values = true := by
  decide +kernel
noncomputable def c1618 : VerifiedNonhalting4 := ⟨c1618M,
  GhostNGram.check_neverHalts c1618M c1618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1618t_closed)⟩
noncomputable def c1619M : Machine 4 := unpackMachine4 17677761497
noncomputable def c1619tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf04cfcf3f00c130f3c3c00c00f000f00fc
noncomputable def c1619tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff0cc03f30fc033f00800e0338c33
noncomputable def c1619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1619tl c1619tr
noncomputable def c1619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1619t⟩
theorem c1619tl_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619tl.values = true := by
  decide +kernel
theorem c1619tr_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619tr.values = true := by
  decide +kernel
theorem c1619t_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1619tl c1619tr (by decide +kernel) c1619tl_closed c1619tr_closed
noncomputable def c1619 : VerifiedNonhalting4 := ⟨c1619M,
  GhostNGram.check_neverHalts c1619M c1619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1619t_closed)⟩
noncomputable def c1620M : Machine 4 := unpackMachine4 17677761537
noncomputable def c1620t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e033803303043c100c00f000f0c02
noncomputable def c1620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1620t⟩
theorem c1620t_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620t.values = true := by
  decide +kernel
noncomputable def c1620 : VerifiedNonhalting4 := ⟨c1620M,
  GhostNGram.check_neverHalts c1620M c1620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1620t_closed)⟩
noncomputable def c1621M : Machine 4 := unpackMachine4 17677761557
noncomputable def c1621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e033803303043c100c00f000f0c02
noncomputable def c1621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1621t⟩
theorem c1621t_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621t.values = true := by
  decide +kernel
noncomputable def c1621 : VerifiedNonhalting4 := ⟨c1621M,
  GhostNGram.check_neverHalts c1621M c1621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1621t_closed)⟩
noncomputable def c1622M : Machine 4 := unpackMachine4 17677929217
noncomputable def c1622t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e03380330f0400d00c00f00304c02
noncomputable def c1622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1622t⟩
theorem c1622t_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622t.values = true := by
  decide +kernel
noncomputable def c1622 : VerifiedNonhalting4 := ⟨c1622M,
  GhostNGram.check_neverHalts c1622M c1622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1622t_closed)⟩
noncomputable def c1623M : Machine 4 := unpackMachine4 17677969217
noncomputable def c1623t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e03380330f0400d00c00f00304c02
noncomputable def c1623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1623t⟩
theorem c1623t_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623t.values = true := by
  decide +kernel
noncomputable def c1623 : VerifiedNonhalting4 := ⟨c1623M,
  GhostNGram.check_neverHalts c1623M c1623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1623t_closed)⟩
noncomputable def c1624M : Machine 4 := unpackMachine4 17677993217
noncomputable def c1624t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e03380330f0400d00c00f00304c02
noncomputable def c1624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1624t⟩
theorem c1624t_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624t.values = true := by
  decide +kernel
noncomputable def c1624 : VerifiedNonhalting4 := ⟨c1624M,
  GhostNGram.check_neverHalts c1624M c1624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1624t_closed)⟩
noncomputable def c1625M : Machine 4 := unpackMachine4 17678049217
noncomputable def c1625t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e03380330f0403d00c00f00304c02
noncomputable def c1625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1625t⟩
theorem c1625t_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625t.values = true := by
  decide +kernel
noncomputable def c1625 : VerifiedNonhalting4 := ⟨c1625M,
  GhostNGram.check_neverHalts c1625M c1625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1625t_closed)⟩
noncomputable def c1626M : Machine 4 := unpackMachine4 17678081217
noncomputable def c1626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00380ce00cc3c100c00f00304c02
noncomputable def c1626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1626t⟩
theorem c1626t_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626t.values = true := by
  decide +kernel
noncomputable def c1626 : VerifiedNonhalting4 := ⟨c1626M,
  GhostNGram.check_neverHalts c1626M c1626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1626t_closed)⟩
noncomputable def c1627M : Machine 4 := unpackMachine4 17678241217
noncomputable def c1627t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00380ce00cc3c100c00f00304c02
noncomputable def c1627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1627t⟩
theorem c1627t_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627t.values = true := by
  decide +kernel
noncomputable def c1627 : VerifiedNonhalting4 := ⟨c1627M,
  GhostNGram.check_neverHalts c1627M c1627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1627t_closed)⟩
noncomputable def c1628M : Machine 4 := unpackMachine4 17678577217
noncomputable def c1628tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c13f040c1c3043c103c30f000c0c30f0c0001
noncomputable def c1628tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fc00e033b0ce3334032c0340cdc334c32
noncomputable def c1628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1628tl c1628tr
noncomputable def c1628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1628t⟩
theorem c1628tl_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628tl.values = true := by
  decide +kernel
theorem c1628tr_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628tr.values = true := by
  decide +kernel
theorem c1628t_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1628tl c1628tr (by decide +kernel) c1628tl_closed c1628tr_closed
noncomputable def c1628 : VerifiedNonhalting4 := ⟨c1628M,
  GhostNGram.check_neverHalts c1628M c1628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1628t_closed)⟩
noncomputable def c1629M : Machine 4 := unpackMachine4 17678585217
noncomputable def c1629tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f070f000c3c3003c00c1
noncomputable def c1629tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0ce00cf00e3334c3200380ce
noncomputable def c1629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1629tl c1629tr
noncomputable def c1629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1629t⟩
theorem c1629tl_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629tl.values = true := by
  decide +kernel
theorem c1629tr_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629tr.values = true := by
  decide +kernel
theorem c1629t_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1629tl c1629tr (by decide +kernel) c1629tl_closed c1629tr_closed
noncomputable def c1629 : VerifiedNonhalting4 := ⟨c1629M,
  GhostNGram.check_neverHalts c1629M c1629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1629t_closed)⟩
noncomputable def c1630M : Machine 4 := unpackMachine4 17678593217
noncomputable def c1630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f070f000c3c3003c00c1
noncomputable def c1630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fc03300fc0ce3334c32003b0ce
noncomputable def c1630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1630tl c1630tr
noncomputable def c1630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1630t⟩
theorem c1630tl_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630tl.values = true := by
  decide +kernel
theorem c1630tr_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630tr.values = true := by
  decide +kernel
theorem c1630t_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1630tl c1630tr (by decide +kernel) c1630tl_closed c1630tr_closed
noncomputable def c1630 : VerifiedNonhalting4 := ⟨c1630M,
  GhostNGram.check_neverHalts c1630M c1630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1630t_closed)⟩
noncomputable def c1631M : Machine 4 := unpackMachine4 17678625217
noncomputable def c1631tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc03f0cfc0ff0c3c0cf000c3c3003c3cf0
noncomputable def c1631tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccb3cd3f34c323f04ccdc3043c1cf043cd
noncomputable def c1631tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1631tll c1631tlr
noncomputable def c1631trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3b0ce33383ce0c3b30e3cc800e30380ce
noncomputable def c1631trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff0fcc03f00cf03303cf03f
noncomputable def c1631tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1631trl c1631trr
noncomputable def c1631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1631tl c1631tr
noncomputable def c1631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1631t⟩
theorem c1631tll_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631tll.values = true := by
  decide +kernel
theorem c1631tlr_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631tlr.values = true := by
  decide +kernel
theorem c1631tl_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1631tll c1631tlr (by decide +kernel) c1631tll_closed c1631tlr_closed
theorem c1631trl_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631trl.values = true := by
  decide +kernel
theorem c1631trr_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631trr.values = true := by
  decide +kernel
theorem c1631tr_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1631trl c1631trr (by decide +kernel) c1631trl_closed c1631trr_closed
theorem c1631t_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1631tl c1631tr (by decide +kernel) c1631tl_closed c1631tr_closed
noncomputable def c1631 : VerifiedNonhalting4 := ⟨c1631M,
  GhostNGram.check_neverHalts c1631M c1631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1631t_closed)⟩
noncomputable def c1632M : Machine 4 := unpackMachine4 17678657217
noncomputable def c1632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f07fc1c3043c1cf070f0f007c3000c0c3003c00c1
noncomputable def c1632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00380cec33bcfdc0cb0fdf0f40fd33f4c32
noncomputable def c1632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1632tl c1632tr
noncomputable def c1632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1632t⟩
theorem c1632tl_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632tl.values = true := by
  decide +kernel
theorem c1632tr_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632tr.values = true := by
  decide +kernel
theorem c1632t_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1632tl c1632tr (by decide +kernel) c1632tl_closed c1632tr_closed
noncomputable def c1632 : VerifiedNonhalting4 := ⟨c1632M,
  GhostNGram.check_neverHalts c1632M c1632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1632t_closed)⟩
noncomputable def c1633M : Machine 4 := unpackMachine4 17678665217
noncomputable def c1633tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfd3f043c1cf07fc10304cf0f3c00f000c3c30c3c30c1
noncomputable def c1633tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03f00ccccef33b033033800ef03bffdcff4ffd30cb0ce
noncomputable def c1633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1633tl c1633tr
noncomputable def c1633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1633t⟩
theorem c1633tl_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633tl.values = true := by
  decide +kernel
theorem c1633tr_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633tr.values = true := by
  decide +kernel
theorem c1633t_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1633tl c1633tr (by decide +kernel) c1633tl_closed c1633tr_closed
noncomputable def c1633 : VerifiedNonhalting4 := ⟨c1633M,
  GhostNGram.check_neverHalts c1633M c1633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1633t_closed)⟩
noncomputable def c1634M : Machine 4 := unpackMachine4 17678673217
noncomputable def c1634t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc3f033bc320038033f3f43c133f40f000c3c300304c32
noncomputable def c1634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1634t⟩
theorem c1634t_closed : every (GhostNGram.checkLocal c1634M c1634S 1) c1634t.values = true := by
  decide +kernel
noncomputable def c1634 : VerifiedNonhalting4 := ⟨c1634M,
  GhostNGram.check_neverHalts c1634M c1634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1634t_closed)⟩
noncomputable def c1635M : Machine 4 := unpackMachine4 17678697217
noncomputable def c1635tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xecff4c3233f73c13f043fdc304cf003040f000c3c30c3c03c1
noncomputable def c1635tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03fc03fc0ff0ff00cf3ce3f38cce033b0ce0f3b033
noncomputable def c1635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1635tl c1635tr
noncomputable def c1635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1635t⟩
theorem c1635tl_closed : every (GhostNGram.checkLocal c1635M c1635S 1) c1635tl.values = true := by
  decide +kernel
theorem c1635tr_closed : every (GhostNGram.checkLocal c1635M c1635S 1) c1635tr.values = true := by
  decide +kernel
theorem c1635t_closed : every (GhostNGram.checkLocal c1635M c1635S 1) c1635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1635tl c1635tr (by decide +kernel) c1635tl_closed c1635tr_closed
noncomputable def c1635 : VerifiedNonhalting4 := ⟨c1635M,
  GhostNGram.check_neverHalts c1635M c1635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1635t_closed)⟩
noncomputable def c1636M : Machine 4 := unpackMachine4 17678713217
noncomputable def c1636tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f43c1cf04fc1c3c00c100c3c3003c30c1
noncomputable def c1636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff00ff03f0ffccce00380cec338033
noncomputable def c1636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1636tl c1636tr
noncomputable def c1636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1636t⟩
theorem c1636tl_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636tl.values = true := by
  decide +kernel
theorem c1636tr_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636tr.values = true := by
  decide +kernel
theorem c1636t_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1636tl c1636tr (by decide +kernel) c1636tl_closed c1636tr_closed
noncomputable def c1636 : VerifiedNonhalting4 := ⟨c1636M,
  GhostNGram.check_neverHalts c1636M c1636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1636t_closed)⟩
noncomputable def c1637M : Machine 4 := unpackMachine4 17678721217
noncomputable def c1637tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f04c0100c00f0c3c3c01
noncomputable def c1637tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0ce00cc00eff0703230c80ce
noncomputable def c1637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1637tl c1637tr
noncomputable def c1637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1637t⟩
theorem c1637tl_closed : every (GhostNGram.checkLocal c1637M c1637S 1) c1637tl.values = true := by
  decide +kernel
theorem c1637tr_closed : every (GhostNGram.checkLocal c1637M c1637S 1) c1637tr.values = true := by
  decide +kernel
theorem c1637t_closed : every (GhostNGram.checkLocal c1637M c1637S 1) c1637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1637tl c1637tr (by decide +kernel) c1637tl_closed c1637tr_closed
noncomputable def c1637 : VerifiedNonhalting4 := ⟨c1637M,
  GhostNGram.check_neverHalts c1637M c1637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1637t_closed)⟩
noncomputable def c1638M : Machine 4 := unpackMachine4 17678881217
noncomputable def c1638t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e03380330f04c3200c00f00307c32
noncomputable def c1638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1638t⟩
theorem c1638t_closed : every (GhostNGram.checkLocal c1638M c1638S 1) c1638t.values = true := by
  decide +kernel
noncomputable def c1638 : VerifiedNonhalting4 := ⟨c1638M,
  GhostNGram.check_neverHalts c1638M c1638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1638t_closed)⟩
noncomputable def c1639M : Machine 4 := unpackMachine4 17679041237
noncomputable def c1639tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040c1c30700c00c00f0c3c0ccc
noncomputable def c1639tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc033f0cc0ce3f04c32003b0ce
noncomputable def c1639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1639tl c1639tr
noncomputable def c1639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1639t⟩
theorem c1639tl_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639tl.values = true := by
  decide +kernel
theorem c1639tr_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639tr.values = true := by
  decide +kernel
theorem c1639t_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1639tl c1639tr (by decide +kernel) c1639tl_closed c1639tr_closed
noncomputable def c1639 : VerifiedNonhalting4 := ⟨c1639M,
  GhostNGram.check_neverHalts c1639M c1639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1639t_closed)⟩
noncomputable def c1640M : Machine 4 := unpackMachine4 17679041277
noncomputable def c1640tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f04ccc00c00f0c3c00c1
noncomputable def c1640tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc033f0cc0ce30c800ec03b0ce
noncomputable def c1640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1640tl c1640tr
noncomputable def c1640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1640t⟩
theorem c1640tl_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640tl.values = true := by
  decide +kernel
theorem c1640tr_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640tr.values = true := by
  decide +kernel
theorem c1640t_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1640tl c1640tr (by decide +kernel) c1640tl_closed c1640tr_closed
noncomputable def c1640 : VerifiedNonhalting4 := ⟨c1640M,
  GhostNGram.check_neverHalts c1640M c1640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1640t_closed)⟩
noncomputable def c1641M : Machine 4 := unpackMachine4 17679041297
noncomputable def c1641tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f04ccc00c00f0c3c00c1
noncomputable def c1641tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffc3300ff0ce30c800e0338033
noncomputable def c1641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1641tl c1641tr
noncomputable def c1641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1641t⟩
theorem c1641tl_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641tl.values = true := by
  decide +kernel
theorem c1641tr_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641tr.values = true := by
  decide +kernel
theorem c1641t_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1641tl c1641tr (by decide +kernel) c1641tl_closed c1641tr_closed
noncomputable def c1641 : VerifiedNonhalting4 := ⟨c1641M,
  GhostNGram.check_neverHalts c1641M c1641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1641t_closed)⟩
noncomputable def c1642M : Machine 4 := unpackMachine4 17679041337
noncomputable def c1642tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x218962aa0008624faa800209962aa00083e58aa800080026aa0008264faa8000000006020ab800991cbb6e00264700083e4faa8
noncomputable def c1642tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2edbbe5893482ae99624d2edba65893482aef9624d20abe24f934bb6e993e4d20abbe4f934bb6ef93e4d2edbe24f934
noncomputable def c1642tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2245100108084) c1642tlll c1642tllr
noncomputable def c1642tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6ddb2c4b171b76c9f2c5c04152c4b171576cb12c5c6dda04cb17010549f2c5cbb6f89624d01050132c5c55da04cb171576c9f2c5c
noncomputable def c1642tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20aba64f6ca0008000143a0ab80096cabb6e0025b2a0ab8000382000004d604400049f584100012c56106edb8000382
noncomputable def c1642tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c1642tlrl c1642tlrr
noncomputable def c1642tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2245163059508) c1642tll c1642tlr
noncomputable def c1642trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbb6f8961b2a0abbe586cabb6ef961b2a0abe2586cabb6f893db2a0aba6586ca82aef93db2aedbbe4f6ca82af893db2aedba6586ca
noncomputable def c1642trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4500004830021896155957380004836dce000120c00826585560020993d5580083e4f5560021893d5580083e58556
noncomputable def c1642trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2147521878) c1642trll c1642trlr
noncomputable def c1642trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x55db2c4aefd576c9f2bbf6ddb27caefc1054b12bbf55da04caefdb768132bbf55da0002e9db768000ba7041404caefc10549f2bbf
noncomputable def c1642trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1b76cb127e36ddb27c9f8c1054b127e355db2c49f8c10549f27e3041404c9f8d57681327e36dda04c9f8d576c9f27e3
noncomputable def c1642trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1887314193343) c1642trrl c1642trrr
noncomputable def c1642tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 70061656999) c1642trl c1642trr
noncomputable def c1642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3220057683658) c1642tl c1642tr
noncomputable def c1642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x18961f2c2658962527c8099624f7c9e993c0048000), (unpackWindows 8 3 5 0xbb6f055c00836ed55da08280020000), c1642t⟩
theorem c1642tlll_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642tlll.values = true := by
  decide +kernel
theorem c1642tllr_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642tllr.values = true := by
  decide +kernel
theorem c1642tll_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2245100108084) c1642tlll c1642tllr (by decide +kernel) c1642tlll_closed c1642tllr_closed
theorem c1642tlrl_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642tlrl.values = true := by
  decide +kernel
theorem c1642tlrr_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642tlrr.values = true := by
  decide +kernel
theorem c1642tlr_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c1642tlrl c1642tlrr (by decide +kernel) c1642tlrl_closed c1642tlrr_closed
theorem c1642tl_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2245163059508) c1642tll c1642tlr (by decide +kernel) c1642tll_closed c1642tlr_closed
theorem c1642trll_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642trll.values = true := by
  decide +kernel
theorem c1642trlr_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642trlr.values = true := by
  decide +kernel
theorem c1642trl_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2147521878) c1642trll c1642trlr (by decide +kernel) c1642trll_closed c1642trlr_closed
theorem c1642trrl_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642trrl.values = true := by
  decide +kernel
theorem c1642trrr_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642trrr.values = true := by
  decide +kernel
theorem c1642trr_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1887314193343) c1642trrl c1642trrr (by decide +kernel) c1642trrl_closed c1642trrr_closed
theorem c1642tr_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 70061656999) c1642trl c1642trr (by decide +kernel) c1642trl_closed c1642trr_closed
theorem c1642t_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3220057683658) c1642tl c1642tr (by decide +kernel) c1642tl_closed c1642tr_closed
noncomputable def c1642 : VerifiedNonhalting4 := ⟨c1642M,
  GhostNGram.check_neverHalts c1642M c1642S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1642t_closed)⟩
noncomputable def c1643M : Machine 4 := unpackMachine4 17679041397
noncomputable def c1643tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf20f04c32f0cbccc00c00f033300c1
noncomputable def c1643tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cffc3300380ce00cc03f
noncomputable def c1643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1643tl c1643tr
noncomputable def c1643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1643t⟩
theorem c1643tl_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643tl.values = true := by
  decide +kernel
theorem c1643tr_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643tr.values = true := by
  decide +kernel
theorem c1643t_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1643tl c1643tr (by decide +kernel) c1643tl_closed c1643tr_closed
noncomputable def c1643 : VerifiedNonhalting4 := ⟨c1643M,
  GhostNGram.check_neverHalts c1643M c1643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1643t_closed)⟩
noncomputable def c1644M : Machine 4 := unpackMachine4 17679041497
noncomputable def c1644t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc3f00cc00e033bc3330c80c10f04cfc00c00f0f3f3c32
noncomputable def c1644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1644t⟩
theorem c1644t_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644t.values = true := by
  decide +kernel
noncomputable def c1644 : VerifiedNonhalting4 := ⟨c1644M,
  GhostNGram.check_neverHalts c1644M c1644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1644t_closed)⟩
noncomputable def c1645M : Machine 4 := unpackMachine4 17679041597
noncomputable def c1645tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c83c1cf04fc133f00c100c00f0c3c30c1
noncomputable def c1645tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff00ff03f0ffc033033b0ce333bc33
noncomputable def c1645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1645tl c1645tr
noncomputable def c1645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1645t⟩
theorem c1645tl_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645tl.values = true := by
  decide +kernel
theorem c1645tr_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645tr.values = true := by
  decide +kernel
theorem c1645t_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1645tl c1645tr (by decide +kernel) c1645tl_closed c1645tr_closed
noncomputable def c1645 : VerifiedNonhalting4 := ⟨c1645M,
  GhostNGram.check_neverHalts c1645M c1645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1645t_closed)⟩
noncomputable def c1646M : Machine 4 := unpackMachine4 17679361237
noncomputable def c1646t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fcc3200380ce03300c100c00f000303c1
noncomputable def c1646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1646t⟩
theorem c1646t_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646t.values = true := by
  decide +kernel
noncomputable def c1646 : VerifiedNonhalting4 := ⟨c1646M,
  GhostNGram.check_neverHalts c1646M c1646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1646t_closed)⟩
noncomputable def c1647M : Machine 4 := unpackMachine4 17679361277
noncomputable def c1647t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e033803303043c100c00f00330c32
noncomputable def c1647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1647t⟩
theorem c1647t_closed : every (GhostNGram.checkLocal c1647M c1647S 1) c1647t.values = true := by
  decide +kernel
noncomputable def c1647 : VerifiedNonhalting4 := ⟨c1647M,
  GhostNGram.check_neverHalts c1647M c1647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1647t_closed)⟩
noncomputable def c1648M : Machine 4 := unpackMachine4 17679361297
noncomputable def c1648t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e033803303043c100c00f00330c32
noncomputable def c1648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1648t⟩
theorem c1648t_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648t.values = true := by
  decide +kernel
noncomputable def c1648 : VerifiedNonhalting4 := ⟨c1648M,
  GhostNGram.check_neverHalts c1648M c1648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1648t_closed)⟩
noncomputable def c1649M : Machine 4 := unpackMachine4 17679361377
noncomputable def c1649tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33203cc800c100f0430320033003cc000c000f0033c00fcc
noncomputable def c1649tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc0033000fc033f0003800ce0f3c833f20ffc80cce
noncomputable def c1649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c1649tl c1649tr
noncomputable def c1649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c1649t⟩
theorem c1649tl_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649tl.values = true := by
  decide +kernel
theorem c1649tr_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649tr.values = true := by
  decide +kernel
theorem c1649t_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c1649tl c1649tr (by decide +kernel) c1649tl_closed c1649tr_closed
noncomputable def c1649 : VerifiedNonhalting4 := ⟨c1649M,
  GhostNGram.check_neverHalts c1649M c1649S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1649t_closed)⟩
noncomputable def c1650M : Machine 4 := unpackMachine4 17679361397
noncomputable def c1650tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f20f3c800c100f0430320033003cc000c000f0033c00fcc
noncomputable def c1650tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc0f33000fc033f0333800330ffc8000e003380333
noncomputable def c1650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c1650tl c1650tr
noncomputable def c1650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c1650t⟩
theorem c1650tl_closed : every (GhostNGram.checkLocal c1650M c1650S 2) c1650tl.values = true := by
  decide +kernel
theorem c1650tr_closed : every (GhostNGram.checkLocal c1650M c1650S 2) c1650tr.values = true := by
  decide +kernel
theorem c1650t_closed : every (GhostNGram.checkLocal c1650M c1650S 2) c1650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c1650tl c1650tr (by decide +kernel) c1650tl_closed c1650tr_closed
noncomputable def c1650 : VerifiedNonhalting4 := ⟨c1650M,
  GhostNGram.check_neverHalts c1650M c1650S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1650t_closed)⟩
noncomputable def c1651M : Machine 4 := unpackMachine4 17679361497
noncomputable def c1651t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f00fcc3f033bc3200380330f07cfc03040fc00c00f033f0c32
noncomputable def c1651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1651t⟩
theorem c1651t_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651t.values = true := by
  decide +kernel
noncomputable def c1651 : VerifiedNonhalting4 := ⟨c1651M,
  GhostNGram.check_neverHalts c1651M c1651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1651t_closed)⟩
noncomputable def c1652M : Machine 4 := unpackMachine4 17679361557
noncomputable def c1652t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e033803303043c100c00f003f0c32
noncomputable def c1652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1652t⟩
theorem c1652t_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652t.values = true := by
  decide +kernel
noncomputable def c1652 : VerifiedNonhalting4 := ⟨c1652M,
  GhostNGram.check_neverHalts c1652M c1652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1652t_closed)⟩
noncomputable def c1653M : Machine 4 := unpackMachine4 17679361577
noncomputable def c1653tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x455f77dcc54d97ddf7300451f77dcc54d87ddf7319361f77dcc00007dddf015360007dcc000000006000005f7779000080026aa19360007dcc
noncomputable def c1653tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x22a603eeec8002000050e002003eeea80026efbbaa000004d60466c980003820414001f79000000032010001bbbc8060ac8000382
noncomputable def c1653tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1732582538700) c1653tll c1653tlr
noncomputable def c1653trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x22a77ddd9ba6c9800766e22a67ddd9ba6c99f7766e00097ddd4f8008000955622a7bbeeeca6c9eefbbb200087ddd4f88a9800766e
noncomputable def c1653trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x64d9bbee77d93600fb9df0115bbee77d5366efb9df0414000329c04500fb9df0114000120d536000099f64d8000267d53600fb9df
noncomputable def c1653tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2665529964142) c1653trl c1653trr
noncomputable def c1653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2665430891442) c1653tl c1653tr
noncomputable def c1653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1bbec07ddf773eee00240038000), (unpackWindows 9 3 5 0x4d9322a600419362a6c041402280020000), c1653t⟩
theorem c1653tll_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653tll.values = true := by
  decide +kernel
theorem c1653tlr_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653tlr.values = true := by
  decide +kernel
theorem c1653tl_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1732582538700) c1653tll c1653tlr (by decide +kernel) c1653tll_closed c1653tlr_closed
theorem c1653trl_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653trl.values = true := by
  decide +kernel
theorem c1653trr_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653trr.values = true := by
  decide +kernel
theorem c1653tr_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2665529964142) c1653trl c1653trr (by decide +kernel) c1653trl_closed c1653trr_closed
theorem c1653t_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2665430891442) c1653tl c1653tr (by decide +kernel) c1653tl_closed c1653tr_closed
noncomputable def c1653 : VerifiedNonhalting4 := ⟨c1653M,
  GhostNGram.check_neverHalts c1653M c1653S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1653t_closed)⟩
noncomputable def c1654M : Machine 4 := unpackMachine4 17679361597
noncomputable def c1654tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x19961f77de401157ddf7901050007de401147ddf7915961f77de400007dddf015960007dcc000000006000005f7779000080026aa19960007dcc
noncomputable def c1654tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x200025558002000050e00087ddd4f80025f7753e000004d60472c9800038266597ddf79000000032010001bbbc8060ac8000382
noncomputable def c1654tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1483474435556) c1654tll c1654tlr
noncomputable def c1654trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2003eeead596000099f6658000267c1050000ca722b37ddd9bb2ccdf7766ecb32001d9b88ac9f7766ecb327ddd9b80450000483
noncomputable def c1654trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6659bbef37d99600fbcdf0115bbef37d5966efbcdfcb33bbeeecc04500fbcdf22b203eeecf2cc80fbbb322b3bbeeecd59600fbcdf
noncomputable def c1654tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 653245355) c1654trl c1654trr
noncomputable def c1654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 596060960366) c1654tl c1654tr
noncomputable def c1654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1bbec07ddf773eee00240038000), (unpackWindows 9 3 5 0x659922b200419962b2c041402280020000), c1654t⟩
theorem c1654tll_closed : every (GhostNGram.checkLocal c1654M c1654S 2) c1654tll.values = true := by
  decide +kernel
theorem c1654tlr_closed : every (GhostNGram.checkLocal c1654M c1654S 2) c1654tlr.values = true := by
  decide +kernel
theorem c1654tl_closed : every (GhostNGram.checkLocal c1654M c1654S 2) c1654tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1483474435556) c1654tll c1654tlr (by decide +kernel) c1654tll_closed c1654tlr_closed
theorem c1654trl_closed : every (GhostNGram.checkLocal c1654M c1654S 2) c1654trl.values = true := by
  decide +kernel
theorem c1654trr_closed : every (GhostNGram.checkLocal c1654M c1654S 2) c1654trr.values = true := by
  decide +kernel
theorem c1654tr_closed : every (GhostNGram.checkLocal c1654M c1654S 2) c1654tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 653245355) c1654trl c1654trr (by decide +kernel) c1654trl_closed c1654trr_closed
theorem c1654t_closed : every (GhostNGram.checkLocal c1654M c1654S 2) c1654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 596060960366) c1654tl c1654tr (by decide +kernel) c1654tl_closed c1654tr_closed
noncomputable def c1654 : VerifiedNonhalting4 := ⟨c1654M,
  GhostNGram.check_neverHalts c1654M c1654S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1654t_closed)⟩
noncomputable def c1655M : Machine 4 := unpackMachine4 17679569217
noncomputable def c1655tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c13304ff00fc33f003040f0c3c333000c03303cc0cf0
noncomputable def c1655tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3b00e3cc8cf23fc83cdcf340cdcf04fc1c334c32
noncomputable def c1655tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1655tll c1655tlr
noncomputable def c1655trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cc333cf38fce00cf0ce3338f0e0c3b30e03383ce
noncomputable def c1655trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffccfc0ffc3fc03fc0fc3f303cf0f3cfcc33f
noncomputable def c1655tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c1655trl c1655trr
noncomputable def c1655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1655tl c1655tr
noncomputable def c1655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1655t⟩
theorem c1655tll_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655tll.values = true := by
  decide +kernel
theorem c1655tlr_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655tlr.values = true := by
  decide +kernel
theorem c1655tl_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1655tll c1655tlr (by decide +kernel) c1655tll_closed c1655tlr_closed
theorem c1655trl_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655trl.values = true := by
  decide +kernel
theorem c1655trr_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655trr.values = true := by
  decide +kernel
theorem c1655tr_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c1655trl c1655trr (by decide +kernel) c1655trl_closed c1655trr_closed
theorem c1655t_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1655tl c1655tr (by decide +kernel) c1655tl_closed c1655tr_closed
noncomputable def c1655 : VerifiedNonhalting4 := ⟨c1655M,
  GhostNGram.check_neverHalts c1655M c1655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1655t_closed)⟩
noncomputable def c1656M : Machine 4 := unpackMachine4 17679593217
noncomputable def c1656tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f20f3c803cd03f3430320030403c1000c000f0033c000cd
noncomputable def c1656tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc0f33000fc033f0333800330ffc8000e003380333
noncomputable def c1656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c1656tl c1656tr
noncomputable def c1656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c1656t⟩
theorem c1656tl_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tl.values = true := by
  decide +kernel
theorem c1656tr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tr.values = true := by
  decide +kernel
theorem c1656t_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c1656tl c1656tr (by decide +kernel) c1656tl_closed c1656tr_closed
noncomputable def c1656 : VerifiedNonhalting4 := ⟨c1656M,
  GhostNGram.check_neverHalts c1656M c1656S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1656t_closed)⟩
noncomputable def c1657M : Machine 4 := unpackMachine4 17679649217
noncomputable def c1657tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcff70fd0ff4fc10f073c103f40c1cfc0ff033c003003c30f00fc30c1
noncomputable def c1657tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff03fc0cc03f03fcfce0f3b3cec33800e30380ce3338033
noncomputable def c1657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1657tl c1657tr
noncomputable def c1657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1657t⟩
theorem c1657tl_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657tl.values = true := by
  decide +kernel
theorem c1657tr_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657tr.values = true := by
  decide +kernel
theorem c1657t_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1657tl c1657tr (by decide +kernel) c1657tl_closed c1657tr_closed
noncomputable def c1657 : VerifiedNonhalting4 := ⟨c1657M,
  GhostNGram.check_neverHalts c1657M c1657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1657t_closed)⟩
noncomputable def c1658M : Machine 4 := unpackMachine4 17679681217
noncomputable def c1658t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00380ce00cc3c100c00f00304c32
noncomputable def c1658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1658t⟩
theorem c1658t_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658t.values = true := by
  decide +kernel
noncomputable def c1658 : VerifiedNonhalting4 := ⟨c1658M,
  GhostNGram.check_neverHalts c1658M c1658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1658t_closed)⟩
noncomputable def c1659M : Machine 4 := unpackMachine4 17679857217
noncomputable def c1659tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1cfc0ff00004cf000c00f0c3c03f0
noncomputable def c1659tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc83cdcf3400d0f073c13f040cd
noncomputable def c1659tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1659tll c1659tlr
noncomputable def c1659trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f3b3ce3f3b0ce0038c0e0338cce
noncomputable def c1659trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f03cf0f300fc0ff
noncomputable def c1659tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1659trl c1659trr
noncomputable def c1659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1659tl c1659tr
noncomputable def c1659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1659t⟩
theorem c1659tll_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659tll.values = true := by
  decide +kernel
theorem c1659tlr_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659tlr.values = true := by
  decide +kernel
theorem c1659tl_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1659tll c1659tlr (by decide +kernel) c1659tll_closed c1659tlr_closed
theorem c1659trl_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659trl.values = true := by
  decide +kernel
theorem c1659trr_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659trr.values = true := by
  decide +kernel
theorem c1659tr_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1659trl c1659trr (by decide +kernel) c1659trl_closed c1659trr_closed
theorem c1659t_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1659tl c1659tr (by decide +kernel) c1659tl_closed c1659tr_closed
noncomputable def c1659 : VerifiedNonhalting4 := ⟨c1659M,
  GhostNGram.check_neverHalts c1659M c1659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1659t_closed)⟩
noncomputable def c1660M : Machine 4 := unpackMachine4 17679889217
noncomputable def c1660tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c13304ff00fc33f003040f0c3c333000c03303cc0cf0
noncomputable def c1660tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3b00e3cc8cf23fc83cdcf340cdcf04fc1c334c32
noncomputable def c1660tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1660tll c1660tlr
noncomputable def c1660trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cc333cf38fce00cf0ce3338f0e0c3b30e03383ce
noncomputable def c1660trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffccfc0ffc3fc03fc0fc3f303cf0f3cfcc33f
noncomputable def c1660tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c1660trl c1660trr
noncomputable def c1660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1660tl c1660tr
noncomputable def c1660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1660t⟩
theorem c1660tll_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660tll.values = true := by
  decide +kernel
theorem c1660tlr_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660tlr.values = true := by
  decide +kernel
theorem c1660tl_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1660tll c1660tlr (by decide +kernel) c1660tll_closed c1660tlr_closed
theorem c1660trl_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660trl.values = true := by
  decide +kernel
theorem c1660trr_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660trr.values = true := by
  decide +kernel
theorem c1660tr_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c1660trl c1660trr (by decide +kernel) c1660trl_closed c1660trr_closed
theorem c1660t_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1660tl c1660tr (by decide +kernel) c1660tl_closed c1660tr_closed
noncomputable def c1660 : VerifiedNonhalting4 := ⟨c1660M,
  GhostNGram.check_neverHalts c1660M c1660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1660t_closed)⟩
noncomputable def c1661M : Machine 4 := unpackMachine4 17679905217
noncomputable def c1661tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f34cfcd00f3403c103f04c3cdcffc003f00ffc030f0000c000f0cc3c000c1
noncomputable def c1661tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0ecfc38300ecffc8000ecc03833f2ccfc83f32cc0c80f32cfcc83ff2
noncomputable def c1661tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1661tll c1661tlr
noncomputable def c1661trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300cc0cf3cff380fce0ff3800330cf3b3cce00f380cce0c33b30ce0f33b33ce
noncomputable def c1661trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff33ffc03ff033fcccff30ffccf3f003fcc03f33fcc003f03cfcc0ff
noncomputable def c1661tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50163) c1661trl c1661trr
noncomputable def c1661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c1661tl c1661tr
noncomputable def c1661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c1661t⟩
theorem c1661tll_closed : every (GhostNGram.checkLocal c1661M c1661S 2) c1661tll.values = true := by
  decide +kernel
theorem c1661tlr_closed : every (GhostNGram.checkLocal c1661M c1661S 2) c1661tlr.values = true := by
  decide +kernel
theorem c1661tl_closed : every (GhostNGram.checkLocal c1661M c1661S 2) c1661tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1661tll c1661tlr (by decide +kernel) c1661tll_closed c1661tlr_closed
theorem c1661trl_closed : every (GhostNGram.checkLocal c1661M c1661S 2) c1661trl.values = true := by
  decide +kernel
theorem c1661trr_closed : every (GhostNGram.checkLocal c1661M c1661S 2) c1661trr.values = true := by
  decide +kernel
theorem c1661tr_closed : every (GhostNGram.checkLocal c1661M c1661S 2) c1661tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50163) c1661trl c1661trr (by decide +kernel) c1661trl_closed c1661trr_closed
theorem c1661t_closed : every (GhostNGram.checkLocal c1661M c1661S 2) c1661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c1661tl c1661tr (by decide +kernel) c1661tl_closed c1661tr_closed
noncomputable def c1661 : VerifiedNonhalting4 := ⟨c1661M,
  GhostNGram.check_neverHalts c1661M c1661S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1661t_closed)⟩
noncomputable def c1662M : Machine 4 := unpackMachine4 17679969217
noncomputable def c1662tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc320ff73fdcf070c10f04fc13fc03f0cfc30f000c00f033c00c1
noncomputable def c1662tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffc0ff03300fc0ff3f383cecf3b0ce30380ce3338033
noncomputable def c1662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1662tl c1662tr
noncomputable def c1662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1662t⟩
theorem c1662tl_closed : every (GhostNGram.checkLocal c1662M c1662S 1) c1662tl.values = true := by
  decide +kernel
theorem c1662tr_closed : every (GhostNGram.checkLocal c1662M c1662S 1) c1662tr.values = true := by
  decide +kernel
theorem c1662t_closed : every (GhostNGram.checkLocal c1662M c1662S 1) c1662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1662tl c1662tr (by decide +kernel) c1662tl_closed c1662tr_closed
noncomputable def c1662 : VerifiedNonhalting4 := ⟨c1662M,
  GhostNGram.check_neverHalts c1662M c1662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1662t_closed)⟩
noncomputable def c1663M : Machine 4 := unpackMachine4 17679985217
noncomputable def c1663tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fd0030403c103f0730f0000c000f00c3c00ff0
noncomputable def c1663tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xce00038300ecc0383ff20c0cb303203fcb3ff2
noncomputable def c1663tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c1663tll c1663tlr
noncomputable def c1663trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0330ff3b3fce000cf33cecc33803ce0cf380fce
noncomputable def c1663trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffcc3ff03ffcc0ff000fcc03f003fc03ff
noncomputable def c1663tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4083) c1663trl c1663trr
noncomputable def c1663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c1663tl c1663tr
noncomputable def c1663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1663t⟩
theorem c1663tll_closed : every (GhostNGram.checkLocal c1663M c1663S 2) c1663tll.values = true := by
  decide +kernel
theorem c1663tlr_closed : every (GhostNGram.checkLocal c1663M c1663S 2) c1663tlr.values = true := by
  decide +kernel
theorem c1663tl_closed : every (GhostNGram.checkLocal c1663M c1663S 2) c1663tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c1663tll c1663tlr (by decide +kernel) c1663tll_closed c1663tlr_closed
theorem c1663trl_closed : every (GhostNGram.checkLocal c1663M c1663S 2) c1663trl.values = true := by
  decide +kernel
theorem c1663trr_closed : every (GhostNGram.checkLocal c1663M c1663S 2) c1663trr.values = true := by
  decide +kernel
theorem c1663tr_closed : every (GhostNGram.checkLocal c1663M c1663S 2) c1663tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4083) c1663trl c1663trr (by decide +kernel) c1663trl_closed c1663trr_closed
theorem c1663t_closed : every (GhostNGram.checkLocal c1663M c1663S 2) c1663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c1663tl c1663tr (by decide +kernel) c1663tl_closed c1663tr_closed
noncomputable def c1663 : VerifiedNonhalting4 := ⟨c1663M,
  GhostNGram.check_neverHalts c1663M c1663S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1663t_closed)⟩
noncomputable def c1664M : Machine 4 := unpackMachine4 18956801237
noncomputable def c1664t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3300fc00e033803303300c100c00f000303c1
noncomputable def c1664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1664t⟩
theorem c1664t_closed : every (GhostNGram.checkLocal c1664M c1664S 1) c1664t.values = true := by
  decide +kernel
noncomputable def c1664 : VerifiedNonhalting4 := ⟨c1664M,
  GhostNGram.check_neverHalts c1664M c1664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1664t_closed)⟩
noncomputable def c1665M : Machine 4 := unpackMachine4 18956809257
noncomputable def c1665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3300fc00e033803303043c100c00f0033000d
noncomputable def c1665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1665t⟩
theorem c1665t_closed : every (GhostNGram.checkLocal c1665M c1665S 1) c1665t.values = true := by
  decide +kernel
noncomputable def c1665 : VerifiedNonhalting4 := ⟨c1665M,
  GhostNGram.check_neverHalts c1665M c1665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1665t_closed)⟩
noncomputable def c1666M : Machine 4 := unpackMachine4 18956849257
noncomputable def c1666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3300fc00e033803303043c100c00f0033000d
noncomputable def c1666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1666t⟩
theorem c1666t_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666t.values = true := by
  decide +kernel
noncomputable def c1666 : VerifiedNonhalting4 := ⟨c1666M,
  GhostNGram.check_neverHalts c1666M c1666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1666t_closed)⟩
noncomputable def c1667M : Machine 4 := unpackMachine4 18956801277
noncomputable def c1667t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0ce00ccc3303043c100c00f0033000e
noncomputable def c1667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1667t⟩
theorem c1667t_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667t.values = true := by
  decide +kernel
noncomputable def c1667 : VerifiedNonhalting4 := ⟨c1667M,
  GhostNGram.check_neverHalts c1667M c1667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1667t_closed)⟩
noncomputable def c1668M : Machine 4 := unpackMachine4 18956801337
noncomputable def c1668tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0c0333c0c0c30f0c0fc000c00c033003c0c0c
noncomputable def c1668tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce00cc00e0c380ceff300c1f3303cc3f303c1
noncomputable def c1668tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c1668tll c1668tlr
noncomputable def c1668trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff300ffcf30fccff3fccc0f3f0cc3333ccccf3
noncomputable def c1668trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0fff0fc33f3cfccff
noncomputable def c1668tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c1668trl c1668trr
noncomputable def c1668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1668tl c1668tr
noncomputable def c1668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1668t⟩
theorem c1668tll_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668tll.values = true := by
  decide +kernel
theorem c1668tlr_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668tlr.values = true := by
  decide +kernel
theorem c1668tl_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c1668tll c1668tlr (by decide +kernel) c1668tll_closed c1668tlr_closed
theorem c1668trl_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668trl.values = true := by
  decide +kernel
theorem c1668trr_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668trr.values = true := by
  decide +kernel
theorem c1668tr_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c1668trl c1668trr (by decide +kernel) c1668trl_closed c1668trr_closed
theorem c1668t_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1668tl c1668tr (by decide +kernel) c1668tl_closed c1668tr_closed
noncomputable def c1668 : VerifiedNonhalting4 := ⟨c1668M,
  GhostNGram.check_neverHalts c1668M c1668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1668t_closed)⟩
noncomputable def c1669M : Machine 4 := unpackMachine4 18956961357
noncomputable def c1669t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f00ccc33003800203080ce03040010c0400c00c00f003303c1
noncomputable def c1669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1669t⟩
theorem c1669t_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669t.values = true := by
  decide +kernel
noncomputable def c1669 : VerifiedNonhalting4 := ⟨c1669M,
  GhostNGram.check_neverHalts c1669M c1669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1669t_closed)⟩
noncomputable def c1670M : Machine 4 := unpackMachine4 18957281357
noncomputable def c1670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc03f00380ce00cc0c10f040cc00c00f00c040c2
noncomputable def c1670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1670t⟩
theorem c1670t_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670t.values = true := by
  decide +kernel
noncomputable def c1670 : VerifiedNonhalting4 := ⟨c1670M,
  GhostNGram.check_neverHalts c1670M c1670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1670t_closed)⟩
noncomputable def c1671M : Machine 4 := unpackMachine4 18957441357
noncomputable def c1671t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc03f00380ce00cc0c10f040cc00c00f00c040c2
noncomputable def c1671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1671t⟩
theorem c1671t_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671t.values = true := by
  decide +kernel
noncomputable def c1671 : VerifiedNonhalting4 := ⟨c1671M,
  GhostNGram.check_neverHalts c1671M c1671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1671t_closed)⟩
noncomputable def c1672M : Machine 4 := unpackMachine4 18957921357
noncomputable def c1672t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc03f00380ce00cc0c10f040cc00c00f00c040c2
noncomputable def c1672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1672t⟩
theorem c1672t_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672t.values = true := by
  decide +kernel
noncomputable def c1672 : VerifiedNonhalting4 := ⟨c1672M,
  GhostNGram.check_neverHalts c1672M c1672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1672t_closed)⟩
noncomputable def c1673M : Machine 4 := unpackMachine4 18958081357
noncomputable def c1673tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0100f300fcc00c0400cc000c000f0033c00ccc
noncomputable def c1673tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc2003080cc200f08030200f040002030080f02
noncomputable def c1673tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1673tll c1673tlr
noncomputable def c1673trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3333030cc3c3300ccc00330303800ce033383033
noncomputable def c1673trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f000fc0c3f00cfc33f30fccc30f30f3cc3ff3
noncomputable def c1673tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3891) c1673trl c1673trr
noncomputable def c1673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c1673tl c1673tr
noncomputable def c1673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c1673t⟩
theorem c1673tll_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673tll.values = true := by
  decide +kernel
theorem c1673tlr_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673tlr.values = true := by
  decide +kernel
theorem c1673tl_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1673tll c1673tlr (by decide +kernel) c1673tll_closed c1673tlr_closed
theorem c1673trl_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673trl.values = true := by
  decide +kernel
theorem c1673trr_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673trr.values = true := by
  decide +kernel
theorem c1673tr_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3891) c1673trl c1673trr (by decide +kernel) c1673trl_closed c1673trr_closed
theorem c1673t_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c1673tl c1673tr (by decide +kernel) c1673tl_closed c1673tr_closed
noncomputable def c1673 : VerifiedNonhalting4 := ⟨c1673M,
  GhostNGram.check_neverHalts c1673M c1673S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1673t_closed)⟩
noncomputable def c1674M : Machine 4 := unpackMachine4 18958241357
noncomputable def c1674tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf080fc20030800c100f040cc200c0403cc03f300cf0000c000f0003300f01
noncomputable def c1674tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f03cfc3ff30f3cc33f3000fc033303ccc0033003380cce0c0cc30f3
noncomputable def c1674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c1674tl c1674tr
noncomputable def c1674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c1674t⟩
theorem c1674tl_closed : every (GhostNGram.checkLocal c1674M c1674S 2) c1674tl.values = true := by
  decide +kernel
theorem c1674tr_closed : every (GhostNGram.checkLocal c1674M c1674S 2) c1674tr.values = true := by
  decide +kernel
theorem c1674t_closed : every (GhostNGram.checkLocal c1674M c1674S 2) c1674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c1674tl c1674tr (by decide +kernel) c1674tl_closed c1674tr_closed
noncomputable def c1674 : VerifiedNonhalting4 := ⟨c1674M,
  GhostNGram.check_neverHalts c1674M c1674S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1674t_closed)⟩
noncomputable def c1675M : Machine 4 := unpackMachine4 18959521357
noncomputable def c1675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc03f00380ce00cc0c10f040cc00c00f00c040f2
noncomputable def c1675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1675t⟩
theorem c1675t_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675t.values = true := by
  decide +kernel
noncomputable def c1675 : VerifiedNonhalting4 := ⟨c1675M,
  GhostNGram.check_neverHalts c1675M c1675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1675t_closed)⟩
noncomputable def c1676M : Machine 4 := unpackMachine4 18959681357
noncomputable def c1676t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cc003f003380ff2000380033003c800c100f0400cc000c000f000c0403f2
noncomputable def c1676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c1676t⟩
theorem c1676t_closed : every (GhostNGram.checkLocal c1676M c1676S 2) c1676t.values = true := by
  decide +kernel
noncomputable def c1676 : VerifiedNonhalting4 := ⟨c1676M,
  GhostNGram.check_neverHalts c1676M c1676S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1676t_closed)⟩
noncomputable def c1677M : Machine 4 := unpackMachine4 18956961377
noncomputable def c1677t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3300fc00e033803303043c100c00f00330302
noncomputable def c1677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1677t⟩
theorem c1677t_closed : every (GhostNGram.checkLocal c1677M c1677S 1) c1677t.values = true := by
  decide +kernel
noncomputable def c1677 : VerifiedNonhalting4 := ⟨c1677M,
  GhostNGram.check_neverHalts c1677M c1677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1677t_closed)⟩
noncomputable def c1678M : Machine 4 := unpackMachine4 18957121377
noncomputable def c1678t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3300fc00e033803303043c100c00f00330302
noncomputable def c1678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1678t⟩
theorem c1678t_closed : every (GhostNGram.checkLocal c1678M c1678S 1) c1678t.values = true := by
  decide +kernel
noncomputable def c1678 : VerifiedNonhalting4 := ⟨c1678M,
  GhostNGram.check_neverHalts c1678M c1678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1678t_closed)⟩
noncomputable def c1679M : Machine 4 := unpackMachine4 18957281377
noncomputable def c1679t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc03f00380ce00cc3c10c080cc00c00f003040c2
noncomputable def c1679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1679t⟩
theorem c1679t_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679t.values = true := by
  decide +kernel
noncomputable def c1679 : VerifiedNonhalting4 := ⟨c1679M,
  GhostNGram.check_neverHalts c1679M c1679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1679t_closed)⟩
noncomputable def c1680M : Machine 4 := unpackMachine4 18957441377
noncomputable def c1680tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3803c103f0403020033030cc000c000f000fc000c1
noncomputable def c1680tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff003cc003f0c0fc30330033803ce000ccf033
noncomputable def c1680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 782) c1680tl c1680tr
noncomputable def c1680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1680t⟩
theorem c1680tl_closed : every (GhostNGram.checkLocal c1680M c1680S 2) c1680tl.values = true := by
  decide +kernel
theorem c1680tr_closed : every (GhostNGram.checkLocal c1680M c1680S 2) c1680tr.values = true := by
  decide +kernel
theorem c1680t_closed : every (GhostNGram.checkLocal c1680M c1680S 2) c1680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 782) c1680tl c1680tr (by decide +kernel) c1680tl_closed c1680tr_closed
noncomputable def c1680 : VerifiedNonhalting4 := ⟨c1680M,
  GhostNGram.check_neverHalts c1680M c1680S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1680t_closed)⟩
noncomputable def c1681M : Machine 4 := unpackMachine4 18957761377
noncomputable def c1681tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33380c0e003380f0200f040302000380fcc0333003cc033c00030030c000f00033000c1
noncomputable def c1681tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3f030fc033f0ffcc3cf30cfcc003f0fccc333303ccc3c330c0cc0c3300ccc30f3
noncomputable def c1681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c1681tl c1681tr
noncomputable def c1681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c1681t⟩
theorem c1681tl_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681tl.values = true := by
  decide +kernel
theorem c1681tr_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681tr.values = true := by
  decide +kernel
theorem c1681t_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c1681tl c1681tr (by decide +kernel) c1681tl_closed c1681tr_closed
noncomputable def c1681 : VerifiedNonhalting4 := ⟨c1681M,
  GhostNGram.check_neverHalts c1681M c1681S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1681t_closed)⟩
noncomputable def c1682M : Machine 4 := unpackMachine4 18957921377
noncomputable def c1682t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cc003f0003800ce000cc00c100f0400cc000c000f0030040302
noncomputable def c1682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c1682t⟩
theorem c1682t_closed : every (GhostNGram.checkLocal c1682M c1682S 2) c1682t.values = true := by
  decide +kernel
noncomputable def c1682 : VerifiedNonhalting4 := ⟨c1682M,
  GhostNGram.check_neverHalts c1682M c1682S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1682t_closed)⟩
noncomputable def c1683M : Machine 4 := unpackMachine4 18958081377
noncomputable def c1683tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x338000e030380302000080c0203c0800c100f300fcc003300030003c00cf00333003c1
noncomputable def c1683tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cfc0c3f00cfc3ff30f3cc33f3000fc3f330cccc0f330f0cc00330c0cc0c3300ccc30f3
noncomputable def c1683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3278) c1683tl c1683tr
noncomputable def c1683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c1683t⟩
theorem c1683tl_closed : every (GhostNGram.checkLocal c1683M c1683S 2) c1683tl.values = true := by
  decide +kernel
theorem c1683tr_closed : every (GhostNGram.checkLocal c1683M c1683S 2) c1683tr.values = true := by
  decide +kernel
theorem c1683t_closed : every (GhostNGram.checkLocal c1683M c1683S 2) c1683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3278) c1683tl c1683tr (by decide +kernel) c1683tl_closed c1683tr_closed
noncomputable def c1683 : VerifiedNonhalting4 := ⟨c1683M,
  GhostNGram.check_neverHalts c1683M c1683S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1683t_closed)⟩
noncomputable def c1684M : Machine 4 := unpackMachine4 18958241377
noncomputable def c1684tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcce0303800ce03c0803c100c08000e03f300ccc00f300cf0000c000f00033000c1
noncomputable def c1684tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3f030fc033f0ffcc3cf30cfcc003f0fccc333303ccc3c330c0cc0c3300ccc30f3
noncomputable def c1684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c1684tl c1684tr
noncomputable def c1684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c1684t⟩
theorem c1684tl_closed : every (GhostNGram.checkLocal c1684M c1684S 2) c1684tl.values = true := by
  decide +kernel
theorem c1684tr_closed : every (GhostNGram.checkLocal c1684M c1684S 2) c1684tr.values = true := by
  decide +kernel
theorem c1684t_closed : every (GhostNGram.checkLocal c1684M c1684S 2) c1684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c1684tl c1684tr (by decide +kernel) c1684tl_closed c1684tr_closed
noncomputable def c1684 : VerifiedNonhalting4 := ⟨c1684M,
  GhostNGram.check_neverHalts c1684M c1684S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1684t_closed)⟩
noncomputable def c1685M : Machine 4 := unpackMachine4 18958721377
noncomputable def c1685tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf04fc13307cc10f070cc03070f000c00f003330c1
noncomputable def c1685tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3300fc0cec338033fcc800e0ccb3323ccb00e
noncomputable def c1685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1685tl c1685tr
noncomputable def c1685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1685t⟩
theorem c1685tl_closed : every (GhostNGram.checkLocal c1685M c1685S 1) c1685tl.values = true := by
  decide +kernel
theorem c1685tr_closed : every (GhostNGram.checkLocal c1685M c1685S 1) c1685tr.values = true := by
  decide +kernel
theorem c1685t_closed : every (GhostNGram.checkLocal c1685M c1685S 1) c1685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1685tl c1685tr (by decide +kernel) c1685tl_closed c1685tr_closed
noncomputable def c1685 : VerifiedNonhalting4 := ⟨c1685M,
  GhostNGram.check_neverHalts c1685M c1685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1685t_closed)⟩
noncomputable def c1686M : Machine 4 := unpackMachine4 18959041377
noncomputable def c1686tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc800c100f0403cc000c000f0003300fcc
noncomputable def c1686tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc33f30ffcc30330003800ce000cc30f3
noncomputable def c1686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c1686tl c1686tr
noncomputable def c1686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c1686t⟩
theorem c1686tl_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686tl.values = true := by
  decide +kernel
theorem c1686tr_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686tr.values = true := by
  decide +kernel
theorem c1686t_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c1686tl c1686tr (by decide +kernel) c1686tl_closed c1686tr_closed
noncomputable def c1686 : VerifiedNonhalting4 := ⟨c1686M,
  GhostNGram.check_neverHalts c1686M c1686S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1686t_closed)⟩
noncomputable def c1687M : Machine 4 := unpackMachine4 18959361377
noncomputable def c1687tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf320003800c100f0403320033003cc000c000f0033c00fcc
noncomputable def c1687tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc3ff3000fc033f0c3cc3cf30333800330c0cc33f3
noncomputable def c1687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c1687tl c1687tr
noncomputable def c1687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c1687t⟩
theorem c1687tl_closed : every (GhostNGram.checkLocal c1687M c1687S 2) c1687tl.values = true := by
  decide +kernel
theorem c1687tr_closed : every (GhostNGram.checkLocal c1687M c1687S 2) c1687tr.values = true := by
  decide +kernel
theorem c1687t_closed : every (GhostNGram.checkLocal c1687M c1687S 2) c1687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c1687tl c1687tr (by decide +kernel) c1687tl_closed c1687tr_closed
noncomputable def c1687 : VerifiedNonhalting4 := ⟨c1687M,
  GhostNGram.check_neverHalts c1687M c1687S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1687t_closed)⟩
noncomputable def c1688M : Machine 4 := unpackMachine4 18959521377
noncomputable def c1688tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc80cc100f040fc10033030cc000c000f000fc000c1
noncomputable def c1688tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc00f3000fc303f000cc303300c3800ce00f38f033
noncomputable def c1688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c1688tl c1688tr
noncomputable def c1688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 2 3 2 0xc0), c1688t⟩
theorem c1688tl_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688tl.values = true := by
  decide +kernel
theorem c1688tr_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688tr.values = true := by
  decide +kernel
theorem c1688t_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c1688tl c1688tr (by decide +kernel) c1688tl_closed c1688tr_closed
noncomputable def c1688 : VerifiedNonhalting4 := ⟨c1688M,
  GhostNGram.check_neverHalts c1688M c1688S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1688t_closed)⟩
noncomputable def c1689M : Machine 4 := unpackMachine4 18959681377
noncomputable def c1689tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc80ff200cc80f32033c80fcc0030400cc000c000f000f3003c1
noncomputable def c1689tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f03cfc33f30ffcc003f0c0cc30f3003380cce000cc3cf3
noncomputable def c1689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c1689tl c1689tr
noncomputable def c1689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c1689t⟩
theorem c1689tl_closed : every (GhostNGram.checkLocal c1689M c1689S 2) c1689tl.values = true := by
  decide +kernel
theorem c1689tr_closed : every (GhostNGram.checkLocal c1689M c1689S 2) c1689tr.values = true := by
  decide +kernel
theorem c1689t_closed : every (GhostNGram.checkLocal c1689M c1689S 2) c1689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c1689tl c1689tr (by decide +kernel) c1689tl_closed c1689tr_closed
noncomputable def c1689 : VerifiedNonhalting4 := ⟨c1689M,
  GhostNGram.check_neverHalts c1689M c1689S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1689t_closed)⟩
noncomputable def c1690M : Machine 4 := unpackMachine4 18956801397
noncomputable def c1690tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccf3303cc3f300cc00c00f00fc0ccc
noncomputable def c1690tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33300ccc33f0cc0ce0f0400e0c383ce
noncomputable def c1690tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1690tll c1690tlr
noncomputable def c1690trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f3fcfff300ffcf3fccc0f333cc3f3
noncomputable def c1690trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0cfcf3ffcfccff
noncomputable def c1690tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c1690trl c1690trr
noncomputable def c1690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c1690tl c1690tr
noncomputable def c1690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1690t⟩
theorem c1690tll_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690tll.values = true := by
  decide +kernel
theorem c1690tlr_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690tlr.values = true := by
  decide +kernel
theorem c1690tl_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1690tll c1690tlr (by decide +kernel) c1690tll_closed c1690tlr_closed
theorem c1690trl_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690trl.values = true := by
  decide +kernel
theorem c1690trr_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690trr.values = true := by
  decide +kernel
theorem c1690tr_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c1690trl c1690trr (by decide +kernel) c1690trl_closed c1690trr_closed
theorem c1690t_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c1690tl c1690tr (by decide +kernel) c1690tl_closed c1690tr_closed
noncomputable def c1690 : VerifiedNonhalting4 := ⟨c1690M,
  GhostNGram.check_neverHalts c1690M c1690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1690t_closed)⟩
noncomputable def c1691M : Machine 4 := unpackMachine4 18956945437
noncomputable def c1691tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff073c13f070c1f3f00c10f070fcf0f00fcc3c0030f0c00f030f0cfc
noncomputable def c1691tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff30fc0fff0cc03330cc03f3f383cecf380cef3f400ec33bfce
noncomputable def c1691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1691tl c1691tr
noncomputable def c1691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1691t⟩
theorem c1691tl_closed : every (GhostNGram.checkLocal c1691M c1691S 1) c1691tl.values = true := by
  decide +kernel
theorem c1691tr_closed : every (GhostNGram.checkLocal c1691M c1691S 1) c1691tr.values = true := by
  decide +kernel
theorem c1691t_closed : every (GhostNGram.checkLocal c1691M c1691S 1) c1691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1691tl c1691tr (by decide +kernel) c1691tl_closed c1691tr_closed
noncomputable def c1691 : VerifiedNonhalting4 := ⟨c1691M,
  GhostNGram.check_neverHalts c1691M c1691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1691t_closed)⟩
noncomputable def c1692M : Machine 4 := unpackMachine4 18956809457
noncomputable def c1692tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf040c1c304cc1c3c00fc00c303003c30fc
noncomputable def c1692tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc33803330cf00e3f04c0d00380ce
noncomputable def c1692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1692tl c1692tr
noncomputable def c1692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1692t⟩
theorem c1692tl_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692tl.values = true := by
  decide +kernel
theorem c1692tr_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692tr.values = true := by
  decide +kernel
theorem c1692t_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1692tl c1692tr (by decide +kernel) c1692tl_closed c1692tr_closed
noncomputable def c1692 : VerifiedNonhalting4 := ⟨c1692M,
  GhostNGram.check_neverHalts c1692M c1692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1692t_closed)⟩
noncomputable def c1693M : Machine 4 := unpackMachine4 18956865457
noncomputable def c1693t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3300fc00e033803303043c100c00f003f0c0d
noncomputable def c1693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1693t⟩
theorem c1693t_closed : every (GhostNGram.checkLocal c1693M c1693S 1) c1693t.values = true := by
  decide +kernel
noncomputable def c1693 : VerifiedNonhalting4 := ⟨c1693M,
  GhostNGram.check_neverHalts c1693M c1693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1693t_closed)⟩
noncomputable def c1694M : Machine 4 := unpackMachine4 18956809477
noncomputable def c1694t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cc03f00ccc0e033b0330f340c10f04cf000c00f003f000e
noncomputable def c1694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1694t⟩
theorem c1694t_closed : every (GhostNGram.checkLocal c1694M c1694S 1) c1694t.values = true := by
  decide +kernel
noncomputable def c1694 : VerifiedNonhalting4 := ⟨c1694M,
  GhostNGram.check_neverHalts c1694M c1694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1694t_closed)⟩
noncomputable def c1695M : Machine 4 := unpackMachine4 18956889477
noncomputable def c1695tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff7cfc03043c1f3c00fc00c00f033c0cfc
noncomputable def c1695tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00cf03330cfc0efff400e30380ce
noncomputable def c1695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1695tl c1695tr
noncomputable def c1695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1695t⟩
theorem c1695tl_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695tl.values = true := by
  decide +kernel
theorem c1695tr_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695tr.values = true := by
  decide +kernel
theorem c1695t_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1695tl c1695tr (by decide +kernel) c1695tl_closed c1695tr_closed
noncomputable def c1695 : VerifiedNonhalting4 := ⟨c1695M,
  GhostNGram.check_neverHalts c1695M c1695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1695t_closed)⟩
noncomputable def c1696M : Machine 4 := unpackMachine4 18956801537
noncomputable def c1696tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe03380c13ff3ffc0f04cfcf3f03f000c00f003f03fc
noncomputable def c1696tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0ffc3300ccc3300fc0ff
noncomputable def c1696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c1696tl c1696tr
noncomputable def c1696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1696t⟩
theorem c1696tl_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696tl.values = true := by
  decide +kernel
theorem c1696tr_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696tr.values = true := by
  decide +kernel
theorem c1696t_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c1696tl c1696tr (by decide +kernel) c1696tl_closed c1696tr_closed
noncomputable def c1696 : VerifiedNonhalting4 := ⟨c1696M,
  GhostNGram.check_neverHalts c1696M c1696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1696t_closed)⟩
noncomputable def c1697M : Machine 4 := unpackMachine4 18956801557
noncomputable def c1697t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0ce00ccc3303043c100c00f003f000e
noncomputable def c1697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1697t⟩
theorem c1697t_closed : every (GhostNGram.checkLocal c1697M c1697S 1) c1697t.values = true := by
  decide +kernel
noncomputable def c1697 : VerifiedNonhalting4 := ⟨c1697M,
  GhostNGram.check_neverHalts c1697M c1697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1697t_closed)⟩
noncomputable def c1698M : Machine 4 := unpackMachine4 18957281577
noncomputable def c1698t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3300fc00e033803303043c100c00f003f03c2
noncomputable def c1698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1698t⟩
theorem c1698t_closed : every (GhostNGram.checkLocal c1698M c1698S 1) c1698t.values = true := by
  decide +kernel
noncomputable def c1698 : VerifiedNonhalting4 := ⟨c1698M,
  GhostNGram.check_neverHalts c1698M c1698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1698t_closed)⟩
noncomputable def c1699M : Machine 4 := unpackMachine4 18957761577
noncomputable def c1699tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd696001f3711758007cdcbe96001f3700001f346b80000000060000200079a000087cc66800e40007cdc
noncomputable def c1699tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbeb403e74b9c8b80f9d2e45f403e74b8002000040e00019a3480400000f3711000198cdc4400700f9a22
noncomputable def c1699tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c1699tll c1699tlr
noncomputable def c1699trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3900002e7eebb8000383d2ee0000e0c044000038300087cd10d8007000744e001c7cc5139c8b8000383
noncomputable def c1699trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd6b4001d79d17d00075e7beb4001d79c04400f98d3be960002e7f5a58000b9f039003e6f1dc8b80075e7
noncomputable def c1699tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1199772273567) c1699trl c1699trr
noncomputable def c1699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3688572624174) c1699tl c1699tr
noncomputable def c1699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf93e687cc40038000), (unpackWindows 11 3 5 0x1ad6afad22fa722e003b5a5df4b45d607200020000), c1699t⟩
theorem c1699tll_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699tll.values = true := by
  decide +kernel
theorem c1699tlr_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699tlr.values = true := by
  decide +kernel
theorem c1699tl_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c1699tll c1699tlr (by decide +kernel) c1699tll_closed c1699tlr_closed
theorem c1699trl_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699trl.values = true := by
  decide +kernel
theorem c1699trr_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699trr.values = true := by
  decide +kernel
theorem c1699tr_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1199772273567) c1699trl c1699trr (by decide +kernel) c1699trl_closed c1699trr_closed
theorem c1699t_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3688572624174) c1699tl c1699tr (by decide +kernel) c1699tl_closed c1699tr_closed
noncomputable def c1699 : VerifiedNonhalting4 := ⟨c1699M,
  GhostNGram.check_neverHalts c1699M c1699S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1699t_closed)⟩
noncomputable def c1700M : Machine 4 := unpackMachine4 18957921577
noncomputable def c1700t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cc003f0003800ce000cc00c100f0400fc000c000f003c0403c2
noncomputable def c1700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c1700t⟩
theorem c1700t_closed : every (GhostNGram.checkLocal c1700M c1700S 2) c1700t.values = true := by
  decide +kernel
noncomputable def c1700 : VerifiedNonhalting4 := ⟨c1700M,
  GhostNGram.check_neverHalts c1700M c1700S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1700t_closed)⟩
noncomputable def c1701M : Machine 4 := unpackMachine4 18958081577
noncomputable def c1701tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f08000e03c0800020300803c2003040cfc03ff00cf0000c000f0003f003c1
noncomputable def c1701tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3f03cfc3ff30fccc33f3000fc0c330f0cc0033003380cce0c0cc0f33
noncomputable def c1701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3086) c1701tl c1701tr
noncomputable def c1701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 1 3 2 0x0), c1701t⟩
theorem c1701tl_closed : every (GhostNGram.checkLocal c1701M c1701S 2) c1701tl.values = true := by
  decide +kernel
theorem c1701tr_closed : every (GhostNGram.checkLocal c1701M c1701S 2) c1701tr.values = true := by
  decide +kernel
theorem c1701t_closed : every (GhostNGram.checkLocal c1701M c1701S 2) c1701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3086) c1701tl c1701tr (by decide +kernel) c1701tl_closed c1701tr_closed
noncomputable def c1701 : VerifiedNonhalting4 := ⟨c1701M,
  GhostNGram.check_neverHalts c1701M c1701S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1701t_closed)⟩
noncomputable def c1702M : Machine 4 := unpackMachine4 18958241577
noncomputable def c1702tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc20030403c100f0800fc000c000f0033c00ffc
noncomputable def c1702tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f0cfcc3ff3000fc3033003380cce000cc0f33
noncomputable def c1702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c1702tl c1702tr
noncomputable def c1702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 1 3 2 0x0), c1702t⟩
theorem c1702tl_closed : every (GhostNGram.checkLocal c1702M c1702S 2) c1702tl.values = true := by
  decide +kernel
theorem c1702tr_closed : every (GhostNGram.checkLocal c1702M c1702S 2) c1702tr.values = true := by
  decide +kernel
theorem c1702t_closed : every (GhostNGram.checkLocal c1702M c1702S 2) c1702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c1702tl c1702tr (by decide +kernel) c1702tl_closed c1702tr_closed
noncomputable def c1702 : VerifiedNonhalting4 := ⟨c1702M,
  GhostNGram.check_neverHalts c1702M c1702S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1702t_closed)⟩
noncomputable def c1703M : Machine 4 := unpackMachine4 18958881577
noncomputable def c1703tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff043f20f073c13f070fc03070f000c00f003f30c1
noncomputable def c1703tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0ffcce00ccc33033b0ce3fcbff20038cce
noncomputable def c1703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1703tl c1703tr
noncomputable def c1703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1703t⟩
theorem c1703tl_closed : every (GhostNGram.checkLocal c1703M c1703S 1) c1703tl.values = true := by
  decide +kernel
theorem c1703tr_closed : every (GhostNGram.checkLocal c1703M c1703S 1) c1703tr.values = true := by
  decide +kernel
theorem c1703t_closed : every (GhostNGram.checkLocal c1703M c1703S 1) c1703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1703tl c1703tr (by decide +kernel) c1703tl_closed c1703tr_closed
noncomputable def c1703 : VerifiedNonhalting4 := ⟨c1703M,
  GhostNGram.check_neverHalts c1703M c1703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1703t_closed)⟩
noncomputable def c1704M : Machine 4 := unpackMachine4 18959361577
noncomputable def c1704tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x23ad00f9d2e222203e74b911d00f9d2e0008000103800066ad201000003cdc4400700f9aa2d696001f3711158007cdc8e96001f3700001f356b80000000060000200079a00390001f3700000003201
noncomputable def c1704tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x35ad00075e74474001d79e3ad00075e7011003e635e3a58000b9fd6960002e7c88880075e703900002e7e2bb8000383d2ee0000e0c044000038300087cd50d8007000744e722e0000e0d1158000b9f
noncomputable def c1704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3688572624174) c1704tl c1704tr
noncomputable def c1704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1f27cd40038000), (unpackWindows 12 3 5 0xd6b51d6911d1111001dad2e3a5a22b039002200020000), c1704t⟩
theorem c1704tl_closed : every (GhostNGram.checkLocal c1704M c1704S 2) c1704tl.values = true := by
  decide +kernel
theorem c1704tr_closed : every (GhostNGram.checkLocal c1704M c1704S 2) c1704tr.values = true := by
  decide +kernel
theorem c1704t_closed : every (GhostNGram.checkLocal c1704M c1704S 2) c1704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3688572624174) c1704tl c1704tr (by decide +kernel) c1704tl_closed c1704tr_closed
noncomputable def c1704 : VerifiedNonhalting4 := ⟨c1704M,
  GhostNGram.check_neverHalts c1704M c1704S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1704t_closed)⟩
noncomputable def c1705M : Machine 4 := unpackMachine4 18959521577
noncomputable def c1705tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc803c103f0430fc000c000f0003f000c1
noncomputable def c1705tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc003f0c0fc30330033803ce000ccf033
noncomputable def c1705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c1705tl c1705tr
noncomputable def c1705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1705t⟩
theorem c1705tl_closed : every (GhostNGram.checkLocal c1705M c1705S 2) c1705tl.values = true := by
  decide +kernel
theorem c1705tr_closed : every (GhostNGram.checkLocal c1705M c1705S 2) c1705tr.values = true := by
  decide +kernel
theorem c1705t_closed : every (GhostNGram.checkLocal c1705M c1705S 2) c1705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c1705tl c1705tr (by decide +kernel) c1705tl_closed c1705tr_closed
noncomputable def c1705 : VerifiedNonhalting4 := ⟨c1705M,
  GhostNGram.check_neverHalts c1705M c1705S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1705t_closed)⟩
noncomputable def c1706M : Machine 4 := unpackMachine4 18959841577
noncomputable def c1706tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8eb403e74b917880f9d2ebc7403e74b800266af40e000003cd844002000040e001803e6a8800000032018e96001f3735a58007cdc0310001f370000000018000019abc60000200079a0bc56001f37000055e3201
noncomputable def c1706tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xd6b4001d79ef1d00075e78eb4001d79c88b80f98d700007cd5ecc0441f35bbf45e2001d79e3a58000b9f03100002e7ef158000b9f8aee0000e0c006000744e01100000e0d88b8000383d2ee0000e0f5a58000b9f
noncomputable def c1706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3688572624174) c1706tl c1706tr
noncomputable def c1706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf93e6b9abc0038000), (unpackWindows 13 3 5 0x6b5a8eb578e888ba2f10019ad2e3a5de2b031002200020000), c1706t⟩
theorem c1706tl_closed : every (GhostNGram.checkLocal c1706M c1706S 2) c1706tl.values = true := by
  decide +kernel
theorem c1706tr_closed : every (GhostNGram.checkLocal c1706M c1706S 2) c1706tr.values = true := by
  decide +kernel
theorem c1706t_closed : every (GhostNGram.checkLocal c1706M c1706S 2) c1706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3688572624174) c1706tl c1706tr (by decide +kernel) c1706tl_closed c1706tr_closed
noncomputable def c1706 : VerifiedNonhalting4 := ⟨c1706M,
  GhostNGram.check_neverHalts c1706M c1706S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1706t_closed)⟩
noncomputable def c1707M : Machine 4 := unpackMachine4 18956801597
noncomputable def c1707tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf380330f0400e0338cfcf3f03f000c00f003f00c1
noncomputable def c1707tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3ff0cc3f300fc0ff
noncomputable def c1707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1707tl c1707tr
noncomputable def c1707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1707t⟩
theorem c1707tl_closed : every (GhostNGram.checkLocal c1707M c1707S 1) c1707tl.values = true := by
  decide +kernel
theorem c1707tr_closed : every (GhostNGram.checkLocal c1707M c1707S 1) c1707tr.values = true := by
  decide +kernel
theorem c1707t_closed : every (GhostNGram.checkLocal c1707M c1707S 1) c1707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1707tl c1707tr (by decide +kernel) c1707tl_closed c1707tr_closed
noncomputable def c1707 : VerifiedNonhalting4 := ⟨c1707M,
  GhostNGram.check_neverHalts c1707M c1707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1707t_closed)⟩
noncomputable def c1708M : Machine 4 := unpackMachine4 24076961257
noncomputable def c1708t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f030800e03380c10f0400c00c00f00004002
noncomputable def c1708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1708t⟩
theorem c1708t_closed : every (GhostNGram.checkLocal c1708M c1708S 1) c1708t.values = true := by
  decide +kernel
noncomputable def c1708 : VerifiedNonhalting4 := ⟨c1708M,
  GhostNGram.check_neverHalts c1708M c1708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1708t_closed)⟩
noncomputable def c1709M : Machine 4 := unpackMachine4 24076961457
noncomputable def c1709tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f0403c00c00f0c3c0c01
noncomputable def c1709tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0ce00cc00ec0080c2c3080ce
noncomputable def c1709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1709tl c1709tr
noncomputable def c1709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1709t⟩
theorem c1709tl_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709tl.values = true := by
  decide +kernel
theorem c1709tr_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709tr.values = true := by
  decide +kernel
theorem c1709t_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1709tl c1709tr (by decide +kernel) c1709tl_closed c1709tr_closed
noncomputable def c1709 : VerifiedNonhalting4 := ⟨c1709M,
  GhostNGram.check_neverHalts c1709M c1709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1709t_closed)⟩
noncomputable def c1710M : Machine 4 := unpackMachine4 24076961477
noncomputable def c1710tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf070c133043c1c3c003c00c303003c00c1
noncomputable def c1710tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f033b0ce00cc00e30080c2c30b00e
noncomputable def c1710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1710tl c1710tr
noncomputable def c1710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1710t⟩
theorem c1710tl_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710tl.values = true := by
  decide +kernel
theorem c1710tr_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710tr.values = true := by
  decide +kernel
theorem c1710t_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1710tl c1710tr (by decide +kernel) c1710tl_closed c1710tr_closed
noncomputable def c1710 : VerifiedNonhalting4 := ⟨c1710M,
  GhostNGram.check_neverHalts c1710M c1710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1710t_closed)⟩
noncomputable def c1711M : Machine 4 := unpackMachine4 24077129217
noncomputable def c1711t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e03380330f0400d00c00f003040c2
noncomputable def c1711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1711t⟩
theorem c1711t_closed : every (GhostNGram.checkLocal c1711M c1711S 1) c1711t.values = true := by
  decide +kernel
noncomputable def c1711 : VerifiedNonhalting4 := ⟨c1711M,
  GhostNGram.check_neverHalts c1711M c1711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1711t_closed)⟩
noncomputable def c1712M : Machine 4 := unpackMachine4 24078561237
noncomputable def c1712tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c103070c133070f000c303003c0c0c
noncomputable def c1712tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f033b0ce00cc00e3f040f2c3cb00e
noncomputable def c1712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1712tl c1712tr
noncomputable def c1712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1712t⟩
theorem c1712tl_closed : every (GhostNGram.checkLocal c1712M c1712S 1) c1712tl.values = true := by
  decide +kernel
theorem c1712tr_closed : every (GhostNGram.checkLocal c1712M c1712S 1) c1712tr.values = true := by
  decide +kernel
theorem c1712t_closed : every (GhostNGram.checkLocal c1712M c1712S 1) c1712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1712tl c1712tr (by decide +kernel) c1712tl_closed c1712tr_closed
noncomputable def c1712 : VerifiedNonhalting4 := ⟨c1712M,
  GhostNGram.check_neverHalts c1712M c1712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1712t_closed)⟩
noncomputable def c1713M : Machine 4 := unpackMachine4 24078729217
noncomputable def c1713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c1c304cc10f070f000c303003c00c1
noncomputable def c1713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f033b0ce00cc00e30340f2c3cb00e
noncomputable def c1713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1713tl c1713tr
noncomputable def c1713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1713t⟩
theorem c1713tl_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713tl.values = true := by
  decide +kernel
theorem c1713tr_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713tr.values = true := by
  decide +kernel
theorem c1713t_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1713tl c1713tr (by decide +kernel) c1713tl_closed c1713tr_closed
noncomputable def c1713 : VerifiedNonhalting4 := ⟨c1713M,
  GhostNGram.check_neverHalts c1713M c1713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1713t_closed)⟩
noncomputable def c1714M : Machine 4 := unpackMachine4 24078953217
noncomputable def c1714tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f37fcd03043c10f343f03fc0cf000c00f0f3c3ff0
noncomputable def c1714tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0efc38c0ef03830e3fcbff233cbcf20fc800e
noncomputable def c1714tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1714tll c1714tlr
noncomputable def c1714trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cf0330ccf3333f3bfce333bcce0f38033
noncomputable def c1714trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcffff3f03ff0ff0cff33fcfcc03fc0fcf3f
noncomputable def c1714tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c1714trl c1714trr
noncomputable def c1714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1714tl c1714tr
noncomputable def c1714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1714t⟩
theorem c1714tll_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714tll.values = true := by
  decide +kernel
theorem c1714tlr_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714tlr.values = true := by
  decide +kernel
theorem c1714tl_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1714tll c1714tlr (by decide +kernel) c1714tll_closed c1714tlr_closed
theorem c1714trl_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714trl.values = true := by
  decide +kernel
theorem c1714trr_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714trr.values = true := by
  decide +kernel
theorem c1714tr_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c1714trl c1714trr (by decide +kernel) c1714trl_closed c1714trr_closed
theorem c1714t_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1714tl c1714tr (by decide +kernel) c1714tl_closed c1714tr_closed
noncomputable def c1714 : VerifiedNonhalting4 := ⟨c1714M,
  GhostNGram.check_neverHalts c1714M c1714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1714t_closed)⟩
noncomputable def c1715M : Machine 4 := unpackMachine4 24079033217
noncomputable def c1715tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd03043c10ff7cf000c00f033c03f0
noncomputable def c1715tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303bff200383f203c8cf2f3c8ff2
noncomputable def c1715tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1715tll c1715tlr
noncomputable def c1715trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cffce00cc3ce0338ccef338fce
noncomputable def c1715trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fff0ff00ff03f03fc3ff
noncomputable def c1715tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c1715trl c1715trr
noncomputable def c1715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1715tl c1715tr
noncomputable def c1715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1715t⟩
theorem c1715tll_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715tll.values = true := by
  decide +kernel
theorem c1715tlr_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715tlr.values = true := by
  decide +kernel
theorem c1715tl_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1715tll c1715tlr (by decide +kernel) c1715tll_closed c1715tlr_closed
theorem c1715trl_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715trl.values = true := by
  decide +kernel
theorem c1715trr_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715trr.values = true := by
  decide +kernel
theorem c1715tr_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c1715trl c1715trr (by decide +kernel) c1715trl_closed c1715trr_closed
theorem c1715t_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1715tl c1715tr (by decide +kernel) c1715tl_closed c1715tr_closed
noncomputable def c1715 : VerifiedNonhalting4 := ⟨c1715M,
  GhostNGram.check_neverHalts c1715M c1715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1715t_closed)⟩
noncomputable def c1716M : Machine 4 := unpackMachine4 1165009437
noncomputable def c1716tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0fcc0cf0f3c033000c0c30f0c0f30
noncomputable def c1716tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f3f3c03f033c00f0c3cf0f0f3c
noncomputable def c1716tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c1716tll c1716tlr
noncomputable def c1716trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd3337ccd0f340c10ff0ffcfff00cd
noncomputable def c1716trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33303cc30e03083c20038033
noncomputable def c1716tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1716trl c1716trr
noncomputable def c1716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1716tl c1716tr
noncomputable def c1716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1716t⟩
theorem c1716tll_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716tll.values = true := by
  decide +kernel
theorem c1716tlr_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716tlr.values = true := by
  decide +kernel
theorem c1716tl_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c1716tll c1716tlr (by decide +kernel) c1716tll_closed c1716tlr_closed
theorem c1716trl_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716trl.values = true := by
  decide +kernel
theorem c1716trr_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716trr.values = true := by
  decide +kernel
theorem c1716tr_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1716trl c1716trr (by decide +kernel) c1716trl_closed c1716trr_closed
theorem c1716t_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1716tl c1716tr (by decide +kernel) c1716tl_closed c1716tr_closed
noncomputable def c1716 : VerifiedNonhalting4 := ⟨c1716M,
  GhostNGram.check_neverHalts c1716M c1716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1716t_closed)⟩
noncomputable def c1717M : Machine 4 := unpackMachine4 1165017437
noncomputable def c1717t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3303340c2003830100c0c3000f00c1
noncomputable def c1717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1717t⟩
theorem c1717t_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717t.values = true := by
  decide +kernel
noncomputable def c1717 : VerifiedNonhalting4 := ⟨c1717M,
  GhostNGram.check_neverHalts c1717M c1717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1717t_closed)⟩
noncomputable def c1718M : Machine 4 := unpackMachine4 1165033437
noncomputable def c1718tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc1000f0033c03cf033f0000c030300c3c03ff0
noncomputable def c1718tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc003300ccc0cc200f340fcd00308000e
noncomputable def c1718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1718tl c1718tr
noncomputable def c1718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 1 3 2 0x0), c1718t⟩
theorem c1718tl_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718tl.values = true := by
  decide +kernel
theorem c1718tr_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718tr.values = true := by
  decide +kernel
theorem c1718t_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1718tl c1718tr (by decide +kernel) c1718tl_closed c1718tr_closed
noncomputable def c1718 : VerifiedNonhalting4 := ⟨c1718M,
  GhostNGram.check_neverHalts c1718M c1718S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1718t_closed)⟩
noncomputable def c1719M : Machine 4 := unpackMachine4 3724961537
noncomputable def c1719t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f030800e03380c10f0403c00c00f00004002
noncomputable def c1719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1719t⟩
theorem c1719t_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719t.values = true := by
  decide +kernel
noncomputable def c1719 : VerifiedNonhalting4 := ⟨c1719M,
  GhostNGram.check_neverHalts c1719M c1719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1719t_closed)⟩
noncomputable def c1720M : Machine 4 := unpackMachine4 16524961537
noncomputable def c1720tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f0403c00c00f0c3c0c01
noncomputable def c1720tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0ce00cc00ec0080c2c3080ce
noncomputable def c1720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1720tl c1720tr
noncomputable def c1720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1720t⟩
theorem c1720tl_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720tl.values = true := by
  decide +kernel
theorem c1720tr_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720tr.values = true := by
  decide +kernel
theorem c1720t_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1720tl c1720tr (by decide +kernel) c1720tl_closed c1720tr_closed
noncomputable def c1720 : VerifiedNonhalting4 := ⟨c1720M,
  GhostNGram.check_neverHalts c1720M c1720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1720t_closed)⟩
noncomputable def c1721M : Machine 4 := unpackMachine4 17804961537
noncomputable def c1721tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf070c133043c1c3c003c00c303003c00c1
noncomputable def c1721tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f033b0ce00cc00e30080c2c30b00e
noncomputable def c1721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1721tl c1721tr
noncomputable def c1721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1721t⟩
theorem c1721tl_closed : every (GhostNGram.checkLocal c1721M c1721S 1) c1721tl.values = true := by
  decide +kernel
theorem c1721tr_closed : every (GhostNGram.checkLocal c1721M c1721S 1) c1721tr.values = true := by
  decide +kernel
theorem c1721t_closed : every (GhostNGram.checkLocal c1721M c1721S 1) c1721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1721tl c1721tr (by decide +kernel) c1721tl_closed c1721tr_closed
noncomputable def c1721 : VerifiedNonhalting4 := ⟨c1721M,
  GhostNGram.check_neverHalts c1721M c1721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1721t_closed)⟩
noncomputable def c1722M : Machine 4 := unpackMachine4 21645233217
noncomputable def c1722t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3300fc00e03380330f0403d00c00f003040c2
noncomputable def c1722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1722t⟩
theorem c1722t_closed : every (GhostNGram.checkLocal c1722M c1722S 1) c1722t.values = true := by
  decide +kernel
noncomputable def c1722 : VerifiedNonhalting4 := ⟨c1722M,
  GhostNGram.check_neverHalts c1722M c1722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1722t_closed)⟩
noncomputable def c1723M : Machine 4 := unpackMachine4 2445249217
noncomputable def c1723t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e03380330f0403d00c00f003040c2
noncomputable def c1723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1723t⟩
theorem c1723t_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723t.values = true := by
  decide +kernel
noncomputable def c1723 : VerifiedNonhalting4 := ⟨c1723M,
  GhostNGram.check_neverHalts c1723M c1723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1723t_closed)⟩
noncomputable def c1724M : Machine 4 := unpackMachine4 16525249217
noncomputable def c1724tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f070c10f073c10004c0100c00f0c3c00c1
noncomputable def c1724tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f033b0ce00cf0c2000b002030800e
noncomputable def c1724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1724tl c1724tr
noncomputable def c1724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1724t⟩
theorem c1724tl_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724tl.values = true := by
  decide +kernel
theorem c1724tr_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724tr.values = true := by
  decide +kernel
theorem c1724t_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1724tl c1724tr (by decide +kernel) c1724tl_closed c1724tr_closed
noncomputable def c1724 : VerifiedNonhalting4 := ⟨c1724M,
  GhostNGram.check_neverHalts c1724M c1724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1724t_closed)⟩
noncomputable def c1725M : Machine 4 := unpackMachine4 17805249217
noncomputable def c1725tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f070c10f073c1000700100c00f0c3c00c1
noncomputable def c1725tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f033b0ce00cf0c20008c02030800e
noncomputable def c1725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1725tl c1725tr
noncomputable def c1725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1725t⟩
theorem c1725tl_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725tl.values = true := by
  decide +kernel
theorem c1725tr_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725tr.values = true := by
  decide +kernel
theorem c1725t_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1725tl c1725tr (by decide +kernel) c1725tl_closed c1725tr_closed
noncomputable def c1725 : VerifiedNonhalting4 := ⟨c1725M,
  GhostNGram.check_neverHalts c1725M c1725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1725t_closed)⟩
noncomputable def c1726M : Machine 4 := unpackMachine4 15245497217
noncomputable def c1726t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030800e00cc0c100c0c300c040cd
noncomputable def c1726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1726t⟩
theorem c1726t_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726t.values = true := by
  decide +kernel
noncomputable def c1726 : VerifiedNonhalting4 := ⟨c1726M,
  GhostNGram.check_neverHalts c1726M c1726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1726t_closed)⟩
noncomputable def c1727M : Machine 4 := unpackMachine4 15245513217
noncomputable def c1727tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcd0030400cd00f3433f0000c030300c3c03ff0
noncomputable def c1727tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc003f00cfc033303308000e000cc0f33
noncomputable def c1727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c1727tl c1727tr
noncomputable def c1727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 1 3 2 0x0), c1727t⟩
theorem c1727tl_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727tl.values = true := by
  decide +kernel
theorem c1727tr_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727tr.values = true := by
  decide +kernel
theorem c1727t_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c1727tl c1727tr (by decide +kernel) c1727tl_closed c1727tr_closed
noncomputable def c1727 : VerifiedNonhalting4 := ⟨c1727M,
  GhostNGram.check_neverHalts c1727M c1727S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1727t_closed)⟩
noncomputable def c1728M : Machine 4 := unpackMachine4 15245577217
noncomputable def c1728t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e03380330f040fd00c0c3003040c2
noncomputable def c1728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1728t⟩
theorem c1728t_closed : every (GhostNGram.checkLocal c1728M c1728S 1) c1728t.values = true := by
  decide +kernel
noncomputable def c1728 : VerifiedNonhalting4 := ⟨c1728M,
  GhostNGram.check_neverHalts c1728M c1728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1728t_closed)⟩
noncomputable def c1729M : Machine 4 := unpackMachine4 1165761217
noncomputable def c1729t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fcc30e00cc33303083c200c0330030400e
noncomputable def c1729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1729t⟩
theorem c1729t_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729t.values = true := by
  decide +kernel
noncomputable def c1729 : VerifiedNonhalting4 := ⟨c1729M,
  GhostNGram.check_neverHalts c1729M c1729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1729t_closed)⟩
noncomputable def c1730M : Machine 4 := unpackMachine4 1166609257
noncomputable def c1730tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x133653f55004cbed3d54cc32000f55004c814fd540132a53f5500005a769900132000349099d00769900000000060344380001800000a7da64004ca9f69c0
noncomputable def c1730tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x33a20003b1d267400294f40003ed320100013b4c80619d000050d0132fb29fa099d000020101320529fa004ca94a7e801336529fa00000003201
noncomputable def c1730tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3508048799720) c1730tll c1730tlr
noncomputable def c1730trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x800018380020009cb20008fb4ed9404c8ed3869ce880000e08998014fb650008a53ed9499d3eca53d2674a5294f499d594a53d2674a7d9534002594fb65
noncomputable def c1730trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x46594fadb0118fb4eb6f3060003adb0118053eb6c046294fadb0008a7d99380025a7664e0008a7d72c80025a75cb2266001d99380460000483
noncomputable def c1730tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 659277962418) c1730trl c1730trr
noncomputable def c1730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 660621010237) c1730tl c1730tr
noncomputable def c1730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x2d3b29f600ecfb4eca7a94f029efb2aca5294a029400280018000), (unpackWindows 7 3 5 0x4ceb30c809926619d100020000), c1730t⟩
theorem c1730tll_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730tll.values = true := by
  decide +kernel
theorem c1730tlr_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730tlr.values = true := by
  decide +kernel
theorem c1730tl_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3508048799720) c1730tll c1730tlr (by decide +kernel) c1730tll_closed c1730tlr_closed
theorem c1730trl_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730trl.values = true := by
  decide +kernel
theorem c1730trr_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730trr.values = true := by
  decide +kernel
theorem c1730tr_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 659277962418) c1730trl c1730trr (by decide +kernel) c1730trl_closed c1730trr_closed
theorem c1730t_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 660621010237) c1730tl c1730tr (by decide +kernel) c1730tl_closed c1730tr_closed
noncomputable def c1730 : VerifiedNonhalting4 := ⟨c1730M,
  GhostNGram.check_neverHalts c1730M c1730S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1730t_closed)⟩
noncomputable def c1731M : Machine 4 := unpackMachine4 1166617257
noncomputable def c1731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf0f2003803203370cd03c80c1cc04f01c00403030c0c0c0c070c1
noncomputable def c1731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1731t⟩
theorem c1731t_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731t.values = true := by
  decide +kernel
noncomputable def c1731 : VerifiedNonhalting4 := ⟨c1731M,
  GhostNGram.check_neverHalts c1731M c1731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1731t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part112

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part112
noncomputable def c1732M : Machine 4 := unpackMachine4 1166625257
noncomputable def c1732tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3030ff0ffc0cf000c0c30f0c3cf0
noncomputable def c1732tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340cdc3370c13f33001030700d
noncomputable def c1732tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c1732tll c1732tlr
noncomputable def c1732trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cb3323cc8c32cf34fcd00c8332
noncomputable def c1732trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc03303cc30e0fcb3f2003b30e
noncomputable def c1732tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1732trl c1732trr
noncomputable def c1732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1732tl c1732tr
noncomputable def c1732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1732t⟩
theorem c1732tll_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732tll.values = true := by
  decide +kernel
theorem c1732tlr_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732tlr.values = true := by
  decide +kernel
theorem c1732tl_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c1732tll c1732tlr (by decide +kernel) c1732tll_closed c1732tlr_closed
theorem c1732trl_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732trl.values = true := by
  decide +kernel
theorem c1732trr_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732trr.values = true := by
  decide +kernel
theorem c1732tr_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1732trl c1732trr (by decide +kernel) c1732trl_closed c1732trr_closed
theorem c1732t_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1732tl c1732tr (by decide +kernel) c1732tl_closed c1732tr_closed
noncomputable def c1732 : VerifiedNonhalting4 := ⟨c1732M,
  GhostNGram.check_neverHalts c1732M c1732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1732t_closed)⟩
noncomputable def c1733M : Machine 4 := unpackMachine4 1166633257
noncomputable def c1733tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cb00cdc00cbc0c1c0304c0c100334c0013cc33f30c0cc3000300c0c0300cccc3000c1
noncomputable def c1733tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c333c0cccc333000cc000ec003803333f3c83cf2cf3c8ccf2033cb0cf2f33cbfcf2
noncomputable def c1733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c1733tl c1733tr
noncomputable def c1733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1733t⟩
theorem c1733tl_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733tl.values = true := by
  decide +kernel
theorem c1733tr_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733tr.values = true := by
  decide +kernel
theorem c1733t_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c1733tl c1733tr (by decide +kernel) c1733tl_closed c1733tr_closed
noncomputable def c1733 : VerifiedNonhalting4 := ⟨c1733M,
  GhostNGram.check_neverHalts c1733M c1733S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1733t_closed)⟩
noncomputable def c1734M : Machine 4 := unpackMachine4 1166705257
noncomputable def c1734tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d03f700103070c1f030ccc00c0c303033ccc
noncomputable def c1734tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe00cf3f23fcbff233cbcf200c80f2c3c83f2
noncomputable def c1734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1734tl c1734tr
noncomputable def c1734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1734t⟩
theorem c1734tl_closed : every (GhostNGram.checkLocal c1734M c1734S 1) c1734tl.values = true := by
  decide +kernel
theorem c1734tr_closed : every (GhostNGram.checkLocal c1734M c1734S 1) c1734tr.values = true := by
  decide +kernel
theorem c1734t_closed : every (GhostNGram.checkLocal c1734M c1734S 1) c1734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1734tl c1734tr (by decide +kernel) c1734tl_closed c1734tr_closed
noncomputable def c1734 : VerifiedNonhalting4 := ⟨c1734M,
  GhostNGram.check_neverHalts c1734M c1734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1734t_closed)⟩
noncomputable def c1735M : Machine 4 := unpackMachine4 1166609277
noncomputable def c1735tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccd03304c0cdcf33330cc0f33000c1cc03333300c0300330000c330300ccc030cc
noncomputable def c1735tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cf3c03cc0cf3c00ccc30e000cc00f330038c3f200038c0f2300c800f200fc8030e
noncomputable def c1735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c1735tl c1735tr
noncomputable def c1735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1735t⟩
theorem c1735tl_closed : every (GhostNGram.checkLocal c1735M c1735S 2) c1735tl.values = true := by
  decide +kernel
theorem c1735tr_closed : every (GhostNGram.checkLocal c1735M c1735S 2) c1735tr.values = true := by
  decide +kernel
theorem c1735t_closed : every (GhostNGram.checkLocal c1735M c1735S 2) c1735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c1735tl c1735tr (by decide +kernel) c1735tl_closed c1735tr_closed
noncomputable def c1735 : VerifiedNonhalting4 := ⟨c1735M,
  GhostNGram.check_neverHalts c1735M c1735S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1735t_closed)⟩
noncomputable def c1736M : Machine 4 := unpackMachine4 1166617277
noncomputable def c1736t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c3c800ec0c80cdc3340f203073013c04c0c00c0c300c070c1
noncomputable def c1736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1736t⟩
theorem c1736t_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736t.values = true := by
  decide +kernel
noncomputable def c1736 : VerifiedNonhalting4 := ⟨c1736M,
  GhostNGram.check_neverHalts c1736M c1736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1736t_closed)⟩
noncomputable def c1737M : Machine 4 := unpackMachine4 1166705277
noncomputable def c1737tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03070c103f4ccc00c0c303033ccc
noncomputable def c1737tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc800ec03b3f203cb0f20fc8ff2
noncomputable def c1737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1737tl c1737tr
noncomputable def c1737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1737t⟩
theorem c1737tl_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737tl.values = true := by
  decide +kernel
theorem c1737tr_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737tr.values = true := by
  decide +kernel
theorem c1737t_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1737tl c1737tr (by decide +kernel) c1737tl_closed c1737tr_closed
noncomputable def c1737 : VerifiedNonhalting4 := ⟨c1737M,
  GhostNGram.check_neverHalts c1737M c1737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1737t_closed)⟩
noncomputable def c1738M : Machine 4 := unpackMachine4 1166609437
noncomputable def c1738tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfcfcf0cfc0cf0c3cf0f0f3c3fc0cf0f3c033000c3c30fcc3ff0
noncomputable def c1738tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30ccc0f30c383f20038033ff343cd3f34ccdfff00c1f3340f2
noncomputable def c1738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1738tl c1738tr
noncomputable def c1738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1738t⟩
theorem c1738tl_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738tl.values = true := by
  decide +kernel
theorem c1738tr_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738tr.values = true := by
  decide +kernel
theorem c1738t_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1738tl c1738tr (by decide +kernel) c1738tl_closed c1738tr_closed
noncomputable def c1738 : VerifiedNonhalting4 := ⟨c1738M,
  GhostNGram.check_neverHalts c1738M c1738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1738t_closed)⟩
noncomputable def c1739M : Machine 4 := unpackMachine4 1166689437
noncomputable def c1739t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3303c800e33f7ffc0307cfd0ff0cfcf3f0c3c00c3c30f0f0ffc
noncomputable def c1739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1739t⟩
theorem c1739t_closed : every (GhostNGram.checkLocal c1739M c1739S 1) c1739t.values = true := by
  decide +kernel
noncomputable def c1739 : VerifiedNonhalting4 := ⟨c1739M,
  GhostNGram.check_neverHalts c1739M c1739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1739t_closed)⟩
noncomputable def c1740M : Machine 4 := unpackMachine4 1166609457
noncomputable def c1740tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0cf3333c00cf03c3ccf0f0c33c0c0f333303ccc00330000c330300ccc3303c
noncomputable def c1740tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cc13f3040cc1cc304f0c10f304f301003073cfccc3f03cfc3c00430c1
noncomputable def c1740tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c1740tll c1740tlr
noncomputable def c1740trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf33c803f2303cbc032003cbc0f20f334cccdf3337c0cd3cc34c0cd033373ccd
noncomputable def c1740trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf3c33cc00f3000cf0033c03cc030e30c38c00ef0fc8000ef003bc30e
noncomputable def c1740tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c1740trl c1740trr
noncomputable def c1740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c1740tl c1740tr
noncomputable def c1740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0x3f30fc300), c1740t⟩
theorem c1740tll_closed : every (GhostNGram.checkLocal c1740M c1740S 2) c1740tll.values = true := by
  decide +kernel
theorem c1740tlr_closed : every (GhostNGram.checkLocal c1740M c1740S 2) c1740tlr.values = true := by
  decide +kernel
theorem c1740tl_closed : every (GhostNGram.checkLocal c1740M c1740S 2) c1740tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c1740tll c1740tlr (by decide +kernel) c1740tll_closed c1740tlr_closed
theorem c1740trl_closed : every (GhostNGram.checkLocal c1740M c1740S 2) c1740trl.values = true := by
  decide +kernel
theorem c1740trr_closed : every (GhostNGram.checkLocal c1740M c1740S 2) c1740trr.values = true := by
  decide +kernel
theorem c1740tr_closed : every (GhostNGram.checkLocal c1740M c1740S 2) c1740tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c1740trl c1740trr (by decide +kernel) c1740trl_closed c1740trr_closed
theorem c1740t_closed : every (GhostNGram.checkLocal c1740M c1740S 2) c1740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c1740tl c1740tr (by decide +kernel) c1740tl_closed c1740tr_closed
noncomputable def c1740 : VerifiedNonhalting4 := ⟨c1740M,
  GhostNGram.check_neverHalts c1740M c1740S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1740t_closed)⟩
noncomputable def c1741M : Machine 4 := unpackMachine4 1166617457
noncomputable def c1741tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc073013c07c0100c0c3030f0301
noncomputable def c1741tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0f2003b032c3040cdc3340f2
noncomputable def c1741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1741tl c1741tr
noncomputable def c1741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1741t⟩
theorem c1741tl_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741tl.values = true := by
  decide +kernel
theorem c1741tr_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741tr.values = true := by
  decide +kernel
theorem c1741t_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1741tl c1741tr (by decide +kernel) c1741tl_closed c1741tr_closed
noncomputable def c1741 : VerifiedNonhalting4 := ⟨c1741M,
  GhostNGram.check_neverHalts c1741M c1741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1741t_closed)⟩
noncomputable def c1742M : Machine 4 := unpackMachine4 1166625457
noncomputable def c1742tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff3ffcf0f0cfcf3f0ff0ffc0cf000c0c30f3c0c3c
noncomputable def c1742tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcdc0c83cdcf34fcd03370cd03070c1f037ccd
noncomputable def c1742tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c1742tll c1742tlr
noncomputable def c1742trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc800e0fcb3f23fcb0f233cbf32ccc8f3203cbcf2
noncomputable def c1742trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3cfcf03303cf0f33c3bf0ef03830ecc38033
noncomputable def c1742tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1742trl c1742trr
noncomputable def c1742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1742tl c1742tr
noncomputable def c1742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1742t⟩
theorem c1742tll_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742tll.values = true := by
  decide +kernel
theorem c1742tlr_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742tlr.values = true := by
  decide +kernel
theorem c1742tl_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c1742tll c1742tlr (by decide +kernel) c1742tll_closed c1742tlr_closed
theorem c1742trl_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742trl.values = true := by
  decide +kernel
theorem c1742trr_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742trr.values = true := by
  decide +kernel
theorem c1742tr_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1742trl c1742trr (by decide +kernel) c1742trl_closed c1742trr_closed
theorem c1742t_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1742tl c1742tr (by decide +kernel) c1742tl_closed c1742tr_closed
noncomputable def c1742 : VerifiedNonhalting4 := ⟨c1742M,
  GhostNGram.check_neverHalts c1742M c1742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1742t_closed)⟩
noncomputable def c1743M : Machine 4 := unpackMachine4 1166689457
noncomputable def c1743t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x380033f00c833fd0fff400f2003040ffc3c004f3f0000c330300c0f3c0fd
noncomputable def c1743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c1743t⟩
theorem c1743t_closed : every (GhostNGram.checkLocal c1743M c1743S 2) c1743t.values = true := by
  decide +kernel
noncomputable def c1743 : VerifiedNonhalting4 := ⟨c1743M,
  GhostNGram.check_neverHalts c1743M c1743S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1743t_closed)⟩
noncomputable def c1744M : Machine 4 := unpackMachine4 1166609477
noncomputable def c1744t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf200380f2f337c3233c80c13cf3f3cf0f0030f0c0c3c0cf0ccd
noncomputable def c1744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1744t⟩
theorem c1744t_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744t.values = true := by
  decide +kernel
noncomputable def c1744 : VerifiedNonhalting4 := ⟨c1744M,
  GhostNGram.check_neverHalts c1744M c1744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1744t_closed)⟩
noncomputable def c1745M : Machine 4 := unpackMachine4 1166617477
noncomputable def c1745tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x10ad9d69b8aaea01da6e010a80769b8aaeb675a6e2aba800058c00000000602ab38000180cece000060004c8000da4
noncomputable def c1745tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc806abada765cc042b69d9732abad9d65cc042b69da6e2aba80765cc042a01d973010ad9d65cc
noncomputable def c1745tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2936376093112) c1745tlll c1745tllr
noncomputable def c1745tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x10ada7672daaeb6759cb410ad9d672daaeb69d9cb6aba807672d5d56000ec761558003b1d2676000ec7410a807672d
noncomputable def c1745tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5d573b3ad56155baceb550020eb3ad540080eceb55000169da1057558eceb5585563b3ad55755baceb55
noncomputable def c1745tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 94201921) c1745tlrl c1745tlrr
noncomputable def c1745tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 94201873) c1745tll c1745tlr
noncomputable def c1745trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2155ced3b558556eb4ed540083ad3b555d573b4ed540080ed3b5500213b3ad557558ed3b5585563b4ed55755bad3b55
noncomputable def c1745trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8556000eb680020009cb25d56000eb6899d800038200083b3ad9404c807676d5d560000e08002000060e
noncomputable def c1745trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2230139733) c1745trll c1745trlr
noncomputable def c1745trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x17558ed3ada5d573b3ab6a155ceceada00213b3ab6a155baceada85563b3ab680080eceada5d56eb3ab680083aceada
noncomputable def c1745trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x118000120e155ced3ada00213b4eb680083ad3ada00203b4eb69755bad3ada8556eb4eb69755ced3ada
noncomputable def c1745trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2290709510874) c1745trrl c1745trrr
noncomputable def c1745tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1603514723034) c1745trl c1745trr
noncomputable def c1745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2290776599381) c1745tl c1745tr
noncomputable def c1745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x169daceb00769da6eb4c769cece759c3b380018000), (unpackWindows 9 3 5 0x133b01320856aba80108556baac0020000), c1745t⟩
theorem c1745tlll_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745tlll.values = true := by
  decide +kernel
theorem c1745tllr_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745tllr.values = true := by
  decide +kernel
theorem c1745tll_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2936376093112) c1745tlll c1745tllr (by decide +kernel) c1745tlll_closed c1745tllr_closed
theorem c1745tlrl_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745tlrl.values = true := by
  decide +kernel
theorem c1745tlrr_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745tlrr.values = true := by
  decide +kernel
theorem c1745tlr_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 94201921) c1745tlrl c1745tlrr (by decide +kernel) c1745tlrl_closed c1745tlrr_closed
theorem c1745tl_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 94201873) c1745tll c1745tlr (by decide +kernel) c1745tll_closed c1745tlr_closed
theorem c1745trll_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745trll.values = true := by
  decide +kernel
theorem c1745trlr_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745trlr.values = true := by
  decide +kernel
theorem c1745trl_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2230139733) c1745trll c1745trlr (by decide +kernel) c1745trll_closed c1745trlr_closed
theorem c1745trrl_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745trrl.values = true := by
  decide +kernel
theorem c1745trrr_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745trrr.values = true := by
  decide +kernel
theorem c1745trr_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2290709510874) c1745trrl c1745trrr (by decide +kernel) c1745trrl_closed c1745trrr_closed
theorem c1745tr_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1603514723034) c1745trl c1745trr (by decide +kernel) c1745trl_closed c1745trr_closed
theorem c1745t_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2290776599381) c1745tl c1745tr (by decide +kernel) c1745tl_closed c1745tr_closed
noncomputable def c1745 : VerifiedNonhalting4 := ⟨c1745M,
  GhostNGram.check_neverHalts c1745M c1745S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1745t_closed)⟩
noncomputable def c1746M : Machine 4 := unpackMachine4 1166625477
noncomputable def c1746tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c8cf23337ccdf0c8cfcf3f0c3c00c3c30f0f00c1
noncomputable def c1746tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f3fc38033c0cfc0e0c3bff20fc8ff20038f0e
noncomputable def c1746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1746tl c1746tr
noncomputable def c1746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1746t⟩
theorem c1746tl_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746tl.values = true := by
  decide +kernel
theorem c1746tr_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746tr.values = true := by
  decide +kernel
theorem c1746t_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1746tl c1746tr (by decide +kernel) c1746tl_closed c1746tr_closed
noncomputable def c1746 : VerifiedNonhalting4 := ⟨c1746M,
  GhostNGram.check_neverHalts c1746M c1746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1746t_closed)⟩
noncomputable def c1747M : Machine 4 := unpackMachine4 5006561537
noncomputable def c1747t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330033c00f20003803ce003f000c1000c003f00c0f00fc1
noncomputable def c1747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c1747t⟩
theorem c1747t_closed : every (GhostNGram.checkLocal c1747M c1747S 2) c1747t.values = true := by
  decide +kernel
noncomputable def c1747 : VerifiedNonhalting4 := ⟨c1747M,
  GhostNGram.check_neverHalts c1747M c1747S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1747t_closed)⟩
noncomputable def c1748M : Machine 4 := unpackMachine4 10126561537
noncomputable def c1748t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc00cf003c8000e00f38030100304303c000c003f0003f00fc1
noncomputable def c1748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c1748t⟩
theorem c1748t_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748t.values = true := by
  decide +kernel
noncomputable def c1748 : VerifiedNonhalting4 := ⟨c1748M,
  GhostNGram.check_neverHalts c1748M c1748S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1748t_closed)⟩
noncomputable def c1749M : Machine 4 := unpackMachine4 15246561537
noncomputable def c1749t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33003fc00f20003803ce003f000c1000c003f00c0f00fc1
noncomputable def c1749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c1749t⟩
theorem c1749t_closed : every (GhostNGram.checkLocal c1749M c1749S 2) c1749t.values = true := by
  decide +kernel
noncomputable def c1749 : VerifiedNonhalting4 := ⟨c1749M,
  GhostNGram.check_neverHalts c1749M c1749S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1749t_closed)⟩
noncomputable def c1750M : Machine 4 := unpackMachine4 1166609557
noncomputable def c1750tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x334ffc0304f3c00c033030f0cfc
noncomputable def c1750tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33303cc30e03c83f20038033
noncomputable def c1750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1750tl c1750tr
noncomputable def c1750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1750t⟩
theorem c1750tl_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750tl.values = true := by
  decide +kernel
theorem c1750tr_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750tr.values = true := by
  decide +kernel
theorem c1750t_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1750tl c1750tr (by decide +kernel) c1750tl_closed c1750tr_closed
noncomputable def c1750 : VerifiedNonhalting4 := ⟨c1750M,
  GhostNGram.check_neverHalts c1750M c1750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1750t_closed)⟩
noncomputable def c1751M : Machine 4 := unpackMachine4 10126561597
noncomputable def c1751t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c00e00cc0c100c0c3c0c040f2
noncomputable def c1751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1751t⟩
theorem c1751t_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751t.values = true := by
  decide +kernel
noncomputable def c1751 : VerifiedNonhalting4 := ⟨c1751M,
  GhostNGram.check_neverHalts c1751M c1751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1751t_closed)⟩
noncomputable def c1752M : Machine 4 := unpackMachine4 1166769437
noncomputable def c1752tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0d3c3403c0cf00c13cc0cf000c0c300cc0ff0
noncomputable def c1752tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fcc30e00cc33303c83f233343cd3f3400e
noncomputable def c1752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1752tl c1752tr
noncomputable def c1752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1752t⟩
theorem c1752tl_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752tl.values = true := by
  decide +kernel
theorem c1752tr_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752tr.values = true := by
  decide +kernel
theorem c1752t_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1752tl c1752tr (by decide +kernel) c1752tl_closed c1752tr_closed
noncomputable def c1752 : VerifiedNonhalting4 := ⟨c1752M,
  GhostNGram.check_neverHalts c1752M c1752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1752t_closed)⟩
noncomputable def c1753M : Machine 4 := unpackMachine4 1166849337
noncomputable def c1753tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4c3d3cf43cc00c033003300c1
noncomputable def c1753tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33303cc30e03c83f20038033
noncomputable def c1753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1753tl c1753tr
noncomputable def c1753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1753t⟩
theorem c1753tl_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753tl.values = true := by
  decide +kernel
theorem c1753tr_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753tr.values = true := by
  decide +kernel
theorem c1753t_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1753tl c1753tr (by decide +kernel) c1753tl_closed c1753tr_closed
noncomputable def c1753 : VerifiedNonhalting4 := ⟨c1753M,
  GhostNGram.check_neverHalts c1753M c1753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1753t_closed)⟩
noncomputable def c1754M : Machine 4 := unpackMachine4 1166849357
noncomputable def c1754t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0f200380c100c00cc0c04c3d
noncomputable def c1754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1754t⟩
theorem c1754t_closed : every (GhostNGram.checkLocal c1754M c1754S 1) c1754t.values = true := by
  decide +kernel
noncomputable def c1754 : VerifiedNonhalting4 := ⟨c1754M,
  GhostNGram.check_neverHalts c1754M c1754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1754t_closed)⟩
noncomputable def c1755M : Machine 4 := unpackMachine4 1166849377
noncomputable def c1755tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f4cc1f3040c100c00ccc3330c1
noncomputable def c1755tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc00ec0380f2ccc8f32fccb0f2
noncomputable def c1755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1755tl c1755tr
noncomputable def c1755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1755t⟩
theorem c1755tl_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755tl.values = true := by
  decide +kernel
theorem c1755tr_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755tr.values = true := by
  decide +kernel
theorem c1755t_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1755tl c1755tr (by decide +kernel) c1755tl_closed c1755tr_closed
noncomputable def c1755 : VerifiedNonhalting4 := ⟨c1755M,
  GhostNGram.check_neverHalts c1755M c1755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1755t_closed)⟩
noncomputable def c1756M : Machine 4 := unpackMachine4 1166849437
noncomputable def c1756tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0cfcf3f3c3c00c3c3030f00fc
noncomputable def c1756tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0f20038cfdfff00c130f7cfd
noncomputable def c1756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1756tl c1756tr
noncomputable def c1756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1756t⟩
theorem c1756tl_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756tl.values = true := by
  decide +kernel
theorem c1756tr_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756tr.values = true := by
  decide +kernel
theorem c1756t_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1756tl c1756tr (by decide +kernel) c1756tl_closed c1756tr_closed
noncomputable def c1756 : VerifiedNonhalting4 := ⟨c1756M,
  GhostNGram.check_neverHalts c1756M c1756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1756t_closed)⟩
noncomputable def c1757M : Machine 4 := unpackMachine4 2446857217
noncomputable def c1757t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e033803330f40fd00c00c10f040f2
noncomputable def c1757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1757t⟩
theorem c1757t_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757t.values = true := by
  decide +kernel
noncomputable def c1757 : VerifiedNonhalting4 := ⟨c1757M,
  GhostNGram.check_neverHalts c1757M c1757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1757t_closed)⟩
noncomputable def c1758M : Machine 4 := unpackMachine4 15246857217
noncomputable def c1758t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fc0f200380ce0f04c3d00c0c3003040fd
noncomputable def c1758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1758t⟩
theorem c1758t_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758t.values = true := by
  decide +kernel
noncomputable def c1758 : VerifiedNonhalting4 := ⟨c1758M,
  GhostNGram.check_neverHalts c1758M c1758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1758t_closed)⟩
noncomputable def c1759M : Machine 4 := unpackMachine4 8847041457
noncomputable def c1759tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303203070c1330703c00c303000f0c01
noncomputable def c1759tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00ccc33003c0cec3c800ec03b0ce
noncomputable def c1759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1759tl c1759tr
noncomputable def c1759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1759t⟩
theorem c1759tl_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759tl.values = true := by
  decide +kernel
theorem c1759tr_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759tr.values = true := by
  decide +kernel
theorem c1759t_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1759tl c1759tr (by decide +kernel) c1759tl_closed c1759tr_closed
noncomputable def c1759 : VerifiedNonhalting4 := ⟨c1759M,
  GhostNGram.check_neverHalts c1759M c1759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1759t_closed)⟩
noncomputable def c1760M : Machine 4 := unpackMachine4 15247113217
noncomputable def c1760tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf34fff00030430cd0cfc0f3f0000c0f0300c3c03ff0
noncomputable def c1760tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc303f00cfc0f3f0003800330ff3400f2033c80f33
noncomputable def c1760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1760tl c1760tr
noncomputable def c1760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 2 3 2 0xc0), c1760t⟩
theorem c1760tl_closed : every (GhostNGram.checkLocal c1760M c1760S 2) c1760tl.values = true := by
  decide +kernel
theorem c1760tr_closed : every (GhostNGram.checkLocal c1760M c1760S 2) c1760tr.values = true := by
  decide +kernel
theorem c1760t_closed : every (GhostNGram.checkLocal c1760M c1760S 2) c1760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1760tl c1760tr (by decide +kernel) c1760tl_closed c1760tr_closed
noncomputable def c1760 : VerifiedNonhalting4 := ⟨c1760M,
  GhostNGram.check_neverHalts c1760M c1760S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1760t_closed)⟩
noncomputable def c1761M : Machine 4 := unpackMachine4 2447361257
noncomputable def c1761t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c00330003c00ce003c8000e00f380fc10030403c1000300030003c003f0000040032
noncomputable def c1761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c1761t⟩
theorem c1761t_closed : every (GhostNGram.checkLocal c1761M c1761S 2) c1761t.values = true := by
  decide +kernel
noncomputable def c1761 : VerifiedNonhalting4 := ⟨c1761M,
  GhostNGram.check_neverHalts c1761M c1761S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1761t_closed)⟩
noncomputable def c1762M : Machine 4 := unpackMachine4 2447361477
noncomputable def c1762tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f040fc1c3f0700c1c0ff000c13030700fc000f000fcc0fc00030c00c003f030fc003fc
noncomputable def c1762tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc033cc00f0033c0033c0f38c3ce300cc30cec0038300e0c3c83032003cb00f20003803ce
noncomputable def c1762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16321) c1762tl c1762tr
noncomputable def c1762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c1762t⟩
theorem c1762tl_closed : every (GhostNGram.checkLocal c1762M c1762S 2) c1762tl.values = true := by
  decide +kernel
theorem c1762tr_closed : every (GhostNGram.checkLocal c1762M c1762S 2) c1762tr.values = true := by
  decide +kernel
theorem c1762t_closed : every (GhostNGram.checkLocal c1762M c1762S 2) c1762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16321) c1762tl c1762tr (by decide +kernel) c1762tl_closed c1762tr_closed
noncomputable def c1762 : VerifiedNonhalting4 := ⟨c1762M,
  GhostNGram.check_neverHalts c1762M c1762S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1762t_closed)⟩
noncomputable def c1763M : Machine 4 := unpackMachine4 2447361497
noncomputable def c1763t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0033c00330033803ce0c0cc0fc1003c8003c000c003f000304000e
noncomputable def c1763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c1763t⟩
theorem c1763t_closed : every (GhostNGram.checkLocal c1763M c1763S 2) c1763t.values = true := by
  decide +kernel
noncomputable def c1763 : VerifiedNonhalting4 := ⟨c1763M,
  GhostNGram.check_neverHalts c1763M c1763S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1763t_closed)⟩
noncomputable def c1764M : Machine 4 := unpackMachine4 3727369217
noncomputable def c1764t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c000e00f38003303f04000d000c003f00030400f2
noncomputable def c1764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c1764t⟩
theorem c1764t_closed : every (GhostNGram.checkLocal c1764M c1764S 2) c1764t.values = true := by
  decide +kernel
noncomputable def c1764 : VerifiedNonhalting4 := ⟨c1764M,
  GhostNGram.check_neverHalts c1764M c1764S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1764t_closed)⟩
noncomputable def c1765M : Machine 4 := unpackMachine4 3727457217
noncomputable def c1765tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f40fd00f40c10f04c3d30043f00004cf000c00f0f3c3c01
noncomputable def c1765tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf00cc0ce0f3800f03c8032c0c8ffdf3f43fdfff400e
noncomputable def c1765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1765tl c1765tr
noncomputable def c1765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1765t⟩
theorem c1765tl_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765tl.values = true := by
  decide +kernel
theorem c1765tr_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765tr.values = true := by
  decide +kernel
theorem c1765t_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1765tl c1765tr (by decide +kernel) c1765tl_closed c1765tr_closed
noncomputable def c1765 : VerifiedNonhalting4 := ⟨c1765M,
  GhostNGram.check_neverHalts c1765M c1765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1765t_closed)⟩
noncomputable def c1766M : Machine 4 := unpackMachine4 3727473217
noncomputable def c1766tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc004ff000043f000c00f0c3c33f0
noncomputable def c1766tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f703d03f4fc1c3043c1cf0403d
noncomputable def c1766tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1766tll c1766tlr
noncomputable def c1766trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf380cec33b0f2cff403203c800e
noncomputable def c1766trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccf0f3cc0f00ccc33003c0cf
noncomputable def c1766tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c1766trl c1766trr
noncomputable def c1766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1766tl c1766tr
noncomputable def c1766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1766t⟩
theorem c1766tll_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766tll.values = true := by
  decide +kernel
theorem c1766tlr_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766tlr.values = true := by
  decide +kernel
theorem c1766tl_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1766tll c1766tlr (by decide +kernel) c1766tll_closed c1766tlr_closed
theorem c1766trl_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766trl.values = true := by
  decide +kernel
theorem c1766trr_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766trr.values = true := by
  decide +kernel
theorem c1766tr_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c1766trl c1766trr (by decide +kernel) c1766trl_closed c1766trr_closed
theorem c1766t_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1766tl c1766tr (by decide +kernel) c1766tl_closed c1766tr_closed
noncomputable def c1766 : VerifiedNonhalting4 := ⟨c1766M,
  GhostNGram.check_neverHalts c1766M c1766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1766t_closed)⟩
noncomputable def c1767M : Machine 4 := unpackMachine4 15247361297
noncomputable def c1767t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc033003fc03ce0c3c8000e000cc00c103f04300c000c003f000f3000f2
noncomputable def c1767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1767t⟩
theorem c1767t_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767t.values = true := by
  decide +kernel
noncomputable def c1767 : VerifiedNonhalting4 := ⟨c1767M,
  GhostNGram.check_neverHalts c1767M c1767S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1767t_closed)⟩
noncomputable def c1768M : Machine 4 := unpackMachine4 15247361337
noncomputable def c1768t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33003fc00f20003803ce0c03000c1000c003f0000300fc1
noncomputable def c1768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c1768t⟩
theorem c1768t_closed : every (GhostNGram.checkLocal c1768M c1768S 2) c1768t.values = true := by
  decide +kernel
noncomputable def c1768 : VerifiedNonhalting4 := ⟨c1768M,
  GhostNGram.check_neverHalts c1768M c1768S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1768t_closed)⟩
noncomputable def c1769M : Machine 4 := unpackMachine4 15247361377
noncomputable def c1769t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc000e00f380033003040fc1000c003f00c03000f2
noncomputable def c1769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c1769t⟩
theorem c1769t_closed : every (GhostNGram.checkLocal c1769M c1769S 2) c1769t.values = true := by
  decide +kernel
noncomputable def c1769 : VerifiedNonhalting4 := ⟨c1769M,
  GhostNGram.check_neverHalts c1769M c1769S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1769t_closed)⟩
noncomputable def c1770M : Machine 4 := unpackMachine4 15247361537
noncomputable def c1770t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33003fc00f20003803ce003f000c1000c003f00c0f00fc1
noncomputable def c1770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c1770t⟩
theorem c1770t_closed : every (GhostNGram.checkLocal c1770M c1770S 2) c1770t.values = true := by
  decide +kernel
noncomputable def c1770 : VerifiedNonhalting4 := ⟨c1770M,
  GhostNGram.check_neverHalts c1770M c1770S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1770t_closed)⟩
noncomputable def c1771M : Machine 4 := unpackMachine4 15247361597
noncomputable def c1771t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc000e00f380033003040fc1000c003f00c0f000f2
noncomputable def c1771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c1771t⟩
theorem c1771t_closed : every (GhostNGram.checkLocal c1771M c1771S 2) c1771t.values = true := by
  decide +kernel
noncomputable def c1771 : VerifiedNonhalting4 := ⟨c1771M,
  GhostNGram.check_neverHalts c1771M c1771S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1771t_closed)⟩
noncomputable def c1772M : Machine 4 := unpackMachine4 16527377217
noncomputable def c1772tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3001cfc0ff00004cf000c00f0c3c03f0
noncomputable def c1772tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303400dc0373c103070c10f04fc1
noncomputable def c1772tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c1772tll c1772tlr
noncomputable def c1772trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f200cb03203cb3cdc334ccd0f34fcd
noncomputable def c1772trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03ff3ce033b0ce0f38033
noncomputable def c1772tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1772trl c1772trr
noncomputable def c1772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1772tl c1772tr
noncomputable def c1772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1772t⟩
theorem c1772tll_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772tll.values = true := by
  decide +kernel
theorem c1772tlr_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772tlr.values = true := by
  decide +kernel
theorem c1772tl_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c1772tll c1772tlr (by decide +kernel) c1772tll_closed c1772tlr_closed
theorem c1772trl_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772trl.values = true := by
  decide +kernel
theorem c1772trr_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772trr.values = true := by
  decide +kernel
theorem c1772tr_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1772trl c1772trr (by decide +kernel) c1772trl_closed c1772trr_closed
theorem c1772t_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1772tl c1772tr (by decide +kernel) c1772tl_closed c1772tr_closed
noncomputable def c1772 : VerifiedNonhalting4 := ⟨c1772M,
  GhostNGram.check_neverHalts c1772M c1772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1772t_closed)⟩
noncomputable def c1773M : Machine 4 := unpackMachine4 16527385217
noncomputable def c1773tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33343cd3f043c1cf04c0d0304ff030043f000c0cf0cfc30c1
noncomputable def c1773tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff00cc3cecf3803f033800ec0380f23f37032c3cb0ce
noncomputable def c1773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1773tl c1773tr
noncomputable def c1773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1773t⟩
theorem c1773tl_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773tl.values = true := by
  decide +kernel
theorem c1773tr_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773tr.values = true := by
  decide +kernel
theorem c1773t_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1773tl c1773tr (by decide +kernel) c1773tl_closed c1773tr_closed
noncomputable def c1773 : VerifiedNonhalting4 := ⟨c1773M,
  GhostNGram.check_neverHalts c1773M c1773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1773t_closed)⟩
noncomputable def c1774M : Machine 4 := unpackMachine4 16527417217
noncomputable def c1774tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33013c04c0100070010c043f0cfc30f000c00f033c0ff0
noncomputable def c1774tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c34ccd303430dcc34fc100343c1c304cc1cf0700d
noncomputable def c1774tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1774tll c1774tlr
noncomputable def c1774trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300e0c3b3f2c3c83f20038332ccc8032cf34fcdc0c80f2
noncomputable def c1774trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff0fcc03f0cfc0330ccc3ce033b0cecf380f3
noncomputable def c1774tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c1774trl c1774trr
noncomputable def c1774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1774tl c1774tr
noncomputable def c1774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1774t⟩
theorem c1774tll_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774tll.values = true := by
  decide +kernel
theorem c1774tlr_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774tlr.values = true := by
  decide +kernel
theorem c1774tl_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1774tll c1774tlr (by decide +kernel) c1774tll_closed c1774tlr_closed
theorem c1774trl_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774trl.values = true := by
  decide +kernel
theorem c1774trr_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774trr.values = true := by
  decide +kernel
theorem c1774tr_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c1774trl c1774trr (by decide +kernel) c1774trl_closed c1774trr_closed
theorem c1774t_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1774tl c1774tr (by decide +kernel) c1774tl_closed c1774tr_closed
noncomputable def c1774 : VerifiedNonhalting4 := ⟨c1774M,
  GhostNGram.check_neverHalts c1774M c1774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1774t_closed)⟩
noncomputable def c1775M : Machine 4 := unpackMachine4 16527425217
noncomputable def c1775t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc000e00f38003303f04300d000c003f00030400f2
noncomputable def c1775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c1775t⟩
theorem c1775t_closed : every (GhostNGram.checkLocal c1775M c1775S 2) c1775t.values = true := by
  decide +kernel
noncomputable def c1775 : VerifiedNonhalting4 := ⟨c1775M,
  GhostNGram.check_neverHalts c1775M c1775S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1775t_closed)⟩
noncomputable def c1776M : Machine 4 := unpackMachine4 16527433217
noncomputable def c1776tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x11403b79f48af9dbc86922bf36f21a48aacdbcd6522aa00034948aa9dbcd6522be00021a400065e320122bf36cdb00000000320122be001db0000000001800001ccbc600000013769022be76cdb0000026ed201
noncomputable def c1776tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x450009adf0114006bf5c045379afd7000936f32ac0450000483000876f32ac0453799abf57e003b67c80020009baa000804dd4d8002732f50e57e00000e08002000050e0000de65e495f8366d9f2
noncomputable def c1776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18579119741) c1776tl c1776tr
noncomputable def c1776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x9b7876f1bcc81379b6676cf997b66d01da00240038000), (unpackWindows 4 3 5 0x22be02280020000), c1776t⟩
theorem c1776tl_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776tl.values = true := by
  decide +kernel
theorem c1776tr_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776tr.values = true := by
  decide +kernel
theorem c1776t_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18579119741) c1776tl c1776tr (by decide +kernel) c1776tl_closed c1776tr_closed
noncomputable def c1776 : VerifiedNonhalting4 := ⟨c1776M,
  GhostNGram.check_neverHalts c1776M c1776S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1776t_closed)⟩
noncomputable def c1777M : Machine 4 := unpackMachine4 16527457217
noncomputable def c1777tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd0f04c3df0f4c01f007cf000c0cf00fc00c1
noncomputable def c1777tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc3ce00cc03f03c800e3ff7ffdc0c80ce
noncomputable def c1777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1777tl c1777tr
noncomputable def c1777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1777t⟩
theorem c1777tl_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777tl.values = true := by
  decide +kernel
theorem c1777tr_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777tr.values = true := by
  decide +kernel
theorem c1777t_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1777tl c1777tr (by decide +kernel) c1777tl_closed c1777tr_closed
noncomputable def c1777 : VerifiedNonhalting4 := ⟨c1777M,
  GhostNGram.check_neverHalts c1777M c1777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1777t_closed)⟩
noncomputable def c1778M : Machine 4 := unpackMachine4 16527473217
noncomputable def c1778tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c307ff03007c010fc33f000c0cf0f3c0ff0
noncomputable def c1778tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff7cfd0ff73fd30f7c3dcf04fc1ff04cfd
noncomputable def c1778tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1778tll c1778tlr
noncomputable def c1778trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf38ccef3383ce00380cec0c80f2c3cb0ce
noncomputable def c1778trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff0cc03fc0fccff
noncomputable def c1778tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1778trl c1778trr
noncomputable def c1778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1778tl c1778tr
noncomputable def c1778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1778t⟩
theorem c1778tll_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778tll.values = true := by
  decide +kernel
theorem c1778tlr_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778tlr.values = true := by
  decide +kernel
theorem c1778tl_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1778tll c1778tlr (by decide +kernel) c1778tll_closed c1778tlr_closed
theorem c1778trl_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778trl.values = true := by
  decide +kernel
theorem c1778trr_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778trr.values = true := by
  decide +kernel
theorem c1778tr_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1778trl c1778trr (by decide +kernel) c1778trl_closed c1778trr_closed
theorem c1778t_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1778tl c1778tr (by decide +kernel) c1778tl_closed c1778tr_closed
noncomputable def c1778 : VerifiedNonhalting4 := ⟨c1778M,
  GhostNGram.check_neverHalts c1778M c1778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1778t_closed)⟩
noncomputable def c1779M : Machine 4 := unpackMachine4 16527497217
noncomputable def c1779tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff4c3d03f4cfd30040c100c0cf00fc03c1
noncomputable def c1779tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00cc03f03fc0cec0c80f200383ce
noncomputable def c1779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1779tl c1779tr
noncomputable def c1779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1779t⟩
theorem c1779tl_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779tl.values = true := by
  decide +kernel
theorem c1779tr_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779tr.values = true := by
  decide +kernel
theorem c1779t_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1779tl c1779tr (by decide +kernel) c1779tl_closed c1779tr_closed
noncomputable def c1779 : VerifiedNonhalting4 := ⟨c1779M,
  GhostNGram.check_neverHalts c1779M c1779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1779t_closed)⟩
noncomputable def c1780M : Machine 4 := unpackMachine4 16527505217
noncomputable def c1780tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4c3d33f43fd30040c100c0cf00fc03c1
noncomputable def c1780tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00cc03f03fc0ce03c83f200383ce
noncomputable def c1780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1780tl c1780tr
noncomputable def c1780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1780t⟩
theorem c1780tl_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780tl.values = true := by
  decide +kernel
theorem c1780tr_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780tr.values = true := by
  decide +kernel
theorem c1780t_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1780tl c1780tr (by decide +kernel) c1780tl_closed c1780tr_closed
noncomputable def c1780 : VerifiedNonhalting4 := ⟨c1780M,
  GhostNGram.check_neverHalts c1780M c1780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1780t_closed)⟩
noncomputable def c1781M : Machine 4 := unpackMachine4 16527513217
noncomputable def c1781tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4c3d33f43fd30040c100c0cf00fc03c1
noncomputable def c1781tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3f300fc0ff03383ce03c83f20038033
noncomputable def c1781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1781tl c1781tr
noncomputable def c1781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1781t⟩
theorem c1781tl_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781tl.values = true := by
  decide +kernel
theorem c1781tr_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781tr.values = true := by
  decide +kernel
theorem c1781t_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1781tl c1781tr (by decide +kernel) c1781tl_closed c1781tr_closed
noncomputable def c1781 : VerifiedNonhalting4 := ⟨c1781M,
  GhostNGram.check_neverHalts c1781M c1781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1781t_closed)⟩
noncomputable def c1782M : Machine 4 := unpackMachine4 17807361237
noncomputable def c1782t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff000ccc0330c03830f20003803ce03f0403cc00304000c000c003f00033000f2
noncomputable def c1782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1782t⟩
theorem c1782t_closed : every (GhostNGram.checkLocal c1782M c1782S 2) c1782t.values = true := by
  decide +kernel
noncomputable def c1782 : VerifiedNonhalting4 := ⟨c1782M,
  GhostNGram.check_neverHalts c1782M c1782S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1782t_closed)⟩
noncomputable def c1783M : Machine 4 := unpackMachine4 17807361277
noncomputable def c1783tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c80fc10c0c803cc000c003f00033000c1
noncomputable def c1783tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcc033000fc03ce00038300e003380033
noncomputable def c1783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c1783tl c1783tr
noncomputable def c1783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1783t⟩
theorem c1783tl_closed : every (GhostNGram.checkLocal c1783M c1783S 2) c1783tl.values = true := by
  decide +kernel
theorem c1783tr_closed : every (GhostNGram.checkLocal c1783M c1783S 2) c1783tr.values = true := by
  decide +kernel
theorem c1783t_closed : every (GhostNGram.checkLocal c1783M c1783S 2) c1783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c1783tl c1783tr (by decide +kernel) c1783tl_closed c1783tr_closed
noncomputable def c1783 : VerifiedNonhalting4 := ⟨c1783M,
  GhostNGram.check_neverHalts c1783M c1783S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1783t_closed)⟩
noncomputable def c1784M : Machine 4 := unpackMachine4 17807361297
noncomputable def c1784t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc033003fc03ce00038300e000cc0fc1003c803cc000c003f00030430f2
noncomputable def c1784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1784t⟩
theorem c1784t_closed : every (GhostNGram.checkLocal c1784M c1784S 2) c1784t.values = true := by
  decide +kernel
noncomputable def c1784 : VerifiedNonhalting4 := ⟨c1784M,
  GhostNGram.check_neverHalts c1784M c1784S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1784t_closed)⟩
noncomputable def c1785M : Machine 4 := unpackMachine4 17807361377
noncomputable def c1785tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf300ccc3333000cc000c00cf000fc0c0cc
noncomputable def c1785tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc83032cc0c803c103f30cfcc003040fc1
noncomputable def c1785tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50124) c1785tlll c1785tllr
noncomputable def c1785tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c830f2cc3cb3f32cccc80f320fcc800f2
noncomputable def c1785tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc38300ecc03b3ff20cfcb33f20ffc8000e
noncomputable def c1785tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c1785tlrl c1785tlrr
noncomputable def c1785tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c1785tll c1785tlr
noncomputable def c1785trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3380cce0f33830ce0fc3b3f0e0033b30ce
noncomputable def c1785trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303cc0033300cc3fce0cf3b33ce03f3b3fce
noncomputable def c1785trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c1785trll c1785trlr
noncomputable def c1785trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33ffcc3ff03ffcccff303fc0cff00ffccf3f30cfc0f3f300fcc3f333fcc003f00cfc00ff
noncomputable def c1785tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52467) c1785trl c1785trr
noncomputable def c1785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209678) c1785tl c1785tr
noncomputable def c1785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1785t⟩
theorem c1785tlll_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785tlll.values = true := by
  decide +kernel
theorem c1785tllr_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785tllr.values = true := by
  decide +kernel
theorem c1785tll_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50124) c1785tlll c1785tllr (by decide +kernel) c1785tlll_closed c1785tllr_closed
theorem c1785tlrl_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785tlrl.values = true := by
  decide +kernel
theorem c1785tlrr_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785tlrr.values = true := by
  decide +kernel
theorem c1785tlr_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c1785tlrl c1785tlrr (by decide +kernel) c1785tlrl_closed c1785tlrr_closed
theorem c1785tl_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c1785tll c1785tlr (by decide +kernel) c1785tll_closed c1785tlr_closed
theorem c1785trll_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785trll.values = true := by
  decide +kernel
theorem c1785trlr_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785trlr.values = true := by
  decide +kernel
theorem c1785trl_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c1785trll c1785trlr (by decide +kernel) c1785trll_closed c1785trlr_closed
theorem c1785trr_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785trr.values = true := by
  decide +kernel
theorem c1785tr_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52467) c1785trl c1785trr (by decide +kernel) c1785trl_closed c1785trr_closed
theorem c1785t_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209678) c1785tl c1785tr (by decide +kernel) c1785tl_closed c1785tr_closed
noncomputable def c1785 : VerifiedNonhalting4 := ⟨c1785M,
  GhostNGram.check_neverHalts c1785M c1785S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1785t_closed)⟩
noncomputable def c1786M : Machine 4 := unpackMachine4 17807361397
noncomputable def c1786tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x8888000b1e0008001e68800262af40e000079b4804002000040e00013c55e480444d73c440000000c80400000f36900000000060000062af180011003cf11000055e3201
noncomputable def c1786tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x111b00f35e3446d35cd78c0444f158bf000879e2a8c0022e78aa30110001e33c888ae6b9da01100000e0c88880079da222279e2d58888ae78b56222279ae76911b0000383
noncomputable def c1786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 537867318) c1786tl c1786tr
noncomputable def c1786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x173c1e789e2b35cc079e2af5cd679ac0038000), (unpackWindows 4 3 5 0x222202200020000), c1786t⟩
theorem c1786tl_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786tl.values = true := by
  decide +kernel
theorem c1786tr_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786tr.values = true := by
  decide +kernel
theorem c1786t_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 537867318) c1786tl c1786tr (by decide +kernel) c1786tl_closed c1786tr_closed
noncomputable def c1786 : VerifiedNonhalting4 := ⟨c1786M,
  GhostNGram.check_neverHalts c1786M c1786S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1786t_closed)⟩
noncomputable def c1787M : Machine 4 := unpackMachine4 17807361477
noncomputable def c1787tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c80fc1cc0c800f200ff0c3fc000c003f0303f000c1
noncomputable def c1787tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc0033300ccc03f0c33b30ce00038300ecc03803ce
noncomputable def c1787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c1787tl c1787tr
noncomputable def c1787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1787t⟩
theorem c1787tl_closed : every (GhostNGram.checkLocal c1787M c1787S 2) c1787tl.values = true := by
  decide +kernel
theorem c1787tr_closed : every (GhostNGram.checkLocal c1787M c1787S 2) c1787tr.values = true := by
  decide +kernel
theorem c1787t_closed : every (GhostNGram.checkLocal c1787M c1787S 2) c1787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c1787tl c1787tr (by decide +kernel) c1787tl_closed c1787tr_closed
noncomputable def c1787 : VerifiedNonhalting4 := ⟨c1787M,
  GhostNGram.check_neverHalts c1787M c1787S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1787t_closed)⟩
noncomputable def c1788M : Machine 4 := unpackMachine4 17807361497
noncomputable def c1788tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3cbf0f203f0400f20c3c8f3fcfcff003fc000c003f00cff000c1
noncomputable def c1788tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fffc3ffc033003fc30ff00f3800330c038f00efc038c033
noncomputable def c1788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c1788tl c1788tr
noncomputable def c1788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1788t⟩
theorem c1788tl_closed : every (GhostNGram.checkLocal c1788M c1788S 2) c1788tl.values = true := by
  decide +kernel
theorem c1788tr_closed : every (GhostNGram.checkLocal c1788M c1788S 2) c1788tr.values = true := by
  decide +kernel
theorem c1788t_closed : every (GhostNGram.checkLocal c1788M c1788S 2) c1788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c1788tl c1788tr (by decide +kernel) c1788tl_closed c1788tr_closed
noncomputable def c1788 : VerifiedNonhalting4 := ⟨c1788M,
  GhostNGram.check_neverHalts c1788M c1788S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1788t_closed)⟩
noncomputable def c1789M : Machine 4 := unpackMachine4 17807361557
noncomputable def c1789t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc033003fc03ce00038300e000cc0fc1003c803fc000c003f00030430f2
noncomputable def c1789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1789t⟩
theorem c1789t_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789t.values = true := by
  decide +kernel
noncomputable def c1789 : VerifiedNonhalting4 := ⟨c1789M,
  GhostNGram.check_neverHalts c1789M c1789S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1789t_closed)⟩
noncomputable def c1790M : Machine 4 := unpackMachine4 17807361577
noncomputable def c1790tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc130ff00ffc33ff0c0fc000c003f003fc003fc
noncomputable def c1790tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff2ccfc80ff20ffcb30f2cc0c800f20c3c833f2
noncomputable def c1790tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c1790tll c1790tlr
noncomputable def c1790trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fce0cf3b33ce03f3b30ce0c03b300e0c33803ce
noncomputable def c1790trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff00ffcc3ff03ffc00ff000ccc033300fcc0ff
noncomputable def c1790tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212942) c1790trl c1790trr
noncomputable def c1790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c1790tl c1790tr
noncomputable def c1790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1790t⟩
theorem c1790tll_closed : every (GhostNGram.checkLocal c1790M c1790S 2) c1790tll.values = true := by
  decide +kernel
theorem c1790tlr_closed : every (GhostNGram.checkLocal c1790M c1790S 2) c1790tlr.values = true := by
  decide +kernel
theorem c1790tl_closed : every (GhostNGram.checkLocal c1790M c1790S 2) c1790tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c1790tll c1790tlr (by decide +kernel) c1790tll_closed c1790tlr_closed
theorem c1790trl_closed : every (GhostNGram.checkLocal c1790M c1790S 2) c1790trl.values = true := by
  decide +kernel
theorem c1790trr_closed : every (GhostNGram.checkLocal c1790M c1790S 2) c1790trr.values = true := by
  decide +kernel
theorem c1790tr_closed : every (GhostNGram.checkLocal c1790M c1790S 2) c1790tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212942) c1790trl c1790trr (by decide +kernel) c1790trl_closed c1790trr_closed
theorem c1790t_closed : every (GhostNGram.checkLocal c1790M c1790S 2) c1790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c1790tl c1790tr (by decide +kernel) c1790tl_closed c1790tr_closed
noncomputable def c1790 : VerifiedNonhalting4 := ⟨c1790M,
  GhostNGram.check_neverHalts c1790M c1790S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1790t_closed)⟩
noncomputable def c1791M : Machine 4 := unpackMachine4 17807361597
noncomputable def c1791tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x7cc5c00001c0800000000c40100001b4c3100400002594440189f3000078570010a0096615c0000000000c00000085b4c3000000002594441c3d40001e17c
noncomputable def c1791tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x429725985c6e29770785b88f8000400964a465dc3c00095198429700001c260001000002838000485b4ca0e00001985b4c4800040002592a
noncomputable def c1791tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 269513492793090) c1791tll c1791tlr
noncomputable def c1791trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1c3d400001f27004280000240ca5dc0000090389f3000005c7dc89f0001cc865dc88785b89f9c8a21e16e27e8a288785b89fa289f0001cc86
noncomputable def c1791trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xa5dc00964f875dc8801e17dbdc8a200785f6f8a28801e17dbd770f00785b537227c01e16cce289f00785b3300429985b5d3c010a00025767
noncomputable def c1791tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 17810610987) c1791trl c1791trr
noncomputable def c1791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 73216307648882) c1791tl c1791tr
noncomputable def c1791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x2598401e16616c025985b4c00090001c0000), (unpackWindows 13 3 6 0x228a27228977228a27dc89f29770429770f51770f89f30010a000100000), c1791t⟩
theorem c1791tll_closed : every (GhostNGram.checkLocal c1791M c1791S 2) c1791tll.values = true := by
  decide +kernel
theorem c1791tlr_closed : every (GhostNGram.checkLocal c1791M c1791S 2) c1791tlr.values = true := by
  decide +kernel
theorem c1791tl_closed : every (GhostNGram.checkLocal c1791M c1791S 2) c1791tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 269513492793090) c1791tll c1791tlr (by decide +kernel) c1791tll_closed c1791tlr_closed
theorem c1791trl_closed : every (GhostNGram.checkLocal c1791M c1791S 2) c1791trl.values = true := by
  decide +kernel
theorem c1791trr_closed : every (GhostNGram.checkLocal c1791M c1791S 2) c1791trr.values = true := by
  decide +kernel
theorem c1791tr_closed : every (GhostNGram.checkLocal c1791M c1791S 2) c1791tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 17810610987) c1791trl c1791trr (by decide +kernel) c1791trl_closed c1791trr_closed
theorem c1791t_closed : every (GhostNGram.checkLocal c1791M c1791S 2) c1791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 73216307648882) c1791tl c1791tr (by decide +kernel) c1791tl_closed c1791tr_closed
noncomputable def c1791 : VerifiedNonhalting4 := ⟨c1791M,
  GhostNGram.check_neverHalts c1791M c1791S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1791t_closed)⟩
noncomputable def c1792M : Machine 4 := unpackMachine4 2447521217
noncomputable def c1792t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0ce00cc0f200c00c10f0400e
noncomputable def c1792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1792t⟩
theorem c1792t_closed : every (GhostNGram.checkLocal c1792M c1792S 1) c1792t.values = true := by
  decide +kernel
noncomputable def c1792 : VerifiedNonhalting4 := ⟨c1792M,
  GhostNGram.check_neverHalts c1792M c1792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1792t_closed)⟩
noncomputable def c1793M : Machine 4 := unpackMachine4 3727521217
noncomputable def c1793t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e03380330f0403200c000103040f2
noncomputable def c1793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1793t⟩
theorem c1793t_closed : every (GhostNGram.checkLocal c1793M c1793S 1) c1793t.values = true := by
  decide +kernel
noncomputable def c1793 : VerifiedNonhalting4 := ⟨c1793M,
  GhostNGram.check_neverHalts c1793M c1793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1793t_closed)⟩
noncomputable def c1794M : Machine 4 := unpackMachine4 15247537217
noncomputable def c1794t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fc00e00c80f203383c1003400100c0c3003040cd
noncomputable def c1794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1794t⟩
theorem c1794t_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794t.values = true := by
  decide +kernel
noncomputable def c1794 : VerifiedNonhalting4 := ⟨c1794M,
  GhostNGram.check_neverHalts c1794M c1794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1794t_closed)⟩
noncomputable def c1795M : Machine 4 := unpackMachine4 15247545217
noncomputable def c1795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e03380330f040cd00c0c3003040f2
noncomputable def c1795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1795t⟩
theorem c1795t_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795t.values = true := by
  decide +kernel
noncomputable def c1795 : VerifiedNonhalting4 := ⟨c1795M,
  GhostNGram.check_neverHalts c1795M c1795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1795t_closed)⟩
noncomputable def c1796M : Machine 4 := unpackMachine4 15247553217
noncomputable def c1796t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e03380330f040cd00c0c3003040f2
noncomputable def c1796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1796t⟩
theorem c1796t_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796t.values = true := by
  decide +kernel
noncomputable def c1796 : VerifiedNonhalting4 := ⟨c1796M,
  GhostNGram.check_neverHalts c1796M c1796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1796t_closed)⟩
noncomputable def c1797M : Machine 4 := unpackMachine4 15247577217
noncomputable def c1797t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fc0f200380ce03043c100c0c300c040cd
noncomputable def c1797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1797t⟩
theorem c1797t_closed : every (GhostNGram.checkLocal c1797M c1797S 1) c1797t.values = true := by
  decide +kernel
noncomputable def c1797 : VerifiedNonhalting4 := ⟨c1797M,
  GhostNGram.check_neverHalts c1797M c1797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1797t_closed)⟩
noncomputable def c1798M : Machine 4 := unpackMachine4 15247593217
noncomputable def c1798tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cd03f3400c100f0400cd0f3c033f0000c030300c3c03ff0
noncomputable def c1798tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc0f33000fc033f033380033033c8000e003380333
noncomputable def c1798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1798tl c1798tr
noncomputable def c1798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c1798t⟩
theorem c1798tl_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798tl.values = true := by
  decide +kernel
theorem c1798tr_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798tr.values = true := by
  decide +kernel
theorem c1798t_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1798tl c1798tr (by decide +kernel) c1798tl_closed c1798tr_closed
noncomputable def c1798 : VerifiedNonhalting4 := ⟨c1798M,
  GhostNGram.check_neverHalts c1798M c1798S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1798t_closed)⟩
noncomputable def c1799M : Machine 4 := unpackMachine4 15247617217
noncomputable def c1799tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc1ff07cc10f073c103070c100c0c30f004cc1
noncomputable def c1799tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300ff00e033b0ce03cb0f203f70fdc0c800e
noncomputable def c1799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1799tl c1799tr
noncomputable def c1799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1799t⟩
theorem c1799tl_closed : every (GhostNGram.checkLocal c1799M c1799S 1) c1799tl.values = true := by
  decide +kernel
theorem c1799tr_closed : every (GhostNGram.checkLocal c1799M c1799S 1) c1799tr.values = true := by
  decide +kernel
theorem c1799t_closed : every (GhostNGram.checkLocal c1799M c1799S 1) c1799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1799tl c1799tr (by decide +kernel) c1799tl_closed c1799tr_closed
noncomputable def c1799 : VerifiedNonhalting4 := ⟨c1799M,
  GhostNGram.check_neverHalts c1799M c1799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1799t_closed)⟩
noncomputable def c1800M : Machine 4 := unpackMachine4 15247625217
noncomputable def c1800tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff4fc103f70fdc3043c100c0c3003073c1
noncomputable def c1800tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0fccce00cf03330380cec3c8cf2003b0ce
noncomputable def c1800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1800tl c1800tr
noncomputable def c1800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1800t⟩
theorem c1800tl_closed : every (GhostNGram.checkLocal c1800M c1800S 1) c1800tl.values = true := by
  decide +kernel
theorem c1800tr_closed : every (GhostNGram.checkLocal c1800M c1800S 1) c1800tr.values = true := by
  decide +kernel
theorem c1800t_closed : every (GhostNGram.checkLocal c1800M c1800S 1) c1800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1800tl c1800tr (by decide +kernel) c1800tl_closed c1800tr_closed
noncomputable def c1800 : VerifiedNonhalting4 := ⟨c1800M,
  GhostNGram.check_neverHalts c1800M c1800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1800t_closed)⟩
noncomputable def c1801M : Machine 4 := unpackMachine4 15247633217
noncomputable def c1801t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f00fcc3f03380f2003803333f43c103f7c3000c0c300307cfd
noncomputable def c1801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1801t⟩
theorem c1801t_closed : every (GhostNGram.checkLocal c1801M c1801S 1) c1801t.values = true := by
  decide +kernel
noncomputable def c1801 : VerifiedNonhalting4 := ⟨c1801M,
  GhostNGram.check_neverHalts c1801M c1801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1801t_closed)⟩
noncomputable def c1802M : Machine 4 := unpackMachine4 15247657217
noncomputable def c1802t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e03380330f040fd00c0c3003040f2
noncomputable def c1802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1802t⟩
theorem c1802t_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802t.values = true := by
  decide +kernel
noncomputable def c1802 : VerifiedNonhalting4 := ⟨c1802M,
  GhostNGram.check_neverHalts c1802M c1802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1802t_closed)⟩
noncomputable def c1803M : Machine 4 := unpackMachine4 16527521217
noncomputable def c1803tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf070c100c0c010304cc1
noncomputable def c1803tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0ce00cf00e03cb0f200380ce
noncomputable def c1803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1803tl c1803tr
noncomputable def c1803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1803t⟩
theorem c1803tl_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803tl.values = true := by
  decide +kernel
theorem c1803tr_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803tr.values = true := by
  decide +kernel
theorem c1803t_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1803tl c1803tr (by decide +kernel) c1803tl_closed c1803tr_closed
noncomputable def c1803 : VerifiedNonhalting4 := ⟨c1803M,
  GhostNGram.check_neverHalts c1803M c1803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1803t_closed)⟩
noncomputable def c1804M : Machine 4 := unpackMachine4 17807569217
noncomputable def c1804tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cd0f073c13f040c1c30733000c03303cc0cc1
noncomputable def c1804tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc038c0ecfc8ff2003b0f233c8f32cf34c3203c83f2
noncomputable def c1804tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1804tll c1804tlr
noncomputable def c1804trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccf3333f38033c0cccce0f380cecc38f0ec33b3ce
noncomputable def c1804trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff33f03ff0ff00ff03fc3cc3f3cfcc33f
noncomputable def c1804tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c1804trl c1804trr
noncomputable def c1804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1804tl c1804tr
noncomputable def c1804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1804t⟩
theorem c1804tll_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804tll.values = true := by
  decide +kernel
theorem c1804tlr_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804tlr.values = true := by
  decide +kernel
theorem c1804tl_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1804tll c1804tlr (by decide +kernel) c1804tll_closed c1804tlr_closed
theorem c1804trl_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804trl.values = true := by
  decide +kernel
theorem c1804trr_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804trr.values = true := by
  decide +kernel
theorem c1804tr_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c1804trl c1804trr (by decide +kernel) c1804trl_closed c1804trr_closed
theorem c1804t_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1804tl c1804tr (by decide +kernel) c1804tl_closed c1804tr_closed
noncomputable def c1804 : VerifiedNonhalting4 := ⟨c1804M,
  GhostNGram.check_neverHalts c1804M c1804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1804t_closed)⟩
noncomputable def c1805M : Machine 4 := unpackMachine4 17807649217
noncomputable def c1805tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c8c3203c83fd03f70fdcff73c1c3043c13fc00300fc33f00304fc1
noncomputable def c1805tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff03fc0cc03f03fcfce0f3b3cec33800e30380ce3338033
noncomputable def c1805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1805tl c1805tr
noncomputable def c1805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1805t⟩
theorem c1805tl_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805tl.values = true := by
  decide +kernel
theorem c1805tr_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805tr.values = true := by
  decide +kernel
theorem c1805t_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1805tl c1805tr (by decide +kernel) c1805tl_closed c1805tr_closed
noncomputable def c1805 : VerifiedNonhalting4 := ⟨c1805M,
  GhostNGram.check_neverHalts c1805M c1805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1805t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part112
