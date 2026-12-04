import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c1216M : Machine 4 := unpackMachine4 3989511217
noncomputable def c1216tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc8f032fc0c83032f0337c032cc0cbc00d003c4c00d300c400300c0c33030f00c400cd
noncomputable def c1216tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cf3c03ff00f0c30cf003fc00ff0c33003bf0f200fcb30f2fccc830f23c3cb3003
noncomputable def c1216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c1216tl c1216tr
noncomputable def c1216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c1216t⟩
theorem c1216tl_closed : every (GhostNGram.checkLocal c1216M c1216S 2) c1216tl.values = true := by
  decide +kernel
theorem c1216tr_closed : every (GhostNGram.checkLocal c1216M c1216S 2) c1216tr.values = true := by
  decide +kernel
theorem c1216t_closed : every (GhostNGram.checkLocal c1216M c1216S 2) c1216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c1216tl c1216tr (by decide +kernel) c1216tl_closed c1216tr_closed
noncomputable def c1216 : VerifiedNonhalting4 := ⟨c1216M,
  GhostNGram.check_neverHalts c1216M c1216S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1216t_closed)⟩
noncomputable def c1217M : Machine 4 := unpackMachine4 4053511217
noncomputable def c1217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0fcb00e330c0cd00c0c3003c4332
noncomputable def c1217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1217t⟩
theorem c1217t_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217t.values = true := by
  decide +kernel
noncomputable def c1217 : VerifiedNonhalting4 := ⟨c1217M,
  GhostNGram.check_neverHalts c1217M c1217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1217t_closed)⟩
noncomputable def c1218M : Machine 4 := unpackMachine4 4117511217
noncomputable def c1218tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3033400cdc033400f1000c03030cc0c300f1
noncomputable def c1218tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc83332cccc8c332c00c80332c0ccbc332
noncomputable def c1218tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c1218tll c1218tlr
noncomputable def c1218trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3000c0003c000fc3f200fcb03f230fc8c00e
noncomputable def c1218trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc33fc00f0c33ff0c30c30f30c33c30cc00f
noncomputable def c1218tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12291) c1218trl c1218trr
noncomputable def c1218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258866) c1218tl c1218tr
noncomputable def c1218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1218t⟩
theorem c1218tll_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218tll.values = true := by
  decide +kernel
theorem c1218tlr_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218tlr.values = true := by
  decide +kernel
theorem c1218tl_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c1218tll c1218tlr (by decide +kernel) c1218tll_closed c1218tlr_closed
theorem c1218trl_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218trl.values = true := by
  decide +kernel
theorem c1218trr_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218trr.values = true := by
  decide +kernel
theorem c1218tr_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12291) c1218trl c1218trr (by decide +kernel) c1218trl_closed c1218trr_closed
theorem c1218t_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258866) c1218tl c1218tr (by decide +kernel) c1218tl_closed c1218tr_closed
noncomputable def c1218 : VerifiedNonhalting4 := ⟨c1218M,
  GhostNGram.check_neverHalts c1218M c1218S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1218t_closed)⟩
noncomputable def c1219M : Machine 4 := unpackMachine4 4309511217
noncomputable def c1219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf3c0ccc3cc383f2c038c0300c830d03340f100c0c300034332
noncomputable def c1219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1219t⟩
theorem c1219t_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219t.values = true := by
  decide +kernel
noncomputable def c1219 : VerifiedNonhalting4 := ⟨c1219M,
  GhostNGram.check_neverHalts c1219M c1219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1219t_closed)⟩
noncomputable def c1220M : Machine 4 := unpackMachine4 4373511217
noncomputable def c1220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3333f00e0c3b30e033433200c0c3003c43f2
noncomputable def c1220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1220t⟩
theorem c1220t_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220t.values = true := by
  decide +kernel
noncomputable def c1220 : VerifiedNonhalting4 := ⟨c1220M,
  GhostNGram.check_neverHalts c1220M c1220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1220t_closed)⟩
noncomputable def c1221M : Machine 4 := unpackMachine4 4437511217
noncomputable def c1221tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00cb00cd303340032003c700f1000c03030cc0c000cd
noncomputable def c1221tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f2003cb00f2303c8333200ccb033230ccb3332
noncomputable def c1221tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1221tll c1221tlr
noncomputable def c1221trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000fcc30cf0c30003f300330fc8c00e0c00c30c3
noncomputable def c1221trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330cf0cc3f330f0c33f030f0c03f300f00c3cc30f
noncomputable def c1221tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49167) c1221trl c1221trr
noncomputable def c1221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c1221tl c1221tr
noncomputable def c1221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c1221t⟩
theorem c1221tll_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221tll.values = true := by
  decide +kernel
theorem c1221tlr_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221tlr.values = true := by
  decide +kernel
theorem c1221tl_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1221tll c1221tlr (by decide +kernel) c1221tll_closed c1221tlr_closed
theorem c1221trl_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221trl.values = true := by
  decide +kernel
theorem c1221trr_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221trr.values = true := by
  decide +kernel
theorem c1221tr_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49167) c1221trl c1221trr (by decide +kernel) c1221trl_closed c1221trr_closed
theorem c1221t_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c1221tl c1221tr (by decide +kernel) c1221tl_closed c1221tr_closed
noncomputable def c1221 : VerifiedNonhalting4 := ⟨c1221M,
  GhostNGram.check_neverHalts c1221M c1221S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1221t_closed)⟩
noncomputable def c1222M : Machine 4 := unpackMachine4 4757511217
noncomputable def c1222tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcccbc03200cc8f332003c400cd000c03030cc0c3c0cd
noncomputable def c1222tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cffc3ccf00ffc03ff0333003b30333c0cc30f3
noncomputable def c1222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1222tl c1222tr
noncomputable def c1222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c1222t⟩
theorem c1222tl_closed : every (GhostNGram.checkLocal c1222M c1222S 2) c1222tl.values = true := by
  decide +kernel
theorem c1222tr_closed : every (GhostNGram.checkLocal c1222M c1222S 2) c1222tr.values = true := by
  decide +kernel
theorem c1222t_closed : every (GhostNGram.checkLocal c1222M c1222S 2) c1222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1222tl c1222tr (by decide +kernel) c1222tl_closed c1222tr_closed
noncomputable def c1222 : VerifiedNonhalting4 := ⟨c1222M,
  GhostNGram.check_neverHalts c1222M c1222S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1222t_closed)⟩
noncomputable def c1223M : Machine 4 := unpackMachine4 4949511217
noncomputable def c1223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cff3333f3cecc3b0ce33cc3f20f3433203c403030c0f30033700e
noncomputable def c1223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1223t⟩
theorem c1223t_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223t.values = true := by
  decide +kernel
noncomputable def c1223 : VerifiedNonhalting4 := ⟨c1223M,
  GhostNGram.check_neverHalts c1223M c1223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1223t_closed)⟩
noncomputable def c1224M : Machine 4 := unpackMachine4 5013511217
noncomputable def c1224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80cd0cc8f3000c0c300cc00f1
noncomputable def c1224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cff3333f3cecc3b0ce0f38cf3
noncomputable def c1224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c1224tl c1224tr
noncomputable def c1224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1224t⟩
theorem c1224tl_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224tl.values = true := by
  decide +kernel
theorem c1224tr_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224tr.values = true := by
  decide +kernel
theorem c1224t_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c1224tl c1224tr (by decide +kernel) c1224tl_closed c1224tr_closed
noncomputable def c1224 : VerifiedNonhalting4 := ⟨c1224M,
  GhostNGram.check_neverHalts c1224M c1224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1224t_closed)⟩
noncomputable def c1225M : Machine 4 := unpackMachine4 5077511217
noncomputable def c1225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf0f3c0cec03b30e33cc0cd0cc833000c0c3003c43f2
noncomputable def c1225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1225t⟩
theorem c1225t_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225t.values = true := by
  decide +kernel
noncomputable def c1225 : VerifiedNonhalting4 := ⟨c1225M,
  GhostNGram.check_neverHalts c1225M c1225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1225t_closed)⟩
noncomputable def c1226M : Machine 4 := unpackMachine4 3925519217
noncomputable def c1226t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c303333f0cec03b30ecf380cd03c43f103c003030c0f300fc03f2
noncomputable def c1226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1226t⟩
theorem c1226t_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226t.values = true := by
  decide +kernel
noncomputable def c1226 : VerifiedNonhalting4 := ⟨c1226M,
  GhostNGram.check_neverHalts c1226M c1226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1226t_closed)⟩
noncomputable def c1227M : Machine 4 := unpackMachine4 3989519217
noncomputable def c1227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333f00e0c0c0cd00c0c3003c43f2
noncomputable def c1227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1227t⟩
theorem c1227t_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227t.values = true := by
  decide +kernel
noncomputable def c1227 : VerifiedNonhalting4 := ⟨c1227M,
  GhostNGram.check_neverHalts c1227M c1227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1227t_closed)⟩
noncomputable def c1228M : Machine 4 := unpackMachine4 4053519217
noncomputable def c1228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcb3f203cbccdc0cb0f2c3370f10337c3000c0c3003c4ccd
noncomputable def c1228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf3c3c30fcc3ff0ffc0f3033c0cc03ffcb00e0c0cc0f
noncomputable def c1228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1228tl c1228tr
noncomputable def c1228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1228t⟩
theorem c1228tl_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228tl.values = true := by
  decide +kernel
theorem c1228tr_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228tr.values = true := by
  decide +kernel
theorem c1228t_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1228tl c1228tr (by decide +kernel) c1228tl_closed c1228tr_closed
noncomputable def c1228 : VerifiedNonhalting4 := ⟨c1228M,
  GhostNGram.check_neverHalts c1228M c1228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1228t_closed)⟩
noncomputable def c1229M : Machine 4 := unpackMachine4 4117519217
noncomputable def c1229tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340cdc3340f100c0c30f0c30f1
noncomputable def c1229tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcb3f23fcb0f200cb03203c83f2
noncomputable def c1229tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1229tll c1229tlr
noncomputable def c1229trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf03fc0c303000f003300f303
noncomputable def c1229trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33ff0f333f30f003cc0f0c3cf0f
noncomputable def c1229tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12483) c1229trl c1229trr
noncomputable def c1229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c1229tl c1229tr
noncomputable def c1229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1229t⟩
theorem c1229tll_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229tll.values = true := by
  decide +kernel
theorem c1229tlr_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229tlr.values = true := by
  decide +kernel
theorem c1229tl_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1229tll c1229tlr (by decide +kernel) c1229tll_closed c1229tlr_closed
theorem c1229trl_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229trl.values = true := by
  decide +kernel
theorem c1229trr_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229trr.values = true := by
  decide +kernel
theorem c1229tr_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12483) c1229trl c1229trr (by decide +kernel) c1229trl_closed c1229trr_closed
theorem c1229t_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c1229tl c1229tr (by decide +kernel) c1229tl_closed c1229tr_closed
noncomputable def c1229 : VerifiedNonhalting4 := ⟨c1229M,
  GhostNGram.check_neverHalts c1229M c1229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1229t_closed)⟩
noncomputable def c1230M : Machine 4 := unpackMachine4 4245519217
noncomputable def c1230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccfc03b30e0c0c0cd00c0c3003c43f2
noncomputable def c1230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1230t⟩
theorem c1230t_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230t.values = true := by
  decide +kernel
noncomputable def c1230 : VerifiedNonhalting4 := ⟨c1230M,
  GhostNGram.check_neverHalts c1230M c1230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1230t_closed)⟩
noncomputable def c1231M : Machine 4 := unpackMachine4 4309519217
noncomputable def c1231tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30cc800f2300c8c30d00334cc323003400f1000340031000c03030030c4cc0d
noncomputable def c1231tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0f0c33f30c300c0f33030c03f30030f00c000330038cc0e0c00f3c03
noncomputable def c1231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1231tl c1231tr
noncomputable def c1231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c1231t⟩
theorem c1231tl_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231tl.values = true := by
  decide +kernel
theorem c1231tr_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231tr.values = true := by
  decide +kernel
theorem c1231t_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1231tl c1231tr (by decide +kernel) c1231tl_closed c1231tr_closed
noncomputable def c1231 : VerifiedNonhalting4 := ⟨c1231M,
  GhostNGram.check_neverHalts c1231M c1231S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1231t_closed)⟩
noncomputable def c1232M : Machine 4 := unpackMachine4 4373519217
noncomputable def c1232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf03333cc03c03b30e0c0c0320fc80f100c0c30033400e
noncomputable def c1232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1232t⟩
theorem c1232t_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232t.values = true := by
  decide +kernel
noncomputable def c1232 : VerifiedNonhalting4 := ⟨c1232M,
  GhostNGram.check_neverHalts c1232M c1232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1232t_closed)⟩
noncomputable def c1233M : Machine 4 := unpackMachine4 4437519217
noncomputable def c1233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333f30e000c30303343f200c0c3003c700e
noncomputable def c1233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1233t⟩
theorem c1233t_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233t.values = true := by
  decide +kernel
noncomputable def c1233 : VerifiedNonhalting4 := ⟨c1233M,
  GhostNGram.check_neverHalts c1233M c1233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1233t_closed)⟩
noncomputable def c1234M : Machine 4 := unpackMachine4 4565519217
noncomputable def c1234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c333333f0cec03b30ecf383cd03c40cd33c003030c0f303fc03f2
noncomputable def c1234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1234t⟩
theorem c1234t_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234t.values = true := by
  decide +kernel
noncomputable def c1234 : VerifiedNonhalting4 := ⟨c1234M,
  GhostNGram.check_neverHalts c1234M c1234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1234t_closed)⟩
noncomputable def c1235M : Machine 4 := unpackMachine4 4629519217
noncomputable def c1235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x334cf13fc4f3000c0c300cc00f1
noncomputable def c1235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c333333c3cec03b30ec33b3ce
noncomputable def c1235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1235tl c1235tr
noncomputable def c1235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1235t⟩
theorem c1235tl_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235tl.values = true := by
  decide +kernel
theorem c1235tr_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235tr.values = true := by
  decide +kernel
theorem c1235t_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1235tl c1235tr (by decide +kernel) c1235tl_closed c1235tr_closed
noncomputable def c1235 : VerifiedNonhalting4 := ⟨c1235M,
  GhostNGram.check_neverHalts c1235M c1235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1235t_closed)⟩
noncomputable def c1236M : Machine 4 := unpackMachine4 4693519217
noncomputable def c1236tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340cdc3340f100c0c30f0c30f1
noncomputable def c1236tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcbcf20fcb0f2c0cbc3203c8cf2
noncomputable def c1236tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1236tll c1236tlr
noncomputable def c1236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33ff0f333f30ff03c30f3c3ff33ccccf33f0cfff2c038c330cccc0f
noncomputable def c1236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1236tl c1236tr
noncomputable def c1236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1236t⟩
theorem c1236tll_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236tll.values = true := by
  decide +kernel
theorem c1236tlr_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236tlr.values = true := by
  decide +kernel
theorem c1236tl_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1236tll c1236tlr (by decide +kernel) c1236tll_closed c1236tlr_closed
theorem c1236tr_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236tr.values = true := by
  decide +kernel
theorem c1236t_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1236tl c1236tr (by decide +kernel) c1236tl_closed c1236tr_closed
noncomputable def c1236 : VerifiedNonhalting4 := ⟨c1236M,
  GhostNGram.check_neverHalts c1236M c1236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1236t_closed)⟩
noncomputable def c1237M : Machine 4 := unpackMachine4 4757519217
noncomputable def c1237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcb3f23fcb0f2c0c80f20fc8ccd03370cd03c403030c3c30c3c7ccd
noncomputable def c1237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33ff0f333f30ff03c30f3c3fcf3fccccf3ccccc33f0cc3333cccc0f
noncomputable def c1237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c1237tl c1237tr
noncomputable def c1237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1237t⟩
theorem c1237tl_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tl.values = true := by
  decide +kernel
theorem c1237tr_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tr.values = true := by
  decide +kernel
theorem c1237t_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c1237tl c1237tr (by decide +kernel) c1237tl_closed c1237tr_closed
noncomputable def c1237 : VerifiedNonhalting4 := ⟨c1237M,
  GhostNGram.check_neverHalts c1237M c1237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1237t_closed)⟩
noncomputable def c1238M : Machine 4 := unpackMachine4 4885519217
noncomputable def c1238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0cccccfc33b00ecc3b3ce03340f10fc4f3000c0c3003c03f2
noncomputable def c1238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1238t⟩
theorem c1238t_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238t.values = true := by
  decide +kernel
noncomputable def c1238 : VerifiedNonhalting4 := ⟨c1238M,
  GhostNGram.check_neverHalts c1238M c1238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1238t_closed)⟩
noncomputable def c1239M : Machine 4 := unpackMachine4 4949519217
noncomputable def c1239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccfc03b30e0ccc0cd00c0c3003c43f2
noncomputable def c1239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1239t⟩
theorem c1239t_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239t.values = true := by
  decide +kernel
noncomputable def c1239 : VerifiedNonhalting4 := ⟨c1239M,
  GhostNGram.check_neverHalts c1239M c1239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1239t_closed)⟩
noncomputable def c1240M : Machine 4 := unpackMachine4 5013519217
noncomputable def c1240tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x334c0cd003c43f30cfcc00cf10ccc33c3000cc33030000c030300f0c33330
noncomputable def c1240tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00e33038c3f2333c803f233fc8cf32303c8cc3233334c03230cc80cf2
noncomputable def c1240tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1240tll c1240tlr
noncomputable def c1240trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3cf3cf3ccccc03330cccf3f33cc0ccc3ce33f380cce33c38c0ce3333b3c33
noncomputable def c1240trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333cfcff3c3ccf0c33f30cfcf33f330f0fc3f3c0fcffcf300f0cc3f3f0f
noncomputable def c1240tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209907) c1240trl c1240trr
noncomputable def c1240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49934) c1240tl c1240tr
noncomputable def c1240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1240t⟩
theorem c1240tll_closed : every (GhostNGram.checkLocal c1240M c1240S 2) c1240tll.values = true := by
  decide +kernel
theorem c1240tlr_closed : every (GhostNGram.checkLocal c1240M c1240S 2) c1240tlr.values = true := by
  decide +kernel
theorem c1240tl_closed : every (GhostNGram.checkLocal c1240M c1240S 2) c1240tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1240tll c1240tlr (by decide +kernel) c1240tll_closed c1240tlr_closed
theorem c1240trl_closed : every (GhostNGram.checkLocal c1240M c1240S 2) c1240trl.values = true := by
  decide +kernel
theorem c1240trr_closed : every (GhostNGram.checkLocal c1240M c1240S 2) c1240trr.values = true := by
  decide +kernel
theorem c1240tr_closed : every (GhostNGram.checkLocal c1240M c1240S 2) c1240tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209907) c1240trl c1240trr (by decide +kernel) c1240trl_closed c1240trr_closed
theorem c1240t_closed : every (GhostNGram.checkLocal c1240M c1240S 2) c1240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49934) c1240tl c1240tr (by decide +kernel) c1240tl_closed c1240tr_closed
noncomputable def c1240 : VerifiedNonhalting4 := ⟨c1240M,
  GhostNGram.check_neverHalts c1240M c1240S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1240t_closed)⟩
noncomputable def c1241M : Machine 4 := unpackMachine4 5077519217
noncomputable def c1241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0fccccf0ccf0cecf380f3c0380cd0fc8f3000c0c3003c730e
noncomputable def c1241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1241t⟩
theorem c1241t_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241t.values = true := by
  decide +kernel
noncomputable def c1241 : VerifiedNonhalting4 := ⟨c1241M,
  GhostNGram.check_neverHalts c1241M c1241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1241t_closed)⟩
noncomputable def c1242M : Machine 4 := unpackMachine4 3861535237
noncomputable def c1242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0c03c70f0cfc0c0c0cc333000c303030c0f30
noncomputable def c1242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3cecf38ccfc03b30e3fc40fd0fcb0ce
noncomputable def c1242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1242tl c1242tr
noncomputable def c1242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1242t⟩
theorem c1242tl_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242tl.values = true := by
  decide +kernel
theorem c1242tr_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242tr.values = true := by
  decide +kernel
theorem c1242t_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1242tl c1242tr (by decide +kernel) c1242tl_closed c1242tr_closed
noncomputable def c1242 : VerifiedNonhalting4 := ⟨c1242M,
  GhostNGram.check_neverHalts c1242M c1242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1242t_closed)⟩
noncomputable def c1243M : Machine 4 := unpackMachine4 3861535337
noncomputable def c1243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf03f43f2c038c0c00c0c3000300f1
noncomputable def c1243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1243t⟩
theorem c1243t_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243t.values = true := by
  decide +kernel
noncomputable def c1243 : VerifiedNonhalting4 := ⟨c1243M,
  GhostNGram.check_neverHalts c1243M c1243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1243t_closed)⟩
noncomputable def c1244M : Machine 4 := unpackMachine4 3861535357
noncomputable def c1244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf03f43f2c0380f100c0c30303003d
noncomputable def c1244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1244t⟩
theorem c1244t_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244t.values = true := by
  decide +kernel
noncomputable def c1244 : VerifiedNonhalting4 := ⟨c1244M,
  GhostNGram.check_neverHalts c1244M c1244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1244t_closed)⟩
noncomputable def c1245M : Machine 4 := unpackMachine4 3861535377
noncomputable def c1245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0fc800ec0380f100c0c3030300fd
noncomputable def c1245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1245t⟩
theorem c1245t_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245t.values = true := by
  decide +kernel
noncomputable def c1245 : VerifiedNonhalting4 := ⟨c1245M,
  GhostNGram.check_neverHalts c1245M c1245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1245t_closed)⟩
noncomputable def c1246M : Machine 4 := unpackMachine4 3861535437
noncomputable def c1246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc038ccf33f7cfd0fcbc3c03c7c3000c0c3030f00fd
noncomputable def c1246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1246t⟩
theorem c1246t_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246t.values = true := by
  decide +kernel
noncomputable def c1246 : VerifiedNonhalting4 := ⟨c1246M,
  GhostNGram.check_neverHalts c1246M c1246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1246t_closed)⟩
noncomputable def c1247M : Machine 4 := unpackMachine4 3861535457
noncomputable def c1247tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c7cf1f0c7f3103c4c3c0cf033000c0c303cc0f3c
noncomputable def c1247tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf0f3b3ce3f3b30ec3383f2ffc40fdc038cce
noncomputable def c1247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1247tl c1247tr
noncomputable def c1247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1247t⟩
theorem c1247tl_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247tl.values = true := by
  decide +kernel
theorem c1247tr_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247tr.values = true := by
  decide +kernel
theorem c1247t_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1247tl c1247tr (by decide +kernel) c1247tl_closed c1247tr_closed
noncomputable def c1247 : VerifiedNonhalting4 := ⟨c1247M,
  GhostNGram.check_neverHalts c1247M c1247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1247t_closed)⟩
noncomputable def c1248M : Machine 4 := unpackMachine4 3861535537
noncomputable def c1248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f3c03f03f000c0c303cc0c3c
noncomputable def c1248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3f3ce333f30e03f43f2c03b0ce
noncomputable def c1248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1248tl c1248tr
noncomputable def c1248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1248t⟩
theorem c1248tl_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248tl.values = true := by
  decide +kernel
theorem c1248tr_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248tr.values = true := by
  decide +kernel
theorem c1248t_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1248tl c1248tr (by decide +kernel) c1248tl_closed c1248tr_closed
noncomputable def c1248 : VerifiedNonhalting4 := ⟨c1248M,
  GhostNGram.check_neverHalts c1248M c1248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1248t_closed)⟩
noncomputable def c1249M : Machine 4 := unpackMachine4 3861535557
noncomputable def c1249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c3f2c0380f100c0c3030f00fd
noncomputable def c1249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1249t⟩
theorem c1249t_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249t.values = true := by
  decide +kernel
noncomputable def c1249 : VerifiedNonhalting4 := ⟨c1249M,
  GhostNGram.check_neverHalts c1249M c1249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1249t_closed)⟩
noncomputable def c1250M : Machine 4 := unpackMachine4 3861535577
noncomputable def c1250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x338ccf0fcb00ecc38f3c03c433000c0c3030f00fd
noncomputable def c1250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1250t⟩
theorem c1250t_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250t.values = true := by
  decide +kernel
noncomputable def c1250 : VerifiedNonhalting4 := ⟨c1250M,
  GhostNGram.check_neverHalts c1250M c1250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1250t_closed)⟩
noncomputable def c1251M : Machine 4 := unpackMachine4 3861535597
noncomputable def c1251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c00ec0380cf03c40fd00c0c3030f03f2
noncomputable def c1251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1251t⟩
theorem c1251t_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251t.values = true := by
  decide +kernel
noncomputable def c1251 : VerifiedNonhalting4 := ⟨c1251M,
  GhostNGram.check_neverHalts c1251M c1251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1251t_closed)⟩
noncomputable def c1252M : Machine 4 := unpackMachine4 3861543237
noncomputable def c1252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc7ff1fcc40f1f3c43f00c30f3000c0c3003c3c31
noncomputable def c1252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3cccecf38fcec03b30e3cf40fd0fcb0ce
noncomputable def c1252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1252tl c1252tr
noncomputable def c1252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1252t⟩
theorem c1252tl_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252tl.values = true := by
  decide +kernel
theorem c1252tr_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252tr.values = true := by
  decide +kernel
theorem c1252t_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1252tl c1252tr (by decide +kernel) c1252tl_closed c1252tr_closed
noncomputable def c1252 : VerifiedNonhalting4 := ⟨c1252M,
  GhostNGram.check_neverHalts c1252M c1252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1252t_closed)⟩
noncomputable def c1253M : Machine 4 := unpackMachine4 3861543257
noncomputable def c1253t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcce333c0fd0fcb00ef0c40f100c0c300c30c3d
noncomputable def c1253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1253t⟩
theorem c1253t_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253t.values = true := by
  decide +kernel
noncomputable def c1253 : VerifiedNonhalting4 := ⟨c1253M,
  GhostNGram.check_neverHalts c1253M c1253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1253t_closed)⟩
noncomputable def c1254M : Machine 4 := unpackMachine4 3861543337
noncomputable def c1254tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f40f1f3c7ff10c33c3100c0c303cc3f31
noncomputable def c1254tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3f3ce3f38ccfcc3b0ce03f43f2c038cce
noncomputable def c1254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1254tl c1254tr
noncomputable def c1254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1254t⟩
theorem c1254tl_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254tl.values = true := by
  decide +kernel
theorem c1254tr_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254tr.values = true := by
  decide +kernel
theorem c1254t_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1254tl c1254tr (by decide +kernel) c1254tl_closed c1254tr_closed
noncomputable def c1254 : VerifiedNonhalting4 := ⟨c1254M,
  GhostNGram.check_neverHalts c1254M c1254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1254t_closed)⟩
noncomputable def c1255M : Machine 4 := unpackMachine4 3861543437
noncomputable def c1255tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf130f4f3cfcf3c3133c3cf000c0c30f0c033c
noncomputable def c1255tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cce333c3f2c038cce0ff4ffd03f4cfdf3f7ffd
noncomputable def c1255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1255tl c1255tr
noncomputable def c1255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1255t⟩
theorem c1255tl_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255tl.values = true := by
  decide +kernel
theorem c1255tr_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255tr.values = true := by
  decide +kernel
theorem c1255t_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1255tl c1255tr (by decide +kernel) c1255tl_closed c1255tr_closed
noncomputable def c1255 : VerifiedNonhalting4 := ⟨c1255M,
  GhostNGram.check_neverHalts c1255M c1255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1255t_closed)⟩
noncomputable def c1256M : Machine 4 := unpackMachine4 3861543457
noncomputable def c1256tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc7ff103c4cf1f3c433cf0c433000c0c303cc3f31
noncomputable def c1256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf0f3b3ce3f3b30ec3383f23cf40fdc038cce
noncomputable def c1256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1256tl c1256tr
noncomputable def c1256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1256t⟩
theorem c1256tl_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256tl.values = true := by
  decide +kernel
theorem c1256tr_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256tr.values = true := by
  decide +kernel
theorem c1256t_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1256tl c1256tr (by decide +kernel) c1256tl_closed c1256tr_closed
noncomputable def c1256 : VerifiedNonhalting4 := ⟨c1256M,
  GhostNGram.check_neverHalts c1256M c1256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1256t_closed)⟩
noncomputable def c1257M : Machine 4 := unpackMachine4 3861543537
noncomputable def c1257tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1ffc7f3103c7cf103c033c00c0c303cc3c31
noncomputable def c1257tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3cccecf38fcec03b30e3cf40fd0fcb0ce
noncomputable def c1257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1257tl c1257tr
noncomputable def c1257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1257t⟩
theorem c1257tl_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257tl.values = true := by
  decide +kernel
theorem c1257tr_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257tr.values = true := by
  decide +kernel
theorem c1257t_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1257tl c1257tr (by decide +kernel) c1257tl_closed c1257tr_closed
noncomputable def c1257 : VerifiedNonhalting4 := ⟨c1257M,
  GhostNGram.check_neverHalts c1257M c1257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1257t_closed)⟩
noncomputable def c1258M : Machine 4 := unpackMachine4 3861543557
noncomputable def c1258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f40f1f3c7ff10cf3c3100c0c303cc3f31
noncomputable def c1258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3f3ce3f38ccfcc3b0ce03f43f2c038cce
noncomputable def c1258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1258tl c1258tr
noncomputable def c1258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1258t⟩
theorem c1258tl_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258tl.values = true := by
  decide +kernel
theorem c1258tr_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258tr.values = true := by
  decide +kernel
theorem c1258t_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1258tl c1258tr (by decide +kernel) c1258tl_closed c1258tr_closed
noncomputable def c1258 : VerifiedNonhalting4 := ⟨c1258M,
  GhostNGram.check_neverHalts c1258M c1258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1258t_closed)⟩
noncomputable def c1259M : Machine 4 := unpackMachine4 3861551237
noncomputable def c1259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0fcb00e30380f100c0c3000300fd
noncomputable def c1259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1259t⟩
theorem c1259t_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259t.values = true := by
  decide +kernel
noncomputable def c1259 : VerifiedNonhalting4 := ⟨c1259M,
  GhostNGram.check_neverHalts c1259M c1259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1259t_closed)⟩
noncomputable def c1260M : Machine 4 := unpackMachine4 3861551337
noncomputable def c1260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0fcb00e30380f100c0c3000300fd
noncomputable def c1260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1260t⟩
theorem c1260t_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260t.values = true := by
  decide +kernel
noncomputable def c1260 : VerifiedNonhalting4 := ⟨c1260M,
  GhostNGram.check_neverHalts c1260M c1260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1260t_closed)⟩
noncomputable def c1261M : Machine 4 := unpackMachine4 3861551437
noncomputable def c1261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0fcb00e30380f100c0c3000f00fd
noncomputable def c1261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1261t⟩
theorem c1261t_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261t.values = true := by
  decide +kernel
noncomputable def c1261 : VerifiedNonhalting4 := ⟨c1261M,
  GhostNGram.check_neverHalts c1261M c1261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1261t_closed)⟩
noncomputable def c1262M : Machine 4 := unpackMachine4 3861551457
noncomputable def c1262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf3c380ce30383f2c03b30e03c4c313cc433000c0c3000f00fd
noncomputable def c1262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1262t⟩
theorem c1262t_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262t.values = true := by
  decide +kernel
noncomputable def c1262 : VerifiedNonhalting4 := ⟨c1262M,
  GhostNGram.check_neverHalts c1262M c1262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1262t_closed)⟩
noncomputable def c1263M : Machine 4 := unpackMachine4 3861551537
noncomputable def c1263tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40f10fc40f000c0c303cc003c
noncomputable def c1263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3f3ce333cf0ec038c0ecc3b0ce
noncomputable def c1263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1263tl c1263tr
noncomputable def c1263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1263t⟩
theorem c1263tl_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tl.values = true := by
  decide +kernel
theorem c1263tr_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tr.values = true := by
  decide +kernel
theorem c1263t_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1263tl c1263tr (by decide +kernel) c1263tl_closed c1263tr_closed
noncomputable def c1263 : VerifiedNonhalting4 := ⟨c1263M,
  GhostNGram.check_neverHalts c1263M c1263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1263t_closed)⟩
noncomputable def c1264M : Machine 4 := unpackMachine4 3861551557
noncomputable def c1264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0fcb00e30380f100c0c3000f00fd
noncomputable def c1264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1264t⟩
theorem c1264t_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264t.values = true := by
  decide +kernel
noncomputable def c1264 : VerifiedNonhalting4 := ⟨c1264M,
  GhostNGram.check_neverHalts c1264M c1264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1264t_closed)⟩
noncomputable def c1265M : Machine 4 := unpackMachine4 3925559217
noncomputable def c1265tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9b2e002b6e000000032819b263cd36c0003800adb88b2e002b6e26c88f34db000263cd36c00088f34db00000000060197400001808b223cd36c22c98f34db0
noncomputable def c1265tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1916669b8cd04d99a6e335936669b8c500019a6e334116669b8cd04599a6e315916669b8c58b2e000f2866cb8003ca100019a6e314136669b8c5
noncomputable def c1265tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1423773) c1265tll c1265tlr
noncomputable def c1265trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x645801e6f481160079a5e04d80002ea99360000baa045801e6f48000006538201dc0001438136015b9dd0458056e775916015b9dd64d8056e775977000050e
noncomputable def c1265trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x22c88f3466f9b223cd19be2c9800a66f9b2600299bc0088f3466f000e000dc5e2cb800376704d801e69799360079a5e9b2e000100c009800a66f
noncomputable def c1265tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1723892996702) c1265trl c1265trr
noncomputable def c1265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1732590024909) c1265tl c1265tr
noncomputable def c1265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x791e6800280018000), (unpackWindows 14 3 5 0x26cbc5979b27164c009cd918b220045936026c645808b00038000), c1265t⟩
theorem c1265tll_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265tll.values = true := by
  decide +kernel
theorem c1265tlr_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265tlr.values = true := by
  decide +kernel
theorem c1265tl_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1423773) c1265tll c1265tlr (by decide +kernel) c1265tll_closed c1265tlr_closed
theorem c1265trl_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265trl.values = true := by
  decide +kernel
theorem c1265trr_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265trr.values = true := by
  decide +kernel
theorem c1265tr_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1723892996702) c1265trl c1265trr (by decide +kernel) c1265trl_closed c1265trr_closed
theorem c1265t_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1732590024909) c1265tl c1265tr (by decide +kernel) c1265tl_closed c1265tr_closed
noncomputable def c1265 : VerifiedNonhalting4 := ⟨c1265M,
  GhostNGram.check_neverHalts c1265M c1265S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1265t_closed)⟩
noncomputable def c1266M : Machine 4 := unpackMachine4 3989559217
noncomputable def c1266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfdc0c80fdc3f4cfdc0c40f100c0c30f0c30f1
noncomputable def c1266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cc03303fc0f3fcbff2f3c83f2cfcb00e
noncomputable def c1266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1266tl c1266tr
noncomputable def c1266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1266t⟩
theorem c1266tl_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266tl.values = true := by
  decide +kernel
theorem c1266tr_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266tr.values = true := by
  decide +kernel
theorem c1266t_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1266tl c1266tr (by decide +kernel) c1266tl_closed c1266tr_closed
noncomputable def c1266 : VerifiedNonhalting4 := ⟨c1266M,
  GhostNGram.check_neverHalts c1266M c1266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1266t_closed)⟩
noncomputable def c1267M : Machine 4 := unpackMachine4 4053559217
noncomputable def c1267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb0fd33f7cfd03c70f100c0c30f0c00fd
noncomputable def c1267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf303fc0f333f00ecfc8ff2ffc8c03
noncomputable def c1267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1267tl c1267tr
noncomputable def c1267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1267t⟩
theorem c1267tl_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267tl.values = true := by
  decide +kernel
theorem c1267tr_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267tr.values = true := by
  decide +kernel
theorem c1267t_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1267tl c1267tr (by decide +kernel) c1267tl_closed c1267tr_closed
noncomputable def c1267 : VerifiedNonhalting4 := ⟨c1267M,
  GhostNGram.check_neverHalts c1267M c1267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1267t_closed)⟩
noncomputable def c1268M : Machine 4 := unpackMachine4 4117559217
noncomputable def c1268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30320fcb0fd33f7cfd03c70f100c0c30f0c00fd
noncomputable def c1268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc0ff03cccf000f0033fcbff2c038c03
noncomputable def c1268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1268tl c1268tr
noncomputable def c1268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1268t⟩
theorem c1268tl_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268tl.values = true := by
  decide +kernel
theorem c1268tr_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268tr.values = true := by
  decide +kernel
theorem c1268t_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1268tl c1268tr (by decide +kernel) c1268tl_closed c1268tr_closed
noncomputable def c1268 : VerifiedNonhalting4 := ⟨c1268M,
  GhostNGram.check_neverHalts c1268M c1268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1268t_closed)⟩
noncomputable def c1269M : Machine 4 := unpackMachine4 4309559217
noncomputable def c1269tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f703d03f70fd03c70f100c0c30f0c003d
noncomputable def c1269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc0ff03cccfffcb00e0fcb3f23fc8c03
noncomputable def c1269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1269tl c1269tr
noncomputable def c1269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1269t⟩
theorem c1269tl_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269tl.values = true := by
  decide +kernel
theorem c1269tr_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269tr.values = true := by
  decide +kernel
theorem c1269t_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1269tl c1269tr (by decide +kernel) c1269tl_closed c1269tr_closed
noncomputable def c1269 : VerifiedNonhalting4 := ⟨c1269M,
  GhostNGram.check_neverHalts c1269M c1269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1269t_closed)⟩
noncomputable def c1270M : Machine 4 := unpackMachine4 4373559217
noncomputable def c1270t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33cc00ecc00c300f003f4c032000c03030003c403f2
noncomputable def c1270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1270t⟩
theorem c1270t_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270t.values = true := by
  decide +kernel
noncomputable def c1270 : VerifiedNonhalting4 := ⟨c1270M,
  GhostNGram.check_neverHalts c1270M c1270S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1270t_closed)⟩
noncomputable def c1271M : Machine 4 := unpackMachine4 4437559217
noncomputable def c1271tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cb0fd33f7cfd03c70f100c0c30f0c00fd
noncomputable def c1271tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f00f303fc0fc038c03cfc8ff2ffc800f
noncomputable def c1271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1271tl c1271tr
noncomputable def c1271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1271t⟩
theorem c1271tl_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271tl.values = true := by
  decide +kernel
theorem c1271tr_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271tr.values = true := by
  decide +kernel
theorem c1271t_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1271tl c1271tr (by decide +kernel) c1271tl_closed c1271tr_closed
noncomputable def c1271 : VerifiedNonhalting4 := ⟨c1271M,
  GhostNGram.check_neverHalts c1271M c1271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1271t_closed)⟩
noncomputable def c1272M : Machine 4 := unpackMachine4 4565559217
noncomputable def c1272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb0fd33f7cfd03c70f100c0c30f0c00fd
noncomputable def c1272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf303fc0f333f00ecfc8ff2ffc8c33
noncomputable def c1272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1272tl c1272tr
noncomputable def c1272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1272t⟩
theorem c1272tl_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272tl.values = true := by
  decide +kernel
theorem c1272tr_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272tr.values = true := by
  decide +kernel
theorem c1272t_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1272tl c1272tr (by decide +kernel) c1272tl_closed c1272tr_closed
noncomputable def c1272 : VerifiedNonhalting4 := ⟨c1272M,
  GhostNGram.check_neverHalts c1272M c1272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1272t_closed)⟩
noncomputable def c1273M : Machine 4 := unpackMachine4 4693559217
noncomputable def c1273tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3032f0cb0fd33f7cfd03c70f100c0c30f0c00fd
noncomputable def c1273tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc0ff03cccfc038c33cfc8ff2ffcbc33
noncomputable def c1273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1273tl c1273tr
noncomputable def c1273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1273t⟩
theorem c1273tl_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273tl.values = true := by
  decide +kernel
theorem c1273tr_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273tr.values = true := by
  decide +kernel
theorem c1273t_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1273tl c1273tr (by decide +kernel) c1273tl_closed c1273tr_closed
noncomputable def c1273 : VerifiedNonhalting4 := ⟨c1273M,
  GhostNGram.check_neverHalts c1273M c1273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1273t_closed)⟩
noncomputable def c1274M : Machine 4 := unpackMachine4 4757559217
noncomputable def c1274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb0fd33f7cfd03c70f100c0c30f0c00fd
noncomputable def c1274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc0ff03cccfc038c33cfc8ff2ffcbc33
noncomputable def c1274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1274tl c1274tr
noncomputable def c1274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1274t⟩
theorem c1274tl_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274tl.values = true := by
  decide +kernel
theorem c1274tr_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274tr.values = true := by
  decide +kernel
theorem c1274t_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1274tl c1274tr (by decide +kernel) c1274tl_closed c1274tr_closed
noncomputable def c1274 : VerifiedNonhalting4 := ⟨c1274M,
  GhostNGram.check_neverHalts c1274M c1274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1274t_closed)⟩
noncomputable def c1275M : Machine 4 := unpackMachine4 4949559217
noncomputable def c1275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb0fd33f7cfd03c70f100c0c30f0c00fd
noncomputable def c1275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf303fc0f333f00ecfc8ff2ffc8c33
noncomputable def c1275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1275tl c1275tr
noncomputable def c1275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1275t⟩
theorem c1275tl_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275tl.values = true := by
  decide +kernel
theorem c1275tr_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275tr.values = true := by
  decide +kernel
theorem c1275t_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1275tl c1275tr (by decide +kernel) c1275tl_closed c1275tr_closed
noncomputable def c1275 : VerifiedNonhalting4 := ⟨c1275M,
  GhostNGram.check_neverHalts c1275M c1275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1275t_closed)⟩
noncomputable def c1276M : Machine 4 := unpackMachine4 5013559217
noncomputable def c1276tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333f400fd303f40cfd0ccc33330000c03030cc0c000f1
noncomputable def c1276tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33f300f0cc3f330f3033b3033303c803f230038300f
noncomputable def c1276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1276tl c1276tr
noncomputable def c1276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1276t⟩
theorem c1276tl_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276tl.values = true := by
  decide +kernel
theorem c1276tr_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276tr.values = true := by
  decide +kernel
theorem c1276t_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1276tl c1276tr (by decide +kernel) c1276tl_closed c1276tr_closed
noncomputable def c1276 : VerifiedNonhalting4 := ⟨c1276M,
  GhostNGram.check_neverHalts c1276M c1276S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1276t_closed)⟩
noncomputable def c1277M : Machine 4 := unpackMachine4 5077559217
noncomputable def c1277tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c40f3033cc0cc30000c0c0300c0c03c30
noncomputable def c1277tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0038cf3200fc8c032033c43cf1003f4cc32
noncomputable def c1277tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c1277tll c1277tlr
noncomputable def c1277trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0cf03cecc0cccf0ec3038cc0ec3c3803ce
noncomputable def c1277trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f3ccccf0f33cc0cfccfcc300f0f03c30cf
noncomputable def c1277tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212787) c1277trl c1277trr
noncomputable def c1277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c1277tl c1277tr
noncomputable def c1277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c1277t⟩
theorem c1277tll_closed : every (GhostNGram.checkLocal c1277M c1277S 2) c1277tll.values = true := by
  decide +kernel
theorem c1277tlr_closed : every (GhostNGram.checkLocal c1277M c1277S 2) c1277tlr.values = true := by
  decide +kernel
theorem c1277tl_closed : every (GhostNGram.checkLocal c1277M c1277S 2) c1277tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c1277tll c1277tlr (by decide +kernel) c1277tll_closed c1277tlr_closed
theorem c1277trl_closed : every (GhostNGram.checkLocal c1277M c1277S 2) c1277trl.values = true := by
  decide +kernel
theorem c1277trr_closed : every (GhostNGram.checkLocal c1277M c1277S 2) c1277trr.values = true := by
  decide +kernel
theorem c1277tr_closed : every (GhostNGram.checkLocal c1277M c1277S 2) c1277tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212787) c1277trl c1277trr (by decide +kernel) c1277trl_closed c1277trr_closed
theorem c1277t_closed : every (GhostNGram.checkLocal c1277M c1277S 2) c1277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c1277tl c1277tr (by decide +kernel) c1277tl_closed c1277tr_closed
noncomputable def c1277 : VerifiedNonhalting4 := ⟨c1277M,
  GhostNGram.check_neverHalts c1277M c1277S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1277t_closed)⟩
noncomputable def c1278M : Machine 4 := unpackMachine4 3861575217
noncomputable def c1278t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcfc33b00ecc3b3ce03f40f10fc4f3000c0c300fc03f2
noncomputable def c1278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1278t⟩
theorem c1278t_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278t.values = true := by
  decide +kernel
noncomputable def c1278 : VerifiedNonhalting4 := ⟨c1278M,
  GhostNGram.check_neverHalts c1278M c1278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1278t_closed)⟩
noncomputable def c1279M : Machine 4 := unpackMachine4 3861583217
noncomputable def c1279t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3f0cec03b30ecf383f103f4f3000c0c3003c43f2
noncomputable def c1279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1279t⟩
theorem c1279t_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279t.values = true := by
  decide +kernel
noncomputable def c1279 : VerifiedNonhalting4 := ⟨c1279M,
  GhostNGram.check_neverHalts c1279M c1279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1279t_closed)⟩
noncomputable def c1280M : Machine 4 := unpackMachine4 3861591217
noncomputable def c1280t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf0fcb00e03c403030c00fd
noncomputable def c1280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1280t⟩
theorem c1280t_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280t.values = true := by
  decide +kernel
noncomputable def c1280 : VerifiedNonhalting4 := ⟨c1280M,
  GhostNGram.check_neverHalts c1280M c1280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1280t_closed)⟩
noncomputable def c1281M : Machine 4 := unpackMachine4 3989599217
noncomputable def c1281t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333f00e0f0c0fd00c0c3003c43f2
noncomputable def c1281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1281t⟩
theorem c1281t_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281t.values = true := by
  decide +kernel
noncomputable def c1281 : VerifiedNonhalting4 := ⟨c1281M,
  GhostNGram.check_neverHalts c1281M c1281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1281t_closed)⟩
noncomputable def c1282M : Machine 4 := unpackMachine4 4053599217
noncomputable def c1282t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3333f00ecc380ce03c40fd00c0c300cc03f2
noncomputable def c1282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1282t⟩
theorem c1282t_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282t.values = true := by
  decide +kernel
noncomputable def c1282 : VerifiedNonhalting4 := ⟨c1282M,
  GhostNGram.check_neverHalts c1282M c1282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1282t_closed)⟩
noncomputable def c1283M : Machine 4 := unpackMachine4 4117599217
noncomputable def c1283t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333f00e0f0c0cf03f43f200c0c3003c400e
noncomputable def c1283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1283t⟩
theorem c1283t_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283t.values = true := by
  decide +kernel
noncomputable def c1283 : VerifiedNonhalting4 := ⟨c1283M,
  GhostNGram.check_neverHalts c1283M c1283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1283t_closed)⟩
noncomputable def c1284M : Machine 4 := unpackMachine4 4245599217
noncomputable def c1284t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcfcf3b30ec3383c30fc80f103f433000c0c303cc300e
noncomputable def c1284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1284t⟩
theorem c1284t_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284t.values = true := by
  decide +kernel
noncomputable def c1284 : VerifiedNonhalting4 := ⟨c1284M,
  GhostNGram.check_neverHalts c1284M c1284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1284t_closed)⟩
noncomputable def c1285M : Machine 4 := unpackMachine4 4309599217
noncomputable def c1285tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf4c33d003c4c03d330f73c3000cc73030000c030300f0c00f31
noncomputable def c1285tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc8c3f2303c80cf2333c8cc3230cc8c0fd33cf400fd300c8cf32
noncomputable def c1285tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3901) c1285tll c1285tlr
noncomputable def c1285trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf30f3cc30c30f30c30330f3c03ccc0ccf0e33038c30ecc00f3f03
noncomputable def c1285trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf33f3ccfcfc3c30cfcc33c330fccc3f300f0cf0f33c3cf03c3f0f
noncomputable def c1285tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 963) c1285trl c1285trr
noncomputable def c1285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c1285tl c1285tr
noncomputable def c1285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1285t⟩
theorem c1285tll_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285tll.values = true := by
  decide +kernel
theorem c1285tlr_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285tlr.values = true := by
  decide +kernel
theorem c1285tl_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3901) c1285tll c1285tlr (by decide +kernel) c1285tll_closed c1285tlr_closed
theorem c1285trl_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285trl.values = true := by
  decide +kernel
theorem c1285trr_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285trr.values = true := by
  decide +kernel
theorem c1285tr_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 963) c1285trl c1285trr (by decide +kernel) c1285trl_closed c1285trr_closed
theorem c1285t_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c1285tl c1285tr (by decide +kernel) c1285tl_closed c1285tr_closed
noncomputable def c1285 : VerifiedNonhalting4 := ⟨c1285M,
  GhostNGram.check_neverHalts c1285M c1285S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1285t_closed)⟩
noncomputable def c1286M : Machine 4 := unpackMachine4 4373599217
noncomputable def c1286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0383320fc80f100c0c303cc00fd
noncomputable def c1286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cfc3333ccc3cc3b0cecf383c3
noncomputable def c1286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1286tl c1286tr
noncomputable def c1286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1286t⟩
theorem c1286tl_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286tl.values = true := by
  decide +kernel
theorem c1286tr_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286tr.values = true := by
  decide +kernel
theorem c1286t_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1286tl c1286tr (by decide +kernel) c1286tl_closed c1286tr_closed
noncomputable def c1286 : VerifiedNonhalting4 := ⟨c1286M,
  GhostNGram.check_neverHalts c1286M c1286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1286t_closed)⟩
noncomputable def c1287M : Machine 4 := unpackMachine4 4437599217
noncomputable def c1287t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0f0cccf000f0cecf38303c0380fd0fc8f3000c0c3003c730e
noncomputable def c1287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1287t⟩
theorem c1287t_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287t.values = true := by
  decide +kernel
noncomputable def c1287 : VerifiedNonhalting4 := ⟨c1287M,
  GhostNGram.check_neverHalts c1287M c1287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1287t_closed)⟩
noncomputable def c1288M : Machine 4 := unpackMachine4 4629599217
noncomputable def c1288t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf0f3c0cec03b30e0fcc0fd33f433000c0c3003c43f2
noncomputable def c1288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1288t⟩
theorem c1288t_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288t.values = true := by
  decide +kernel
noncomputable def c1288 : VerifiedNonhalting4 := ⟨c1288M,
  GhostNGram.check_neverHalts c1288M c1288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1288t_closed)⟩
noncomputable def c1289M : Machine 4 := unpackMachine4 4757599217
noncomputable def c1289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333f00e0fcc0fd00c0c3003c43f2
noncomputable def c1289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1289t⟩
theorem c1289t_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289t.values = true := by
  decide +kernel
noncomputable def c1289 : VerifiedNonhalting4 := ⟨c1289M,
  GhostNGram.check_neverHalts c1289M c1289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1289t_closed)⟩
noncomputable def c1290M : Machine 4 := unpackMachine4 4885599217
noncomputable def c1290t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0fccccfc33b00ecc3b3ce03f40f10fc4f3000c0c300fc03f2
noncomputable def c1290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1290t⟩
theorem c1290t_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290t.values = true := by
  decide +kernel
noncomputable def c1290 : VerifiedNonhalting4 := ⟨c1290M,
  GhostNGram.check_neverHalts c1290M c1290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1290t_closed)⟩
noncomputable def c1291M : Machine 4 := unpackMachine4 4949599217
noncomputable def c1291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcfcf3b30ec3383f30fc83f103f4f3000c0c3003c700e
noncomputable def c1291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1291t⟩
theorem c1291t_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291t.values = true := by
  decide +kernel
noncomputable def c1291 : VerifiedNonhalting4 := ⟨c1291M,
  GhostNGram.check_neverHalts c1291M c1291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1291t_closed)⟩
noncomputable def c1292M : Machine 4 := unpackMachine4 5013599217
noncomputable def c1292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3f3cecc3b0ce0fcc0fd0fc8f3000c0c3003c700e
noncomputable def c1292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1292t⟩
theorem c1292t_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292t.values = true := by
  decide +kernel
noncomputable def c1292 : VerifiedNonhalting4 := ⟨c1292M,
  GhostNGram.check_neverHalts c1292M c1292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1292t_closed)⟩
noncomputable def c1293M : Machine 4 := unpackMachine4 5077599217
noncomputable def c1293t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3f3cecc3b0ce0fcc0fd0fc8f3000c0c3003c700e
noncomputable def c1293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1293t⟩
theorem c1293t_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293t.values = true := by
  decide +kernel
noncomputable def c1293 : VerifiedNonhalting4 := ⟨c1293M,
  GhostNGram.check_neverHalts c1293M c1293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1293t_closed)⟩
noncomputable def c1294M : Machine 4 := unpackMachine4 3928647217
noncomputable def c1294tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xec88e6eab18b2239baac62c8800aab1000e002aac4ec8800aab1000e39baac40003aae2813b22000e68400000032810000000060191400001800000aab8a062c880039a1
noncomputable def c1294tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x55d571e645800022a8000015571e01d80001439916000050e00013755c7a2c8baaeab100000194e08003baaeab13b22aabaac62c8aaaeab13b22eabaac400055c5382
noncomputable def c1294tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 984279729) c1294tll c1294tlr
noncomputable def c1294trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x19164dd574601d95755d199160155746645801cdd18076015574601d93755d1807655d58ba645957562e80764dd58ba01d805562e991601558ba645937562e80760073746
noncomputable def c1294trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xec8baae6578b22eab995cec8aaae6573b2239b995e2c88e6e6578b22aab995e2c8800364f3b22002995c003aaae6178b22000100c0038003617000eeab985e2c8800a657
noncomputable def c1294tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1723982501702) c1294trl c1294trr
noncomputable def c1294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1723892971706) c1294tl c1294tr
noncomputable def c1294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2aeacdd502aa01cdd572aae1cdc00280018000), (unpackWindows 6 3 5 0x22c89d91645803b00038000), c1294t⟩
theorem c1294tll_closed : every (GhostNGram.checkLocal c1294M c1294S 2) c1294tll.values = true := by
  decide +kernel
theorem c1294tlr_closed : every (GhostNGram.checkLocal c1294M c1294S 2) c1294tlr.values = true := by
  decide +kernel
theorem c1294tl_closed : every (GhostNGram.checkLocal c1294M c1294S 2) c1294tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 984279729) c1294tll c1294tlr (by decide +kernel) c1294tll_closed c1294tlr_closed
theorem c1294trl_closed : every (GhostNGram.checkLocal c1294M c1294S 2) c1294trl.values = true := by
  decide +kernel
theorem c1294trr_closed : every (GhostNGram.checkLocal c1294M c1294S 2) c1294trr.values = true := by
  decide +kernel
theorem c1294tr_closed : every (GhostNGram.checkLocal c1294M c1294S 2) c1294tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1723982501702) c1294trl c1294trr (by decide +kernel) c1294trl_closed c1294trr_closed
theorem c1294t_closed : every (GhostNGram.checkLocal c1294M c1294S 2) c1294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1723892971706) c1294tl c1294tr (by decide +kernel) c1294tl_closed c1294tr_closed
noncomputable def c1294 : VerifiedNonhalting4 := ⟨c1294M,
  GhostNGram.check_neverHalts c1294M c1294S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1294t_closed)⟩
noncomputable def c1295M : Machine 4 := unpackMachine4 3992647217
noncomputable def c1295tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1d80001438000015571e8cd80000e08000006538200015714e080002aae281000e002aac591400002810000000060187400002810000000ca04f360000382
noncomputable def c1295tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3aaae6173b22002995d87980006176466000185c003800361701d805562ea6c380004033b22001668a2c880059a2645800022aa2c88000403
noncomputable def c1295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2663819270562) c1295tl c1295tr
noncomputable def c1295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x155555c00280018000), (unpackWindows 11 3 5 0xc8cd879c5913b2319b0f36322c01d9361c0038000), c1295t⟩
theorem c1295tl_closed : every (GhostNGram.checkLocal c1295M c1295S 2) c1295tl.values = true := by
  decide +kernel
theorem c1295tr_closed : every (GhostNGram.checkLocal c1295M c1295S 2) c1295tr.values = true := by
  decide +kernel
theorem c1295t_closed : every (GhostNGram.checkLocal c1295M c1295S 2) c1295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2663819270562) c1295tl c1295tr (by decide +kernel) c1295tl_closed c1295tr_closed
noncomputable def c1295 : VerifiedNonhalting4 := ⟨c1295M,
  GhostNGram.check_neverHalts c1295M c1295S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1295t_closed)⟩
noncomputable def c1296M : Machine 4 := unpackMachine4 4056647217
noncomputable def c1296tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcccc403310ccc43c31000c03031cc0c73c31
noncomputable def c1296tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30038ccf200fc8c0f2300c8cc3230cc80cf2
noncomputable def c1296tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1296tll c1296tlr
noncomputable def c1296tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf33f330f0c33f3c0fcf30f300f0cc3f3303cc00f3c0303338c30e00338c0ce3333b30c3
noncomputable def c1296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52238) c1296tl c1296tr
noncomputable def c1296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c1296t⟩
theorem c1296tll_closed : every (GhostNGram.checkLocal c1296M c1296S 2) c1296tll.values = true := by
  decide +kernel
theorem c1296tlr_closed : every (GhostNGram.checkLocal c1296M c1296S 2) c1296tlr.values = true := by
  decide +kernel
theorem c1296tl_closed : every (GhostNGram.checkLocal c1296M c1296S 2) c1296tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1296tll c1296tlr (by decide +kernel) c1296tll_closed c1296tlr_closed
theorem c1296tr_closed : every (GhostNGram.checkLocal c1296M c1296S 2) c1296tr.values = true := by
  decide +kernel
theorem c1296t_closed : every (GhostNGram.checkLocal c1296M c1296S 2) c1296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52238) c1296tl c1296tr (by decide +kernel) c1296tl_closed c1296tr_closed
noncomputable def c1296 : VerifiedNonhalting4 := ⟨c1296M,
  GhostNGram.check_neverHalts c1296M c1296S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1296t_closed)⟩
noncomputable def c1297M : Machine 4 := unpackMachine4 4120647217
noncomputable def c1297tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x54dc780004dc538201d80001438003800a9b10000000060000000032810000a9b8a040000065382
noncomputable def c1297tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3b22002993c0038003617000ea9b985d914000040301d8054e2e908400004038a10000100e2c88000403
noncomputable def c1297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1723892500650) c1297tl c1297tr
noncomputable def c1297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x15354dc00280018000), (unpackWindows 9 3 5 0x45913b22c8b007632288a1084200038000), c1297t⟩
theorem c1297tl_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297tl.values = true := by
  decide +kernel
theorem c1297tr_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297tr.values = true := by
  decide +kernel
theorem c1297t_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1723892500650) c1297tl c1297tr (by decide +kernel) c1297tl_closed c1297tr_closed
noncomputable def c1297 : VerifiedNonhalting4 := ⟨c1297M,
  GhostNGram.check_neverHalts c1297M c1297S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1297t_closed)⟩
noncomputable def c1298M : Machine 4 := unpackMachine4 4248647257
noncomputable def c1298tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c3100cc73031c30c43c3130c330031000c0c00c330303031
noncomputable def c1298tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c8cc3230cc8c0f2c03c70cf10ccc73331003c4c032
noncomputable def c1298tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197425) c1298tll c1298tlr
noncomputable def c1298trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33003cf00cc0ce03338ccce33038c30e00fc8c3f23003800ce
noncomputable def c1298trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf33c30cfcc33c3ccfcf03c330fcc30f3cc3cc03f330f
noncomputable def c1298tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209667) c1298trl c1298trr
noncomputable def c1298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c1298tl c1298tr
noncomputable def c1298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c1298t⟩
theorem c1298tll_closed : every (GhostNGram.checkLocal c1298M c1298S 2) c1298tll.values = true := by
  decide +kernel
theorem c1298tlr_closed : every (GhostNGram.checkLocal c1298M c1298S 2) c1298tlr.values = true := by
  decide +kernel
theorem c1298tl_closed : every (GhostNGram.checkLocal c1298M c1298S 2) c1298tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197425) c1298tll c1298tlr (by decide +kernel) c1298tll_closed c1298tlr_closed
theorem c1298trl_closed : every (GhostNGram.checkLocal c1298M c1298S 2) c1298trl.values = true := by
  decide +kernel
theorem c1298trr_closed : every (GhostNGram.checkLocal c1298M c1298S 2) c1298trr.values = true := by
  decide +kernel
theorem c1298tr_closed : every (GhostNGram.checkLocal c1298M c1298S 2) c1298tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209667) c1298trl c1298trr (by decide +kernel) c1298trl_closed c1298trr_closed
theorem c1298t_closed : every (GhostNGram.checkLocal c1298M c1298S 2) c1298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c1298tl c1298tr (by decide +kernel) c1298tl_closed c1298tr_closed
noncomputable def c1298 : VerifiedNonhalting4 := ⟨c1298M,
  GhostNGram.check_neverHalts c1298M c1298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1298t_closed)⟩
noncomputable def c1299M : Machine 4 := unpackMachine4 4248647277
noncomputable def c1299tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5e0538201d800014380002af0281000e002aec40000065382639c0021d51ce7000875400000000601936000874c9b1c0021d500000003281
noncomputable def c1299tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3aaf06173b26002997d8ea800040373aa000100c003800361764d800026a807601579c29b1c0002a898e70000aa2739c0002a8a6c98000403
noncomputable def c1299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1407006) c1299tl c1299tr
noncomputable def c1299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x15755e000280018000), (unpackWindows 8 3 5 0x3b26e7398e74d8e64d803b00038000), c1299t⟩
theorem c1299tl_closed : every (GhostNGram.checkLocal c1299M c1299S 2) c1299tl.values = true := by
  decide +kernel
theorem c1299tr_closed : every (GhostNGram.checkLocal c1299M c1299S 2) c1299tr.values = true := by
  decide +kernel
theorem c1299t_closed : every (GhostNGram.checkLocal c1299M c1299S 2) c1299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1407006) c1299tl c1299tr (by decide +kernel) c1299tl_closed c1299tr_closed
noncomputable def c1299 : VerifiedNonhalting4 := ⟨c1299M,
  GhostNGram.check_neverHalts c1299M c1299S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1299t_closed)⟩
noncomputable def c1300M : Machine 4 := unpackMachine4 4248647297
noncomputable def c1300tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcccc403310ccc43c310c0c73031cf0c4c30c30030cc0c30cc00030300c0cc3033cc0cf0c
noncomputable def c1300tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30fc8ccf200fc8c0f230cc8cf32033c8c0320f3c73cf10c3c43f31cfcc400f1cc3c4cc32
noncomputable def c1300tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c1300tll c1300tlr
noncomputable def c1300trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3c0f0303ccc0f0c03c000f3003cf00c03ce03338ccce00338cc0e30c38cf0e30338c3ce
noncomputable def c1300trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf33f30cf0f33f3f0fccc3c3f0f0c33f3c0fccf0f300fcf30f00c3cc30f0cc3c0f0c330f
noncomputable def c1300tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212739) c1300trl c1300trr
noncomputable def c1300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c1300tl c1300tr
noncomputable def c1300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1300t⟩
theorem c1300tll_closed : every (GhostNGram.checkLocal c1300M c1300S 2) c1300tll.values = true := by
  decide +kernel
theorem c1300tlr_closed : every (GhostNGram.checkLocal c1300M c1300S 2) c1300tlr.values = true := by
  decide +kernel
theorem c1300tl_closed : every (GhostNGram.checkLocal c1300M c1300S 2) c1300tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c1300tll c1300tlr (by decide +kernel) c1300tll_closed c1300tlr_closed
theorem c1300trl_closed : every (GhostNGram.checkLocal c1300M c1300S 2) c1300trl.values = true := by
  decide +kernel
theorem c1300trr_closed : every (GhostNGram.checkLocal c1300M c1300S 2) c1300trr.values = true := by
  decide +kernel
theorem c1300tr_closed : every (GhostNGram.checkLocal c1300M c1300S 2) c1300tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212739) c1300trl c1300trr (by decide +kernel) c1300trl_closed c1300trr_closed
theorem c1300t_closed : every (GhostNGram.checkLocal c1300M c1300S 2) c1300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c1300tl c1300tr (by decide +kernel) c1300tl_closed c1300tr_closed
noncomputable def c1300 : VerifiedNonhalting4 := ⟨c1300M,
  GhostNGram.check_neverHalts c1300M c1300S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1300t_closed)⟩
noncomputable def c1301M : Machine 4 := unpackMachine4 4248647357
noncomputable def c1301tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x331cc0c43c31cf0c4c30c000c0c00c330303031
noncomputable def c1301tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c8c0f2033c8cc32cccc400f1300c8c332
noncomputable def c1301tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c1301tll c1301tlr
noncomputable def c1301trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c0303338cccecc00c00ce30038cc0e30c38c0ce
noncomputable def c1301trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33f330f0c33f3c0fcc30f3cc3cc03c330f
noncomputable def c1301tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209667) c1301trl c1301trr
noncomputable def c1301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1301tl c1301tr
noncomputable def c1301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c1301t⟩
theorem c1301tll_closed : every (GhostNGram.checkLocal c1301M c1301S 2) c1301tll.values = true := by
  decide +kernel
theorem c1301tlr_closed : every (GhostNGram.checkLocal c1301M c1301S 2) c1301tlr.values = true := by
  decide +kernel
theorem c1301tl_closed : every (GhostNGram.checkLocal c1301M c1301S 2) c1301tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c1301tll c1301tlr (by decide +kernel) c1301tll_closed c1301tlr_closed
theorem c1301trl_closed : every (GhostNGram.checkLocal c1301M c1301S 2) c1301trl.values = true := by
  decide +kernel
theorem c1301trr_closed : every (GhostNGram.checkLocal c1301M c1301S 2) c1301trr.values = true := by
  decide +kernel
theorem c1301tr_closed : every (GhostNGram.checkLocal c1301M c1301S 2) c1301tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209667) c1301trl c1301trr (by decide +kernel) c1301trl_closed c1301trr_closed
theorem c1301t_closed : every (GhostNGram.checkLocal c1301M c1301S 2) c1301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1301tl c1301tr (by decide +kernel) c1301tl_closed c1301tr_closed
noncomputable def c1301 : VerifiedNonhalting4 := ⟨c1301M,
  GhostNGram.check_neverHalts c1301M c1301S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1301t_closed)⟩
noncomputable def c1302M : Machine 4 := unpackMachine4 4248647377
noncomputable def c1302tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c31cf0c4303130c300031cc0c4cc0c0f030300c000c0c00ccc0333c0c
noncomputable def c1302tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c8c0f20f0cb3c3230cc83032cc0c800f10ccc73331300c8cc32
noncomputable def c1302tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c1302tll c1302tlr
noncomputable def c1302trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf003cf00cccce303380ccecc00ccc0e30c38000e333c803f23003800ce
noncomputable def c1302trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33c3ccfcf03c330fccc3c300fcc03f30c3ccc0cf303cf30c3c0f
noncomputable def c1302tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64515) c1302trl c1302trr
noncomputable def c1302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c1302tl c1302tr
noncomputable def c1302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c1302t⟩
theorem c1302tll_closed : every (GhostNGram.checkLocal c1302M c1302S 2) c1302tll.values = true := by
  decide +kernel
theorem c1302tlr_closed : every (GhostNGram.checkLocal c1302M c1302S 2) c1302tlr.values = true := by
  decide +kernel
theorem c1302tl_closed : every (GhostNGram.checkLocal c1302M c1302S 2) c1302tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c1302tll c1302tlr (by decide +kernel) c1302tll_closed c1302tlr_closed
theorem c1302trl_closed : every (GhostNGram.checkLocal c1302M c1302S 2) c1302trl.values = true := by
  decide +kernel
theorem c1302trr_closed : every (GhostNGram.checkLocal c1302M c1302S 2) c1302trr.values = true := by
  decide +kernel
theorem c1302tr_closed : every (GhostNGram.checkLocal c1302M c1302S 2) c1302tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64515) c1302trl c1302trr (by decide +kernel) c1302trl_closed c1302trr_closed
theorem c1302t_closed : every (GhostNGram.checkLocal c1302M c1302S 2) c1302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c1302tl c1302tr (by decide +kernel) c1302tl_closed c1302tr_closed
noncomputable def c1302 : VerifiedNonhalting4 := ⟨c1302M,
  GhostNGram.check_neverHalts c1302M c1302S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1302t_closed)⟩
noncomputable def c1303M : Machine 4 := unpackMachine4 4248647397
noncomputable def c1303tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc730310f0c73c3133030c30c000c0000c300303031
noncomputable def c1303tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f2303c80cf2333c8cc32cccc400f1300c8c332
noncomputable def c1303tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c1303tll c1303tlr
noncomputable def c1303trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00c00030c00f3003303380cce33038c30e00338ccce
noncomputable def c1303trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf0cc3f330f0c33f300fccc0f30c3cf30f3c0f
noncomputable def c1303tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211971) c1303trl c1303trr
noncomputable def c1303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c1303tl c1303tr
noncomputable def c1303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c1303t⟩
theorem c1303tll_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303tll.values = true := by
  decide +kernel
theorem c1303tlr_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303tlr.values = true := by
  decide +kernel
theorem c1303tl_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c1303tll c1303tlr (by decide +kernel) c1303tll_closed c1303tlr_closed
theorem c1303trl_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303trl.values = true := by
  decide +kernel
theorem c1303trr_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303trr.values = true := by
  decide +kernel
theorem c1303tr_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211971) c1303trl c1303trr (by decide +kernel) c1303trl_closed c1303trr_closed
theorem c1303t_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c1303tl c1303tr (by decide +kernel) c1303tl_closed c1303tr_closed
noncomputable def c1303 : VerifiedNonhalting4 := ⟨c1303M,
  GhostNGram.check_neverHalts c1303M c1303S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1303t_closed)⟩
noncomputable def c1304M : Machine 4 := unpackMachine4 4248647457
noncomputable def c1304tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcc73f310ccc73c3100cc73331cc0c4cf3c0c0c4cc3c000c0c03c30cf03c31
noncomputable def c1304tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fc8cff2333c8c0f2033c803f230cc8c032330cb33f1cc3c73cf1cffc4cf32
noncomputable def c1304tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1304tll c1304tlr
noncomputable def c1304trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfc0f30c3cf00ccfcecc00f330333338c0ce03338cf0e33038c30e00338c3ce
noncomputable def c1304trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccf3f3fcf0f33c30cfcc33f3ccf0fc3c330fccc3f300fccf0f3fc3cf03f3f0f
noncomputable def c1304tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212163) c1304trl c1304trr
noncomputable def c1304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c1304tl c1304tr
noncomputable def c1304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1304t⟩
theorem c1304tll_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tll.values = true := by
  decide +kernel
theorem c1304tlr_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tlr.values = true := by
  decide +kernel
theorem c1304tl_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1304tll c1304tlr (by decide +kernel) c1304tll_closed c1304tlr_closed
theorem c1304trl_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304trl.values = true := by
  decide +kernel
theorem c1304trr_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304trr.values = true := by
  decide +kernel
theorem c1304tr_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212163) c1304trl c1304trr (by decide +kernel) c1304trl_closed c1304trr_closed
theorem c1304t_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c1304tl c1304tr (by decide +kernel) c1304tl_closed c1304tr_closed
noncomputable def c1304 : VerifiedNonhalting4 := ⟨c1304M,
  GhostNGram.check_neverHalts c1304M c1304S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1304t_closed)⟩
noncomputable def c1305M : Machine 4 := unpackMachine4 4248647477
noncomputable def c1305tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5e0538201d800014380002af0281000e002aec4000006538263de0021f51ef780087d40000000060193600087cc9b1e0021f500000003281
noncomputable def c1305tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3aaf06173b26002997d8fa80004037bea000100c003800361764d800026a807601579c29b1e0002a898f78000aa27bde0002a8a6c98000403
noncomputable def c1305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1407006) c1305tl c1305tr
noncomputable def c1305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x15755e000280018000), (unpackWindows 8 3 5 0x3b26f7bd8f7cd8f64d803b00038000), c1305t⟩
theorem c1305tl_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305tl.values = true := by
  decide +kernel
theorem c1305tr_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305tr.values = true := by
  decide +kernel
theorem c1305t_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1407006) c1305tl c1305tr (by decide +kernel) c1305tl_closed c1305tr_closed
noncomputable def c1305 : VerifiedNonhalting4 := ⟨c1305M,
  GhostNGram.check_neverHalts c1305M c1305S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1305t_closed)⟩
noncomputable def c1306M : Machine 4 := unpackMachine4 4248647497
noncomputable def c1306tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x331cc0c43c31cf0c4c33c000c0c03c330f03031
noncomputable def c1306tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c8c0f2033c8cc32cccc400f1300c8c332
noncomputable def c1306tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c1306tll c1306tlr
noncomputable def c1306trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c0303338cccecc00c00ce30038cc0e30c38c0ce
noncomputable def c1306trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33f330f0c33f3c0fcc30f3cc3cc03c330f
noncomputable def c1306tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209667) c1306trl c1306trr
noncomputable def c1306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1306tl c1306tr
noncomputable def c1306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c1306t⟩
theorem c1306tll_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306tll.values = true := by
  decide +kernel
theorem c1306tlr_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306tlr.values = true := by
  decide +kernel
theorem c1306tl_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c1306tll c1306tlr (by decide +kernel) c1306tll_closed c1306tlr_closed
theorem c1306trl_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306trl.values = true := by
  decide +kernel
theorem c1306trr_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306trr.values = true := by
  decide +kernel
theorem c1306tr_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209667) c1306trl c1306trr (by decide +kernel) c1306trl_closed c1306trr_closed
theorem c1306t_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1306tl c1306tr (by decide +kernel) c1306tl_closed c1306tr_closed
noncomputable def c1306 : VerifiedNonhalting4 := ⟨c1306M,
  GhostNGram.check_neverHalts c1306M c1306S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1306t_closed)⟩
noncomputable def c1307M : Machine 4 := unpackMachine4 4248647557
noncomputable def c1307tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc43f310ccc73c3100cc73331cc0c4cf3c0c0c4cc3c000c0c03c30cf03c31
noncomputable def c1307tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccf200fc8c0f230cc8cf32033cb3cf1300cb30f1003c430f10f3c4cc32
noncomputable def c1307tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212785) c1307tll c1307tlr
noncomputable def c1307trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c03ccc0cc3ce3333803cecc00c00ce30338c30e30038cc0e33c380cce
noncomputable def c1307trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ccfcf33c30cf0fc3f3f0fcc33f3c0f0cc3f33c3cc30f3cc3cc03f330f
noncomputable def c1307tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212739) c1307trl c1307trr
noncomputable def c1307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c1307tl c1307tr
noncomputable def c1307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1307t⟩
theorem c1307tll_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tll.values = true := by
  decide +kernel
theorem c1307tlr_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tlr.values = true := by
  decide +kernel
theorem c1307tl_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212785) c1307tll c1307tlr (by decide +kernel) c1307tll_closed c1307tlr_closed
theorem c1307trl_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307trl.values = true := by
  decide +kernel
theorem c1307trr_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307trr.values = true := by
  decide +kernel
theorem c1307tr_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212739) c1307trl c1307trr (by decide +kernel) c1307trl_closed c1307trr_closed
theorem c1307t_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c1307tl c1307tr (by decide +kernel) c1307tl_closed c1307tr_closed
noncomputable def c1307 : VerifiedNonhalting4 := ⟨c1307M,
  GhostNGram.check_neverHalts c1307M c1307S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1307t_closed)⟩
noncomputable def c1308M : Machine 4 := unpackMachine4 4248647577
noncomputable def c1308tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2bb60000ba2ded80002e88077000050e00000194e0800066453820000056647800000032810000acc8a06bb600088dc00000000601d5700088d4ded80022370003800acb9
noncomputable def c1308tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x37bd80086473baa0029d9dd5d8008647000e000dc5c003ab32717aef6002191c0770159acaabaa000100f7bd8111db2757604476cabbd8111db23baa04476eb6cb8000403
noncomputable def c1308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2016218712746) c1308tl c1308tr
noncomputable def c1308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xacab32001400200018000), (unpackWindows 10 3 5 0x37bdd77b75767755d5700eeded95db00038000), c1308t⟩
theorem c1308tl_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308tl.values = true := by
  decide +kernel
theorem c1308tr_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308tr.values = true := by
  decide +kernel
theorem c1308t_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2016218712746) c1308tl c1308tr (by decide +kernel) c1308tl_closed c1308tr_closed
noncomputable def c1308 : VerifiedNonhalting4 := ⟨c1308M,
  GhostNGram.check_neverHalts c1308M c1308S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1308t_closed)⟩
noncomputable def c1309M : Machine 4 := unpackMachine4 4248647597
noncomputable def c1309tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf0c43031cc0c43c31330f0033c000c00330300f0c33c
noncomputable def c1309tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c8c332303c80cf2033c4c0320ccc73331003c4cc32
noncomputable def c1309tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c1309tll c1309tlr
noncomputable def c1309trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc0ccccecc00f3c0300338c0ce30038cc0e30c380cce
noncomputable def c1309trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33c330fccc3c30cfcf30f300fcc30c0cc30f30f3c0f
noncomputable def c1309tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12483) c1309trl c1309trr
noncomputable def c1309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1309tl c1309tr
noncomputable def c1309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c1309t⟩
theorem c1309tll_closed : every (GhostNGram.checkLocal c1309M c1309S 2) c1309tll.values = true := by
  decide +kernel
theorem c1309tlr_closed : every (GhostNGram.checkLocal c1309M c1309S 2) c1309tlr.values = true := by
  decide +kernel
theorem c1309tl_closed : every (GhostNGram.checkLocal c1309M c1309S 2) c1309tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c1309tll c1309tlr (by decide +kernel) c1309tll_closed c1309tlr_closed
theorem c1309trl_closed : every (GhostNGram.checkLocal c1309M c1309S 2) c1309trl.values = true := by
  decide +kernel
theorem c1309trr_closed : every (GhostNGram.checkLocal c1309M c1309S 2) c1309trr.values = true := by
  decide +kernel
theorem c1309tr_closed : every (GhostNGram.checkLocal c1309M c1309S 2) c1309tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12483) c1309trl c1309trr (by decide +kernel) c1309trl_closed c1309trr_closed
theorem c1309t_closed : every (GhostNGram.checkLocal c1309M c1309S 2) c1309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1309tl c1309tr (by decide +kernel) c1309tl_closed c1309tr_closed
noncomputable def c1309 : VerifiedNonhalting4 := ⟨c1309M,
  GhostNGram.check_neverHalts c1309M c1309S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1309t_closed)⟩
noncomputable def c1310M : Machine 4 := unpackMachine4 4312695217
noncomputable def c1310tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0c73c31cccc03031cc0c73c3000cc33030000c030300f0c03330
noncomputable def c1310tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccd33334c30d00334c0cd033c4c00d0ccc73331003c4cc0d
noncomputable def c1310tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c1310tll c1310tlr
noncomputable def c1310trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303380cce33038c30e00338ccf200fc8c0f2330c8c332033c8c00e
noncomputable def c1310trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cf0f33f3c0f0cc3f330fcc30f3cc3cc00f3c03ccc0f300f
noncomputable def c1310tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52430) c1310trl c1310trr
noncomputable def c1310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1310tl c1310tr
noncomputable def c1310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c1310t⟩
theorem c1310tll_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310tll.values = true := by
  decide +kernel
theorem c1310tlr_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310tlr.values = true := by
  decide +kernel
theorem c1310tl_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c1310tll c1310tlr (by decide +kernel) c1310tll_closed c1310tlr_closed
theorem c1310trl_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310trl.values = true := by
  decide +kernel
theorem c1310trr_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310trr.values = true := by
  decide +kernel
theorem c1310tr_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52430) c1310trl c1310trr (by decide +kernel) c1310trl_closed c1310trr_closed
theorem c1310t_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1310tl c1310tr (by decide +kernel) c1310tl_closed c1310tr_closed
noncomputable def c1310 : VerifiedNonhalting4 := ⟨c1310M,
  GhostNGram.check_neverHalts c1310M c1310S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1310t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
